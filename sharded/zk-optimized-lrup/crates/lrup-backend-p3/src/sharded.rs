//! Sharded proving (spec §9): one refutation as several batch proofs that
//! share a single LogUp challenge pair.
//!
//! Two phases, so no shard's commitment data outlives its own step:
//!
//! 1. For each shard: build its traces, commit the main traces, keep only
//!    the [`ShardBinding`] (roots, publics, shapes).
//! 2. Squeeze one `(alpha, beta)` from all bindings, then for each shard:
//!    rebuild its traces, recommit (bit-identically — the non-ZK PCS is
//!    deterministic), and prove under the shared pair.
//!
//! The verifier re-derives the pair from the certificate's shards, checks
//! each shard under it, and requires the lookup terminals to cancel across
//! all shards rather than within each.
//!
//! Shard layout is never read from the certificate beyond each shard's
//! `id_end`: [`shard_specs`] derives contiguity, the single trailing
//! `is_final`, and T_input-in-shard-0-only, identically on both sides.

use std::cell::Cell;
use std::time::{Duration, Instant};

use p3_batch_stark::{
    BatchProof, BusLayout, ProverData, ShardBinding, StarkGenericConfig, StarkInstance,
    check_shared_multiplicity_height_bound, commit_main, prove_batch_shared,
    sample_shared_lookup_challenges, shard_binding, verify_batch_shared,
};
use p3_field::PrimeCharacteristicRing;
use p3_lookup::{LookupError, Lookups};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use serde::{Deserialize, Serialize};

use lrup_core::{Proof, VerifierInput};
use lrup_trace::{Trace, TraceSource};

use crate::air::LrupProofAir;
use crate::caps::check_cap_sizes;
use crate::config::{Challenge, MyConfig, Val, make_config};
use crate::zk_config::ZkConfig;
use crate::{
    MAX_ID, ProveStats, ProveVerifyError, build_pvs, build_traces, validate_proof_shape,
};

/// `log2` of the cap on the LogUp size of a whole sharded refutation:
/// `N = Σ_shards Σ_AIRs occurrences_per_row · trace_height ≤ 2^55`.
///
/// All shards share one LogUp pair `(α, β)` (spec §9), so the LogUp error
/// grows with `N`, the number of lookup occurrences (interaction rows) over
/// every shard: `N·(W + 2)/|K| = 6N/|K|` with `W = 4` the widest tuple
/// (spec-v4.1 §1). The verified Lean verifier's soundness proof budgets
/// `2^-134` per challenge round, which over `|K| = p^3 ≈ 2^192` needs
/// `6·N·2^134 < p^3`: `N ≤ 2^55` gives `6N/|K| ≤ 2^-134.4`. Without the cap
/// `N` is limited only by the multiplicity bound `Σ w·h < p`, where the term
/// says nothing. The spec's accounting point is `N = 2^38` (`2^-151.4`);
/// the verifier rejects any shard set above the cap, and the prover refuses
/// to produce one. Mirrors `logupRowsBits` / `logupSizeOK` in
/// `lean/Verifier/V4/Exec/Verify.lean`.
pub const LOGUP_ROWS_BITS: u32 = 55;

/// A sharded-verification failure: a batch-level error from the STARK
/// verifier, or a shape the sharded protocol refuses before any PCS work.
#[derive(Debug)]
pub enum ShardedVerifyError {
    /// Any per-batch failure (`check_shape`, PCS, constraints, cap sizes,
    /// hidden-opening shape under ZK, multiplicity bound, terminal sum), as
    /// `verify_batch` reports it.
    Batch(ProveVerifyError),
    /// The declared trace heights put more than `2^LOGUP_ROWS_BITS` lookup
    /// occurrences under the shared LogUp pair (see [`LOGUP_ROWS_BITS`]).
    LogupSizeExceeded {
        /// `Σ_shards Σ_AIRs occurrences_per_row · height`.
        lookup_rows: u128,
        /// The cap, `log2`.
        max_bits: u32,
    },
    /// Sharded ZK with private shard boundaries: the id ranges the declared
    /// table heights reserve end above `2^ZK_ID_SPACE_BITS`
    /// (`zk_ids::ZK_ID_SPACE_BITS`), where the id-gap range check stops
    /// being complete and the verifier's id arithmetic is no longer exact.
    IdSpaceExceeded {
        /// One past the largest id any shard may use.
        top: u128,
        /// The cap, `log2`.
        max_bits: u32,
    },
}

impl std::fmt::Display for ShardedVerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Batch(e) => write!(f, "{e}"),
            Self::LogupSizeExceeded {
                lookup_rows,
                max_bits,
            } => write!(
                f,
                "LogUp size cap exceeded: {lookup_rows} lookup occurrences over all shards > 2^{max_bits}"
            ),
            Self::IdSpaceExceeded { top, max_bits } => write!(
                f,
                "id space exceeded: the shards' table heights reserve ids up to {top} > 2^{max_bits}"
            ),
        }
    }
}

impl std::error::Error for ShardedVerifyError {}

impl From<ProveVerifyError> for ShardedVerifyError {
    fn from(e: ProveVerifyError) -> Self {
        Self::Batch(e)
    }
}

impl From<LookupError> for ShardedVerifyError {
    fn from(e: LookupError) -> Self {
        Self::Batch(e.into())
    }
}

/// Lookup occurrences per row of one AIR: the number of element tuples over
/// all its lookups (Lean `Air.occsPerRow`). Same-bus packing merges lookups
/// but keeps every tuple, so packed and unpacked lookups give the same count.
pub fn occurrences_per_row<F: p3_field::Field>(lookups: &Lookups<F>) -> u64 {
    lookups.iter().map(|l| l.elements.len() as u64).sum()
}

/// `N = Σ_shards Σ_AIRs occurrences_per_row · height`, in 128 bits
/// (saturating far past the cap, where the check already fails).
pub fn lookup_rows<'a, F: p3_field::Field + 'a>(
    shards: impl IntoIterator<Item = (&'a [Lookups<F>], &'a [usize])>,
) -> u128 {
    shards.into_iter().fold(0u128, |acc, (lookups, heights)| {
        assert_eq!(
            lookups.len(),
            heights.len(),
            "lookups and heights must be aligned per AIR"
        );
        lookups.iter().zip(heights).fold(acc, |acc, (l, &h)| {
            acc.saturating_add(u128::from(occurrences_per_row(l)).saturating_mul(h as u128))
        })
    })
}

/// The LogUp size cap `N ≤ 2^LOGUP_ROWS_BITS` (see [`LOGUP_ROWS_BITS`]).
pub fn check_logup_size<'a, F: p3_field::Field + 'a>(
    shards: impl IntoIterator<Item = (&'a [Lookups<F>], &'a [usize])>,
) -> Result<(), ShardedVerifyError> {
    let max_bits = crate::test_hooks::logup_rows_bits();
    let lookup_rows = lookup_rows(shards);
    if lookup_rows > 1u128 << max_bits {
        return Err(ShardedVerifyError::LogupSizeExceeded {
            lookup_rows,
            max_bits,
        });
    }
    Ok(())
}

/// Where one shard sits in the refutation. Never serialized: both sides
/// derive it from the shards' `id_end`s with [`shard_specs`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShardSpec {
    /// First derived id this shard proves.
    pub id_start: u32,
    /// Last derived id this shard proves.
    pub id_end: u32,
    /// Whether this shard ends at the terminal ⊥ (D7).
    pub is_final: bool,
    /// Whether this shard also proves T_input (the formula).
    pub with_input: bool,
}

/// Lay out shards from the first derived id and each shard's last id.
///
/// The spec §9 aggregator rules hold by construction: ranges are contiguous
/// from `id_start`, exactly the last shard is final, and T_input appears in
/// shard 0 only.
///
/// # Panics
///
/// When `id_ends` is empty, not strictly increasing from `id_start`, or
/// reaches the 2^29 id bound (spec §1, P1).
pub fn shard_specs(id_start: u32, id_ends: &[u32]) -> Vec<ShardSpec> {
    assert!(!id_ends.is_empty(), "a sharded proof needs at least one shard");
    let mut start = id_start;
    id_ends
        .iter()
        .enumerate()
        .map(|(i, &id_end)| {
            assert!(
                (id_end as u64) < MAX_ID,
                "shard {i} id_end exceeds 2^29 (spec §1, P1)"
            );
            assert!(id_end >= start, "shard {i} id_end precedes its id_start");
            let spec = ShardSpec {
                id_start: start,
                id_end,
                is_final: i + 1 == id_ends.len(),
                with_input: i == 0,
            };
            start = id_end + 1;
            spec
        })
        .collect()
}

/// One shard's proof and its `id_end` claim, under either config.
#[derive(Serialize, Deserialize)]
#[serde(bound = "")]
pub struct ShardCertificateFor<SC: StarkGenericConfig> {
    pub batch_proof: BatchProof<SC>,
    pub id_end: u32,
}

/// A non-ZK shard.
pub type ShardCertificate = ShardCertificateFor<MyConfig>;

/// A sharded-ZK shard (`zk_sharded.rs`): the batch proof alone. The shard's
/// line range is private: the verifier derives every
/// shard's id base from the declared table heights, so there is no `id_end`.
#[derive(Serialize, Deserialize)]
pub struct ZkShardCertificate {
    pub batch_proof: BatchProof<ZkConfig>,
}

/// A sharded refutation certificate: shards in id order.
#[derive(Serialize, Deserialize)]
#[serde(bound = "")]
pub struct ShardedCertificateFor<SC: StarkGenericConfig> {
    pub shards: Vec<ShardCertificateFor<SC>>,
}

/// Non-ZK sharded certificate, magic `LRUPSHD1`.
pub type ShardedCertificate = ShardedCertificateFor<MyConfig>;

/// Sharded ZK certificate, magic `LRUPZKS4`: the
/// statement `com_F` (once; shard 0 holds T_input) and the shards in id
/// order, each a batch proof with no `id_end` (private shard boundaries).
/// (Earlier formats: `LRUPZKS1`, a public formula with no `com_F`;
/// `LRUPZKS2`, the private formula with the 8-column skeleton and literal
/// range check; `LRUPZKS3`, the private formula with public shard
/// boundaries, every shard carrying its `id_end`. All three are refused by
/// name.)
#[derive(Serialize, Deserialize)]
pub struct ZkShardedCertificate {
    pub formula: crate::FormulaCommitment,
    pub shards: Vec<ZkShardCertificate>,
}

impl<SC: StarkGenericConfig> ShardedCertificateFor<SC> {
    pub fn id_ends(&self) -> Vec<u32> {
        self.shards.iter().map(|s| s.id_end).collect()
    }

    fn to_bytes_with(&self, magic: &[u8; 8]) -> Vec<u8> {
        let mut bytes = magic.to_vec();
        bincode::serialize_into(&mut bytes, self).expect("certificate serialization failed");
        bytes
    }

    fn from_bytes_with(bytes: &[u8], magic: &[u8; 8], what: &str) -> Result<Self, bincode::Error> {
        let body = bytes.strip_prefix(magic).ok_or_else(|| {
            bincode::Error::from(bincode::ErrorKind::Custom(format!(
                "not a {what} certificate (missing magic {})",
                String::from_utf8_lossy(magic)
            )))
        })?;
        bincode::deserialize(body)
    }
}

impl ShardedCertificate {
    /// Serialized form: [`Self::MAGIC`], then bincode. The magic lets a
    /// reader tell a sharded certificate from a monolithic one, whose
    /// bincode opens with a (small) length prefix, and from a sharded ZK one
    /// ([`ZkShardedCertificate::MAGIC`]).
    pub fn to_bytes(&self) -> Vec<u8> {
        self.to_bytes_with(Self::MAGIC)
    }

    /// Decode; fails on any other magic (a ZK sharded certificate included).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, bincode::Error> {
        Self::from_bytes_with(bytes, Self::MAGIC, "non-ZK sharded")
    }

    pub const MAGIC: &[u8; 8] = b"LRUPSHD1";

    /// Whether `bytes` is a serialized (non-ZK) sharded certificate.
    pub fn is_sharded(bytes: &[u8]) -> bool {
        bytes.starts_with(Self::MAGIC)
    }
}

impl ZkShardedCertificate {
    /// Serialized form: [`Self::MAGIC`], then bincode.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Self::MAGIC.to_vec();
        bincode::serialize_into(&mut bytes, self).expect("certificate serialization failed");
        bytes
    }

    /// Decode; fails on any other magic (a non-ZK sharded certificate
    /// included), so a caller who asked for hiding is never handed a
    /// non-hiding proof.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, bincode::Error> {
        if let Some(old) = Self::OLD_MAGICS.iter().find(|m| bytes.starts_with(&m[..])) {
            return Err(bincode::Error::from(bincode::ErrorKind::Custom(format!(
                "an old-format sharded ZK certificate ({}), not accepted by this verifier \
                 ({}); prove again",
                String::from_utf8_lossy(&old[..]),
                String::from_utf8_lossy(Self::MAGIC)
            ))));
        }
        let body = bytes.strip_prefix(Self::MAGIC).ok_or_else(|| {
            bincode::Error::from(bincode::ErrorKind::Custom(
                "not a sharded ZK certificate (missing magic LRUPZKS4)".into(),
            ))
        })?;
        bincode::deserialize(body)
    }

    pub const MAGIC: &[u8; 8] = b"LRUPZKS4";
    /// Earlier sharded ZK formats, recognized only to be refused by name.
    pub const OLD_MAGICS: [&[u8; 8]; 3] = [b"LRUPZKS1", b"LRUPZKS2", b"LRUPZKS3"];

    /// Whether `bytes` is a serialized sharded ZK certificate (current or an
    /// old format, which [`Self::from_bytes`] then refuses by name).
    pub fn is_sharded(bytes: &[u8]) -> bool {
        bytes.starts_with(Self::MAGIC) || Self::OLD_MAGICS.iter().any(|m| bytes.starts_with(&m[..]))
    }
}

/// What a serialized certificate is, from its first bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertificateKind {
    /// `LRUPSHD1`: [`ShardedCertificate`].
    Sharded,
    /// `LRUPZKS4` (or an old `LRUPZKS1`..`LRUPZKS3`, refused on decode):
    /// [`ZkShardedCertificate`].
    ZkSharded,
    /// No magic: a monolithic [`crate::Certificate`] or
    /// [`crate::ZkCertificate`] (plain bincode; the two are told apart only
    /// by decoding and verifying in the requested mode).
    Monolithic,
}

/// Detect a certificate's kind from its magic.
pub fn certificate_kind(bytes: &[u8]) -> CertificateKind {
    if ShardedCertificate::is_sharded(bytes) {
        CertificateKind::Sharded
    } else if ZkShardedCertificate::is_sharded(bytes) {
        CertificateKind::ZkSharded
    } else {
        CertificateKind::Monolithic
    }
}

/// The shard's AIRs in batch order: [input,] derived, hint, conflict, range;
/// T_input at its minimum height (non-ZK).
fn shard_airs(clauses: &[Vec<i32>], input_id_start: usize, spec: &ShardSpec) -> Vec<LrupProofAir> {
    let mut airs = crate::build_airs(
        if spec.with_input { clauses.to_vec() } else { Vec::new() },
        input_id_start,
    );
    if !spec.with_input {
        airs.remove(0);
    }
    airs
}

/// The shard's main traces, in the same order as [`shard_airs`].
fn shard_traces(trace: &Trace, spec: &ShardSpec) -> Vec<RowMajorMatrix<Val>> {
    let mut traces = Vec::from(build_traces(trace, spec.id_end, spec.is_final));
    if !spec.with_input {
        traces.remove(0);
    }
    traces
}

/// The shard's public values, in the same order as [`shard_airs`].
pub(crate) fn shard_pvs(spec: &ShardSpec) -> Vec<Vec<Val>> {
    let mut pvs = build_pvs(spec.id_start, spec.id_end, spec.is_final);
    if !spec.with_input {
        pvs.remove(0);
    }
    pvs
}

fn instances<'a>(
    airs: &'a [LrupProofAir],
    traces: &'a [RowMajorMatrix<Val>],
    pvs: &[Vec<Val>],
) -> Vec<StarkInstance<'a, MyConfig, LrupProofAir>> {
    airs.iter()
        .zip(traces)
        .zip(pvs)
        .map(|((air, trace), pv)| StarkInstance {
            air,
            trace,
            public_values: pv.clone(),
        })
        .collect()
}

/// Prove a parsed refutation as shards ending at `id_ends` (derived ids;
/// the last must be the terminal line's).
///
/// Each shard's trace is generated straight from the proof when that shard
/// is committed or proved, and dropped right after: the whole-refutation
/// trace never exists, and prover memory peaks at the largest shard.
pub fn prove_sharded(proof: &Proof, id_ends: &[u32]) -> (ShardedCertificate, ProveStats) {
    validate_proof_shape(proof);
    assert_eq!(
        id_ends.last(),
        Some(&proof.lrup_lines.last().unwrap().id),
        "the last shard must end at the terminal line"
    );

    let t0 = Instant::now();
    let source = TraceSource::new(proof);
    let trace_gen = Cell::new(t0.elapsed());

    let clauses: Vec<Vec<i32>> = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    let input_id_start = proof.inputs[0].id as usize;
    let (cert, total) = prove_sharded_parts(&clauses, input_id_start, id_ends, |spec| {
        let t = Instant::now();
        let trace = source.shard(spec.id_start..=spec.id_end, spec.with_input);
        trace_gen.set(trace_gen.get() + t.elapsed());
        trace
    });

    let trace_gen = trace_gen.get();
    (
        cert,
        ProveStats {
            trace_gen,
            prove: total.saturating_sub(trace_gen),
        },
    )
}

/// Core sharded prover over raw parts.
///
/// `shard_trace` produces one shard's trace (`TraceSource::shard`, or
/// `lrup_trace::slice` in tests); it is called twice per shard, once per
/// phase, so the caller never has to hold more than one shard. Derived ids
/// start right after the inputs.
///
/// # Panics
///
/// On a bad layout (see [`shard_specs`]), on a final shard holding only the
/// terminal line (its T_derived would be empty, violating `is_real[0] = 1`),
/// or when the cross-shard multiplicity bound or the LogUp size cap
/// ([`LOGUP_ROWS_BITS`]) fails.
pub fn prove_sharded_parts(
    clauses: &[Vec<i32>],
    input_id_start: usize,
    id_ends: &[u32],
    shard_trace: impl Fn(&ShardSpec) -> Trace,
) -> (ShardedCertificate, Duration) {
    let id_start = (input_id_start + clauses.len()) as u32;
    let specs = shard_specs(id_start, id_ends);
    let last = specs.last().unwrap();
    assert!(
        last.id_end > last.id_start,
        "the final shard must hold more than the terminal line"
    );

    let config = make_config();
    let t0 = Instant::now();

    // Phase 1: commit each shard's main traces; keep only the bindings.
    let mut bindings: Vec<ShardBinding<MyConfig>> = Vec::with_capacity(specs.len());
    let mut lookups = Vec::with_capacity(specs.len());
    let mut heights: Vec<Vec<usize>> = Vec::with_capacity(specs.len());
    let n = specs.len();
    for (i, spec) in specs.iter().enumerate() {
        let t = Instant::now();
        let airs = shard_airs(clauses, input_id_start, spec);
        let traces = shard_traces(&shard_trace(spec), spec);
        let pvs = shard_pvs(spec);
        let instances = instances(&airs, &traces, &pvs);
        let prover_data = ProverData::from_instances(&config, &instances);

        bindings.push(commit_main(&config, &instances, &prover_data));
        heights.push(traces.iter().map(|t| t.height()).collect());
        lookups.push(prover_data.common.lookups);
        println!(
            "  commit shard {}/{n} ({}..={}) in {:.3?}",
            i + 1,
            spec.id_start,
            spec.id_end,
            t.elapsed()
        );
    }

    // Fail fast on the bound the verifier checks across shards.
    check_shared_multiplicity_height_bound(
        lookups.iter().zip(&heights).map(|(l, h)| (l.as_slice(), h.as_slice())),
    )
    .expect("LogUp multiplicity height-bound violated across shards");
    check_logup_size(lookups.iter().zip(&heights).map(|(l, h)| (l.as_slice(), h.as_slice())))
        .expect("LogUp size cap violated across shards (LOGUP_ROWS_BITS)");

    let layout = BusLayout::from_lookups(lookups.iter().flatten().flat_map(|l| l.iter()));
    let shared = sample_shared_lookup_challenges(&config, &bindings, layout);

    // Phase 2: rebuild, recommit and prove each shard under the shared pair.
    let shards = specs
        .iter()
        .zip(&bindings)
        .enumerate()
        .map(|(i, (spec, binding))| {
            let t = Instant::now();
            let airs = shard_airs(clauses, input_id_start, spec);
            let traces = shard_traces(&shard_trace(spec), spec);
            let pvs = shard_pvs(spec);
            let instances = instances(&airs, &traces, &pvs);
            let prover_data = ProverData::from_instances(&config, &instances);

            let batch_proof = prove_batch_shared(&config, &instances, &prover_data, &shared);
            assert!(
                batch_proof.commitments.main == binding.main_commitment,
                "phase-2 recommit of shard ending at {} diverged from its phase-1 commitment",
                spec.id_end
            );
            println!("  prove shard {}/{n} in {:.3?}", i + 1, t.elapsed());
            ShardCertificate {
                batch_proof,
                id_end: spec.id_end,
            }
        })
        .collect();

    (ShardedCertificate { shards }, t0.elapsed())
}

/// Verify a sharded certificate against the CNF formula. The verifier input
/// must carry the last shard's `id_end` claim (as with [`crate::verify`]).
pub fn verify_sharded(
    input: &VerifierInput,
    cert: &ShardedCertificate,
) -> Result<Duration, ShardedVerifyError> {
    assert_eq!(
        Some(&input.id_end),
        cert.shards.last().map(|s| &s.id_end),
        "verifier input was parsed with a different id_end than the certificate claims"
    );
    let input_id_start = input.id_start as usize - input.clauses.len();
    verify_sharded_parts(&input.clauses, input_id_start, cert)
}

/// Core sharded verifier over raw parts.
///
/// As with [`crate::verify_shard_parts`], the first derived id comes from the
/// clause list, and every shard's AIRs and common data are rebuilt from
/// scratch; the certificate contributes only proofs and `id_end`s. Besides
/// every shard's batch check, the shards together must pass the cross-shard
/// multiplicity bound and the LogUp size cap ([`LOGUP_ROWS_BITS`]).
pub fn verify_sharded_parts(
    clauses: &[Vec<i32>],
    input_id_start: usize,
    cert: &ShardedCertificate,
) -> Result<Duration, ShardedVerifyError> {
    let id_start = (input_id_start + clauses.len()) as u32;
    let specs = shard_specs(id_start, &cert.id_ends());
    let config = make_config();
    let t0 = Instant::now();

    // Before any shard binding enters the cross-shard transcript.
    for shard in &cert.shards {
        check_cap_sizes(&shard.batch_proof.commitments, &shard.batch_proof.opening_proof)?;
    }

    // Rebuild each shard's statement and the binding its transcript observes.
    let mut statements = Vec::with_capacity(specs.len());
    let mut bindings = Vec::with_capacity(specs.len());
    for (spec, shard) in specs.iter().zip(&cert.shards) {
        let airs = shard_airs(clauses, input_id_start, spec);
        let pvs = shard_pvs(spec);
        let degree_bits = &shard.batch_proof.degree_bits;
        assert_eq!(degree_bits.len(), airs.len(), "shard instance count mismatch");

        let common = ProverData::from_airs_and_degrees(&config, &airs, degree_bits).common;
        bindings.push(shard_binding(&config, &airs, &shard.batch_proof, &pvs, &common)?);
        statements.push((airs, pvs, common));
    }

    // Multiplicities accumulate across shards. `shard_binding` validated the
    // degree bits, and non-ZK they are the trace heights' log2.
    let heights: Vec<Vec<usize>> = cert
        .shards
        .iter()
        .map(|s| s.batch_proof.degree_bits.iter().map(|&b| 1 << b).collect())
        .collect();
    check_shared_multiplicity_height_bound(
        statements
            .iter()
            .zip(&heights)
            .map(|((_, _, common), h)| (common.lookups.as_slice(), h.as_slice())),
    )?;
    // The shared pair serves every shard's lookups: cap their total count.
    check_logup_size(
        statements
            .iter()
            .zip(&heights)
            .map(|((_, _, common), h)| (common.lookups.as_slice(), h.as_slice())),
    )?;

    let layout = BusLayout::from_lookups(
        statements
            .iter()
            .flat_map(|(_, _, common)| common.lookups.iter().flat_map(|l| l.iter())),
    );
    let shared = sample_shared_lookup_challenges(&config, &bindings, layout);

    let mut terminal_sum = Challenge::ZERO;
    for ((airs, pvs, common), shard) in statements.iter().zip(&cert.shards) {
        terminal_sum +=
            verify_batch_shared(&config, airs, &shard.batch_proof, pvs, common, &shared)?;
    }
    if terminal_sum != Challenge::ZERO {
        return Err(LookupError::TerminalSumNonZero.into());
    }
    Ok(t0.elapsed())
}

#[cfg(test)]
mod tests {
    use lrup_air::range::RANGE_BITS;

    use super::*;

    /// TINY's eight input clauses (`lib.rs` tests).
    fn tiny_clauses() -> Vec<Vec<i32>> {
        vec![
            vec![1, 2, -3],
            vec![-1, -2, 3],
            vec![2, 3, -4],
            vec![-2, -3, 4],
            vec![-1, -3, -4],
            vec![1, 3, 4],
            vec![-1, 2, 4],
            vec![1, -2, -4],
        ]
    }

    /// The (packed) lookups the verifier rebuilds for a shard 0 of TINY:
    /// input, derived, hint, conflict, range.
    fn shard0_lookups() -> Vec<Lookups<Val>> {
        let spec = ShardSpec {
            id_start: 9,
            id_end: 13,
            is_final: true,
            with_input: true,
        };
        let airs = shard_airs(&tiny_clauses(), 1, &spec);
        // T_input's height is fixed by the formula (24 literals -> 2^5).
        ProverData::from_airs_and_degrees(&make_config(), &airs, &[5, 3, 4, 3, RANGE_BITS])
            .common
            .lookups
    }

    /// Lookup occurrences per row, AIR by AIR, must be Lean's `Air.occsPerRow`
    /// (`lean/Verifier/V4/Exec/Air.lean`: the tuple counts of each AIR's
    /// `lookups`), or the two verifiers enforce different LogUp size caps.
    #[test]
    fn occurrences_per_row_match_lean() {
        let packed: Vec<u64> = shard0_lookups().iter().map(occurrences_per_row).collect();
        assert_eq!(
            packed,
            [1, 2, 5, 4, 1],
            "input, derived, hint, conflict, range"
        );

        // Same-bus packing keeps every tuple.
        let spec = ShardSpec {
            id_start: 9,
            id_end: 13,
            is_final: true,
            with_input: true,
        };
        let unpacked: Vec<u64> = shard_airs(&tiny_clauses(), 1, &spec)
            .iter()
            .map(|air| occurrences_per_row(&Lookups::<Val>::from_air::<Challenge, _>(air)))
            .collect();
        assert_eq!(unpacked, packed);
    }

    /// `N ≤ 2^55` is accepted, `N = 2^55 + 1` is not; and on realistic shapes
    /// the cap binds long before the multiplicity bound `Σ w·h < p`.
    #[test]
    fn logup_size_cap_boundary() {
        let lookups = shard0_lookups();
        assert_eq!(crate::test_hooks::logup_rows_bits(), LOGUP_ROWS_BITS);

        // The range AIR alone: one occurrence per row.
        let range = &lookups[4..5];
        let at = [1usize << LOGUP_ROWS_BITS];
        let over = [(1usize << LOGUP_ROWS_BITS) + 1];
        assert!(check_logup_size([(range, &at[..])]).is_ok());
        match check_logup_size([(range, &over[..])]) {
            Err(ShardedVerifyError::LogupSizeExceeded {
                lookup_rows,
                max_bits: LOGUP_ROWS_BITS,
            }) if lookup_rows == (1u128 << LOGUP_ROWS_BITS) + 1 => {}
            other => panic!("expected LogupSizeExceeded, got {other:?}"),
        }

        // Non-input shards with every table at 2^31 rows: 11·2^31 + 2^20
        // occurrences each, so 2^20 shards fit and 2^21 do not.
        let rest = &lookups[1..];
        let full = [1usize << 31, 1 << 31, 1 << 31, 1 << RANGE_BITS];
        let shards = |k: usize| (0..k).map(|_| (rest, &full[..]));
        assert_eq!(
            lookup_rows(shards(1)),
            11 * (1u128 << 31) + (1u128 << RANGE_BITS)
        );
        assert!(check_logup_size(shards(1 << 20)).is_ok());
        assert!(matches!(
            check_logup_size(shards(1 << 21)),
            Err(ShardedVerifyError::LogupSizeExceeded { .. })
        ));
        check_shared_multiplicity_height_bound(shards(1 << 21))
            .expect("the multiplicity bound alone would accept 2^21 full shards");
    }
}
