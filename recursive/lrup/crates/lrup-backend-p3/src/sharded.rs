//! Sharded proving (spec §9): one refutation as several batch proofs that
//! share a single LogUp challenge pair.
//!
//! Two phases, so no shard's commitment data outlives its own step:
//!
//! - **Phase A** ([`commit_shards`], [`ShardedProver::commit`]): for each
//!   shard, generate its trace straight from the parsed proof, commit its
//!   main traces and keep only the [`ShardBinding`]. From the bindings:
//!   each shard's binding digest, their Merkle root `B`, and one
//!   `(alpha, beta)` drawn from `"SHRD" | K | B` (`binding_tree`).
//! - **Phase B** ([`prove_shard`], [`ShardedProver::prove_shard`]): prove any
//!   one shard on demand: regenerate its trace, recommit (bit-identically —
//!   the non-ZK PCS is deterministic), and prove under the shared pair. Only
//!   the Phase-A output and the shard's own trace are needed, so shards can
//!   be proved one at a time, in any order, or by separate workers.
//!
//! The verifier recomputes every shard's binding from its proof, the binding
//! tree and the pair, checks each shard under it, and requires the lookup
//! terminals to cancel across all shards rather than within each.
//!
//! Shard layout is never read from the certificate beyond each shard's
//! `id_end`: [`shard_specs`] derives contiguity, the single trailing
//! `is_final`, and T_input-in-shard-0-only, identically on both sides.

use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use p3_batch_stark::{
    BatchProof, BusLayout, BusLayoutError, ProverData, ProvingError, ShardBinding,
    SharedLookupChallenges, StarkGenericConfig, StarkInstance,
    check_shared_multiplicity_height_bound, commit_main,
    prove_batch_shared, replay_shared_lookup_challenges, sample_shared_lookup_challenges,
    shard_binding, verify_batch_shared,
};
use p3_field::PrimeCharacteristicRing;
use p3_lookup::{LookupError, Lookups};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use serde::{Deserialize, Serialize};

use lrup_core::{Proof, VerifierInput};
use lrup_shard::{CapPlan, ShardCaps};
use lrup_trace::{Trace, TraceSource};

use crate::air::LrupProofAir;
use crate::binding_tree::BindingHasher;
use crate::caps::check_cap_sizes;
use crate::config::{Challenge, Digest, MyConfig, Val, make_config};
use crate::error::CertificateError;
use crate::{
    TableHeights, ProveStats, ProveVerifyError, build_airs, build_pvs, build_traces,
    check_degree_bits, check_id_end, validate_proof_shape, verifier_common,
};

mod private;
pub use private::{
    PrivateShardedProver, commit_shard_private, commit_shards_private, finish_commit_private,
    private_formula_commitment, private_shard_airs, private_shard_pvs, private_statement_airs,
    prove_shard_private, prove_sharded_layout_private, verify_sharded_private,
    verify_sharded_private_committed,
};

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
/// # Errors
///
/// When `id_ends` is empty, not strictly increasing from `id_start`, or
/// reaches the 2^29 id bound (spec §1, P1).
pub fn shard_specs(id_start: u32, id_ends: &[u32]) -> Result<Vec<ShardSpec>, CertificateError> {
    if id_ends.is_empty() {
        return Err(CertificateError::NoShards);
    }
    let mut start = id_start;
    let mut specs = Vec::with_capacity(id_ends.len());
    for (i, &id_end) in id_ends.iter().enumerate() {
        check_id_end(start, id_end, Some(i))?;
        specs.push(ShardSpec {
            id_start: start,
            id_end,
            is_final: i + 1 == id_ends.len(),
            with_input: i == 0,
        });
        // Below 2^29, so no overflow.
        start = id_end + 1;
    }
    Ok(specs)
}

/// One shard's proof and its `id_end` claim.
#[derive(Serialize, Deserialize)]
pub struct ShardCertificate {
    pub batch_proof: BatchProof<MyConfig>,
    pub id_end: u32,
}

/// A sharded refutation certificate: shards in id order, plus the grinding
/// witness of the cross-shard transcript that draws the shared LogUp pair
/// (zero at the configured 0 bits).
#[derive(Serialize, Deserialize)]
pub struct ShardedCertificate {
    pub shards: Vec<ShardCertificate>,
    pub lookup_pow_witness: Val,
}

impl ShardedCertificate {
    pub fn id_ends(&self) -> Vec<u32> {
        self.shards.iter().map(|s| s.id_end).collect()
    }

    /// Serialized form: [`Self::MAGIC`], then bincode. The magic lets a
    /// reader tell a sharded certificate from a monolithic one, whose
    /// bincode opens with a (small) length prefix. [`Self::from_bytes`]
    /// rejects trailing bytes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Self::MAGIC.to_vec();
        bincode::serialize_into(&mut bytes, self).expect("certificate serialization failed");
        bytes
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, bincode::Error> {
        let body = bytes.strip_prefix(Self::MAGIC).ok_or_else(|| {
            bincode::Error::from(bincode::ErrorKind::Custom(
                "not a sharded certificate (missing magic)".into(),
            ))
        })?;
        crate::decode_exact(body)
    }

    /// Version 2: the tree-shaped cross-shard transcript (binding digests,
    /// Merkle root, `"SHRD" | K | B`) and the trailing `lookup_pow_witness`.
    /// Version 1 (`LRUPSHD1`) is not accepted.
    pub const MAGIC: &[u8; 8] = b"LRUPSHD2";

    /// Whether `bytes` is a serialized sharded certificate (this version).
    pub fn is_sharded(bytes: &[u8]) -> bool {
        bytes.starts_with(Self::MAGIC)
    }
}

/// How each shard's line-indexed tables (T_derived, T_hint, T_conflict) are
/// padded. T_input (shard 0) always pads to the next power of two of its
/// rows, T_range is always 2^RANGE_BITS (`lrup_air::range::RANGE_BITS`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Padding {
    /// Each table to the next power of two of its rows: the minimum.
    Pow2,
    /// Every table of every shard to exactly its cap, so all shards share one
    /// shape (shard 0 adds T_input).
    Caps(ShardCaps),
}

impl Padding {
    fn heights(&self, shard: usize, trace: &Trace) -> Result<TableHeights, ShardedProveError> {
        match self {
            Self::Pow2 => Ok(TableHeights::pow2(trace)),
            Self::Caps(caps) => {
                let fit = |table: &'static str, rows: usize, cap: u64| {
                    if rows as u64 > cap || !cap.is_power_of_two() {
                        return Err(ShardedProveError::OverCap { shard, table, rows, cap });
                    }
                    Ok(cap as usize)
                };
                Ok(TableHeights {
                    input: trace.input_rows.len().next_power_of_two(),
                    derived: fit("T_derived", trace.derived_rows.len(), caps.derived)?,
                    hint: fit("T_hint", trace.hint_rows.len(), caps.hint)?,
                    conflict: fit("T_conflict", trace.conflict_rows.len(), caps.conflict)?,
                })
            }
        }
    }
}

/// The shards a sharded proof is cut into: where each ends, and how each is
/// padded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardLayout {
    /// Each shard's last derived id, in order; the last is the terminal line.
    pub id_ends: Vec<u32>,
    pub padding: Padding,
}

impl ShardLayout {
    /// Shards ending at `id_ends`, each table padded to its next power of two.
    pub fn pow2(id_ends: Vec<u32>) -> Self {
        Self { id_ends, padding: Padding::Pow2 }
    }

    /// A cap-driven plan (`lrup_shard::plan_caps`): its shards, every
    /// line-indexed table padded to exactly its cap.
    pub fn from_cap_plan(plan: &CapPlan) -> Self {
        Self { id_ends: plan.id_ends(), padding: Padding::Caps(plan.caps) }
    }
}

/// Why the sharded prover could not produce a certificate.
#[derive(Debug)]
pub enum ShardedProveError {
    /// The shard layout is malformed (see [`shard_specs`]).
    Layout(CertificateError),
    /// The last shard must end at the proof's terminal line.
    LastShardNotTerminal { last_id_end: u32, terminal: u32 },
    /// The final shard holds only the terminal line: its T_derived would be
    /// empty, violating `is_real[0] = 1` (spec §3).
    FinalShardOnlyTerminal,
    /// A shard's table has more rows than its cap.
    OverCap { shard: usize, table: &'static str, rows: usize, cap: u64 },
    /// The statement's buses cannot be laid out for shared challenges.
    BusLayout(BusLayoutError),
    /// The cross-shard LogUp multiplicity bound fails.
    Multiplicity(LookupError),
    /// No such shard.
    ShardIndex { index: usize, num_shards: usize },
    /// [`finish_commit`] was not given shard `position`'s commitment at
    /// `position` (missing, extra, or out of order).
    CommitmentOrder { position: usize, num_shards: usize },
    /// A shard's trace has a different shape (degree bits) or main
    /// commitment than at Phase A: its trace source is not deterministic.
    RecommitMismatch { shard: usize },
    /// The batch prover failed.
    Proving { shard: usize, error: String },
    /// Private-formula mode: the formula does not fit the private T_input.
    PrivateInput(lrup_air::input_private::PrivateInputError),
    /// Private-formula mode: input ids must start at 1.
    PrivateInputStart { first_id: u32 },
    /// A shard committed in the other formula mode (public / private).
    FormulaMode { shard: usize },
}

impl std::fmt::Display for ShardedProveError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Layout(e) => write!(f, "shard layout: {e}"),
            Self::LastShardNotTerminal { last_id_end, terminal } => write!(
                f,
                "the last shard ends at {last_id_end}, not at the terminal line {terminal}"
            ),
            Self::FinalShardOnlyTerminal => {
                write!(f, "the final shard must hold more than the terminal line")
            }
            Self::OverCap { shard, table, rows, cap } => {
                write!(f, "shard {shard}: {table} has {rows} rows, over its cap {cap}")
            }
            Self::BusLayout(e) => write!(f, "bus layout: {e}"),
            Self::Multiplicity(e) => write!(f, "cross-shard multiplicity bound: {e:?}"),
            Self::ShardIndex { index, num_shards } => {
                write!(f, "shard {index} out of range ({num_shards} shards)")
            }
            Self::CommitmentOrder { position, num_shards } => write!(
                f,
                "phase A: shard {position}'s commitment is not in its place ({num_shards} shards)"
            ),
            Self::RecommitMismatch { shard } => write!(
                f,
                "shard {shard}: phase-B recommit diverged from its phase-A binding"
            ),
            Self::Proving { shard, error } => write!(f, "shard {shard}: proving failed: {error}"),
            Self::PrivateInput(e) => write!(f, "private formula: {e}"),
            Self::PrivateInputStart { first_id } => write!(
                f,
                "private formula: input ids must start at 1, the first is {first_id}"
            ),
            Self::FormulaMode { shard } => write!(
                f,
                "shard {shard} was committed in the other formula mode (public / private)"
            ),
        }
    }
}

impl std::error::Error for ShardedProveError {}

impl From<CertificateError> for ShardedProveError {
    fn from(e: CertificateError) -> Self {
        Self::Layout(e)
    }
}

impl From<lrup_air::input_private::PrivateInputError> for ShardedProveError {
    fn from(e: lrup_air::input_private::PrivateInputError) -> Self {
        Self::PrivateInput(e)
    }
}

/// The shard's AIRs in batch order: [input,] derived, hint, conflict, range.
fn shard_airs(clauses: &[Vec<i32>], input_id_start: usize, spec: &ShardSpec) -> Vec<LrupProofAir> {
    let mut airs = build_airs(
        if spec.with_input { clauses.to_vec() } else { Vec::new() },
        input_id_start,
    );
    if !spec.with_input {
        airs.remove(0);
    }
    airs
}

/// The shard's main traces, in the same order as [`shard_airs`].
fn shard_traces(trace: &Trace, spec: &ShardSpec, heights: TableHeights) -> Vec<RowMajorMatrix<Val>> {
    let mut traces = Vec::from(build_traces(trace, spec.id_end, spec.is_final, heights));
    if !spec.with_input {
        traces.remove(0);
    }
    traces
}

/// The shard's public values, in the same order as [`shard_airs`].
fn shard_pvs(spec: &ShardSpec) -> Vec<Vec<Val>> {
    let mut pvs = build_pvs(spec.id_start, spec.id_end, spec.is_final);
    if !spec.with_input {
        pvs.remove(0);
    }
    pvs
}

/// The shared bus table, from the statement's AIRs (all five tables, the
/// union of every shard's subset), never from proofs.
fn statement_bus_layout(clauses: &[Vec<i32>], input_id_start: usize) -> Result<BusLayout, BusLayoutError> {
    let airs = build_airs(clauses.to_vec(), input_id_start);
    let lookups: Vec<Lookups<Val>> = airs
        .iter()
        .map(Lookups::<Val>::from_air::<Challenge, _>)
        .collect();
    BusLayout::from_lookups(lookups.iter().flat_map(|l| l.iter()))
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

/// Un-extended trace heights from a batch's degree bits, which p3 0.9
/// records as `log2(trace height) + is_zk`. These are the heights
/// `check_shared_multiplicity_height_bound` takes; prover and verifier both
/// derive them this way. (Sharding is non-ZK today, so this is `1 << bits`,
/// but the extended height would over-count under ZK.)
fn trace_heights<SC: StarkGenericConfig>(config: &SC, degree_bits: &[usize]) -> Vec<usize> {
    degree_bits.iter().map(|&b| 1 << (b - config.is_zk())).collect()
}

fn proving_error<E: std::fmt::Debug>(shard: usize) -> impl FnOnce(ProvingError<E>) -> ShardedProveError {
    move |e| ShardedProveError::Proving { shard, error: format!("{e:?}") }
}

/// Phase A output: everything needed to prove any shard (Phase B), and the
/// cross-shard values the recursion's leaves and root reproduce.
pub struct ShardedSetup {
    /// Each shard's place in the refutation.
    pub specs: Vec<ShardSpec>,
    pub padding: Padding,
    /// Each shard's binding: shape, degree bits, main commitment, public
    /// values, preprocessed commitment.
    pub bindings: Vec<ShardBinding<MyConfig>>,
    /// `H(binding_i)` per shard (`binding_tree`).
    pub binding_digests: Vec<Digest>,
    /// `B`: the RFC 6962 root over the binding digests.
    pub bindings_root: Digest,
    /// The pair every shard is proved under, with its bus layout.
    pub shared: SharedLookupChallenges<Challenge>,
    /// The cross-shard transcript's grinding witness (travels in the
    /// certificate).
    pub lookup_pow_witness: Val,
}

impl ShardedSetup {
    pub fn num_shards(&self) -> usize {
        self.specs.len()
    }

    pub fn alpha(&self) -> Challenge {
        self.shared.alpha
    }

    pub fn beta(&self) -> Challenge {
        self.shared.beta
    }
}

/// Phase A over raw parts: commit every shard of `layout`, keeping only
/// bindings, and draw the shared pair.
///
/// `shard_trace` produces one shard's trace (`TraceSource::shard`, or
/// `lrup_trace::slice` in tests); it is called once per shard here and must
/// return the same trace when Phase B asks again. Derived ids start right
/// after the inputs.
///
/// The same as [`commit_shard`] for each shard in order, then
/// [`finish_commit`]; a caller may run those commits in parallel instead.
pub fn commit_shards(
    clauses: &[Vec<i32>],
    input_id_start: usize,
    layout: &ShardLayout,
    mut shard_trace: impl FnMut(&ShardSpec) -> Trace,
) -> Result<ShardedSetup, ShardedProveError> {
    let specs = commit_specs(clauses, input_id_start, layout)?;
    let n = specs.len();
    let mut commitments = Vec::with_capacity(n);
    for (i, spec) in specs.iter().enumerate() {
        let t = Instant::now();
        let trace = shard_trace(spec);
        commitments.push(commit_shard(clauses, input_id_start, layout, i, &trace)?);
        println!(
            "  commit shard {}/{n} ({}..={}) in {:.3?}",
            i + 1,
            spec.id_start,
            spec.id_end,
            t.elapsed()
        );
    }
    finish_commit(clauses, input_id_start, layout, commitments)
}

/// The shard specs of `layout` for Phase A: [`shard_specs`] from the first
/// derived id, refusing a final shard that holds only the terminal line.
pub fn commit_specs(
    clauses: &[Vec<i32>],
    input_id_start: usize,
    layout: &ShardLayout,
) -> Result<Vec<ShardSpec>, ShardedProveError> {
    let id_start = (input_id_start + clauses.len()) as u32;
    let specs = shard_specs(id_start, &layout.id_ends)?;
    let last = specs.last().expect("shard_specs rejects an empty layout");
    if last.id_end == last.id_start {
        return Err(ShardedProveError::FinalShardOnlyTerminal);
    }
    Ok(specs)
}

/// One shard's Phase A output ([`commit_shard`]), consumed by
/// [`finish_commit`].
pub struct ShardCommitment {
    index: usize,
    binding: ShardBinding<MyConfig>,
    digest: Digest,
    heights: Vec<usize>,
    lookups: Vec<Lookups<Val>>,
}

/// Phase A for shard `index` of `layout` alone: commit its main traces from
/// `trace` (the shard's trace, as Phase B will regenerate it). Shards are
/// independent here, so they may be committed in any order or in parallel;
/// [`finish_commit`] takes them back in shard order.
pub fn commit_shard(
    clauses: &[Vec<i32>],
    input_id_start: usize,
    layout: &ShardLayout,
    index: usize,
    trace: &Trace,
) -> Result<ShardCommitment, ShardedProveError> {
    let specs = commit_specs(clauses, input_id_start, layout)?;
    let num_shards = specs.len();
    let spec = specs.get(index).ok_or(ShardedProveError::ShardIndex { index, num_shards })?;
    let config = make_config();
    let airs = shard_airs(clauses, input_id_start, spec);
    let traces = shard_traces(trace, spec, layout.padding.heights(index, trace)?);
    let pvs = shard_pvs(spec);
    let instances = instances(&airs, &traces, &pvs);
    let prover_data =
        ProverData::from_instances(&config, &instances).map_err(proving_error(index))?;

    let binding = commit_main(&config, &instances, &prover_data).map_err(proving_error(index))?;
    let digest = BindingHasher::new().binding_digest(&binding);
    let heights = trace_heights(&config, &binding.degree_bits);
    debug_assert!(heights.iter().zip(&traces).all(|(&h, t)| h == t.height()));
    Ok(ShardCommitment { index, binding, digest, heights, lookups: prover_data.common.lookups })
}

/// The end of Phase A: from every shard's [`commit_shard`] output, in shard
/// order, check the cross-shard multiplicity bound, compute `B` and draw the
/// shared pair.
pub fn finish_commit(
    clauses: &[Vec<i32>],
    input_id_start: usize,
    layout: &ShardLayout,
    commitments: Vec<ShardCommitment>,
) -> Result<ShardedSetup, ShardedProveError> {
    let specs = commit_specs(clauses, input_id_start, layout)?;
    let n = specs.len();
    // Exactly shard i's commitment at position i (the first mismatch, or n if there are extras).
    if let Some(position) =
        (0..=n).find(|&i| commitments.get(i).map(|c| c.index) != (i < n).then_some(i))
    {
        return Err(ShardedProveError::CommitmentOrder { position, num_shards: n });
    }
    let bus_layout =
        statement_bus_layout(clauses, input_id_start).map_err(ShardedProveError::BusLayout)?;

    // Fail fast on the bound the verifier checks across shards.
    check_shared_multiplicity_height_bound(
        commitments.iter().map(|c| (c.lookups.as_slice(), c.heights.as_slice())),
    )
    .map_err(ShardedProveError::Multiplicity)?;

    let mut bindings = Vec::with_capacity(n);
    let mut digests = Vec::with_capacity(n);
    for c in commitments {
        bindings.push(c.binding);
        digests.push(c.digest);
    }
    let root = BindingHasher::new().root(&digests).expect("at least one shard");
    let (shared, lookup_pow_witness) =
        sample_shared_lookup_challenges(&make_config(), n, &root, bus_layout);

    Ok(ShardedSetup {
        specs,
        padding: layout.padding,
        bindings,
        binding_digests: digests,
        bindings_root: root,
        shared,
        lookup_pow_witness,
    })
}

/// Phase B over raw parts: prove shard `index` of `setup` from its trace
/// (the same trace Phase A committed).
pub fn prove_shard(
    clauses: &[Vec<i32>],
    input_id_start: usize,
    setup: &ShardedSetup,
    index: usize,
    trace: &Trace,
) -> Result<ShardCertificate, ShardedProveError> {
    let num_shards = setup.num_shards();
    let (Some(spec), Some(binding)) = (setup.specs.get(index), setup.bindings.get(index)) else {
        return Err(ShardedProveError::ShardIndex { index, num_shards });
    };
    let config = make_config();
    let airs = shard_airs(clauses, input_id_start, spec);
    let traces = shard_traces(trace, spec, setup.padding.heights(index, trace)?);
    let pvs = shard_pvs(spec);
    let instances = instances(&airs, &traces, &pvs);
    let prover_data =
        ProverData::from_instances(&config, &instances).map_err(proving_error(index))?;

    let batch_proof = prove_batch_shared(&config, &instances, &prover_data, &setup.shared)
        .map_err(proving_error(index))?;
    if batch_proof.commitments.main != binding.main_commitment
        || batch_proof.degree_bits != binding.degree_bits
    {
        return Err(ShardedProveError::RecommitMismatch { shard: index });
    }
    Ok(ShardCertificate { batch_proof, id_end: spec.id_end })
}

/// Sharded prover over a parsed proof: Phase A on construction, then any
/// shard on demand. Each shard's trace is generated straight from the proof
/// when it is committed or proved and dropped right after, so the
/// whole-refutation trace never exists and memory peaks at the largest shard.
pub struct ShardedProver<'p> {
    source: TraceSource<'p>,
    clauses: Vec<Vec<i32>>,
    input_id_start: usize,
    setup: ShardedSetup,
    /// Time spent generating traces, in nanoseconds.
    trace_nanos: AtomicU64,
}

impl<'p> ShardedProver<'p> {
    /// Phase A: commit every shard of `layout` and draw the shared pair.
    ///
    /// # Panics
    ///
    /// When `proof` breaks the preprocessing contract (`validate_proof_shape`).
    pub fn commit(proof: &'p Proof, layout: &ShardLayout) -> Result<Self, ShardedProveError> {
        validate_proof_shape(proof);
        let terminal = proof.lrup_lines.last().unwrap().id;
        if layout.id_ends.last() != Some(&terminal) {
            return Err(ShardedProveError::LastShardNotTerminal {
                last_id_end: layout.id_ends.last().copied().unwrap_or(0),
                terminal,
            });
        }
        let t = Instant::now();
        let source = TraceSource::new(proof);
        let trace_nanos = AtomicU64::new(t.elapsed().as_nanos() as u64);
        let clauses: Vec<Vec<i32>> = proof.inputs.iter().map(|c| c.lits.clone()).collect();
        let input_id_start = proof.inputs[0].id as usize;
        let setup = commit_shards(&clauses, input_id_start, layout, |spec| {
            let t = Instant::now();
            let trace = source.shard(spec.id_start..=spec.id_end, spec.with_input);
            trace_nanos.fetch_add(t.elapsed().as_nanos() as u64, Ordering::Relaxed);
            trace
        })?;
        Ok(Self { source, clauses, input_id_start, setup, trace_nanos })
    }

    pub fn setup(&self) -> &ShardedSetup {
        &self.setup
    }

    pub fn num_shards(&self) -> usize {
        self.setup.num_shards()
    }

    /// The grinding witness the certificate carries.
    pub fn lookup_pow_witness(&self) -> Val {
        self.setup.lookup_pow_witness
    }

    /// Phase B: prove shard `index` alone.
    pub fn prove_shard(&self, index: usize) -> Result<ShardCertificate, ShardedProveError> {
        let spec = self.setup.specs.get(index).ok_or(ShardedProveError::ShardIndex {
            index,
            num_shards: self.num_shards(),
        })?;
        let t = Instant::now();
        let trace = self.source.shard(spec.id_start..=spec.id_end, spec.with_input);
        self.trace_nanos.fetch_add(t.elapsed().as_nanos() as u64, Ordering::Relaxed);
        prove_shard(&self.clauses, self.input_id_start, &self.setup, index, &trace)
    }

    /// Every shard proof in order, one at a time.
    pub fn shard_proofs(
        &self,
    ) -> impl Iterator<Item = Result<ShardCertificate, ShardedProveError>> + '_ {
        (0..self.num_shards()).map(|i| {
            let t = Instant::now();
            let shard = self.prove_shard(i);
            println!("  prove shard {}/{} in {:.3?}", i + 1, self.num_shards(), t.elapsed());
            shard
        })
    }

    /// Prove every shard and assemble the certificate.
    pub fn certificate(&self) -> Result<ShardedCertificate, ShardedProveError> {
        Ok(ShardedCertificate {
            shards: self.shard_proofs().collect::<Result<_, _>>()?,
            lookup_pow_witness: self.lookup_pow_witness(),
        })
    }

    /// Time spent generating traces so far.
    pub fn trace_time(&self) -> Duration {
        Duration::from_nanos(self.trace_nanos.load(Ordering::Relaxed))
    }
}

fn prove_with_layout(proof: &Proof, layout: &ShardLayout) -> (ShardedCertificate, ProveStats) {
    let t0 = Instant::now();
    let prover = ShardedProver::commit(proof, layout).unwrap_or_else(|e| panic!("{e}"));
    let cert = prover.certificate().unwrap_or_else(|e| panic!("{e}"));
    let trace_gen = prover.trace_time();
    let prove = t0.elapsed().saturating_sub(trace_gen);
    (cert, ProveStats { trace_gen, prove })
}

/// Prove a parsed refutation as shards ending at `id_ends` (derived ids;
/// the last must be the terminal line's), each table padded to its next
/// power of two.
///
/// # Panics
///
/// On a malformed layout or proof (see [`ShardedProveError`]).
pub fn prove_sharded(proof: &Proof, id_ends: &[u32]) -> (ShardedCertificate, ProveStats) {
    prove_with_layout(proof, &ShardLayout::pow2(id_ends.to_vec()))
}

/// Prove a parsed refutation along a cap-driven plan (`lrup_shard::plan_caps`):
/// every line-indexed table of every shard padded to exactly its cap, so all
/// middle shards share one shape.
///
/// # Panics
///
/// On a malformed plan or proof (see [`ShardedProveError`]).
pub fn prove_sharded_capped(proof: &Proof, plan: &CapPlan) -> (ShardedCertificate, ProveStats) {
    prove_with_layout(proof, &ShardLayout::from_cap_plan(plan))
}

/// Core sharded prover over raw parts and any layout: Phase A, then every
/// shard in order. `shard_trace` is called twice per shard, once per phase,
/// so the caller never has to hold more than one shard.
pub fn prove_sharded_layout(
    clauses: &[Vec<i32>],
    input_id_start: usize,
    layout: &ShardLayout,
    shard_trace: impl Fn(&ShardSpec) -> Trace,
) -> Result<(ShardedCertificate, Duration), ShardedProveError> {
    let t0 = Instant::now();
    let setup = commit_shards(clauses, input_id_start, layout, &shard_trace)?;
    let shards = setup
        .specs
        .iter()
        .enumerate()
        .map(|(i, spec)| prove_shard(clauses, input_id_start, &setup, i, &shard_trace(spec)))
        .collect::<Result<_, _>>()?;
    let cert = ShardedCertificate { shards, lookup_pow_witness: setup.lookup_pow_witness };
    Ok((cert, t0.elapsed()))
}

/// [`prove_sharded_layout`] with power-of-two padding.
///
/// # Panics
///
/// On a bad layout (see [`shard_specs`]), on a final shard holding only the
/// terminal line (its T_derived would be empty, violating `is_real[0] = 1`),
/// or when the cross-shard multiplicity bound fails.
pub fn prove_sharded_parts(
    clauses: &[Vec<i32>],
    input_id_start: usize,
    id_ends: &[u32],
    shard_trace: impl Fn(&ShardSpec) -> Trace,
) -> (ShardedCertificate, Duration) {
    prove_sharded_layout(clauses, input_id_start, &ShardLayout::pow2(id_ends.to_vec()), shard_trace)
        .unwrap_or_else(|e| panic!("{e}"))
}

/// One shard's values from a successful verification: what a
/// recursion leaf for this shard must reproduce.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardVerification {
    pub spec: ShardSpec,
    /// `H(binding)` of the binding recomputed from the shard's proof.
    pub binding_digest: Digest,
    /// The sum of the shard's lookup terminals.
    pub terminal_sum: Challenge,
}

/// A successful sharded verification, with its intermediate values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardedVerification {
    pub shards: Vec<ShardVerification>,
    /// `B`, the binding tree's root.
    pub bindings_root: Digest,
    pub alpha: Challenge,
    pub beta: Challenge,
    pub elapsed: Duration,
}

/// The formula commitment: shard 0's transparent preprocessed commitment
/// (T_input and T_range, one Merkle cap), rebuilt from the CNF exactly as
/// [`verify_sharded_parts`] rebuilds it for a shard 0 whose proof has
/// `shard0_degree_bits` (batch order: input, derived, hint, conflict, range).
/// The degree bits are validated first, as that verifier validates them
/// (instance count, the PCS's height bounds, the preprocessed tables' fixed
/// heights). `input.id_end` is not read.
///
/// For verifiers of proofs about a sharded certificate (lrup-recursion's
/// outer verifier), which compare it with a commitment the proof exports.
pub fn formula_commitment(
    input: &VerifierInput,
    shard0_degree_bits: &[usize],
) -> Result<crate::config::Cap, ProveVerifyError> {
    let input_id_start = input.id_start as usize - input.clauses.len();
    let airs = build_airs(input.clauses.clone(), input_id_start);
    let config = make_config();
    check_degree_bits(&config, &airs, shard0_degree_bits, Some(0))?;
    let common = verifier_common(&config, &airs, shard0_degree_bits)?;
    Ok(common
        .preprocessed
        .expect("T_input and T_range are preprocessed")
        .commitment)
}

/// Verify a sharded certificate against the CNF formula. The verifier input
/// must carry the last shard's `id_end` claim (as with [`crate::verify`]).
pub fn verify_sharded(
    input: &VerifierInput,
    cert: &ShardedCertificate,
) -> Result<ShardedVerification, ProveVerifyError> {
    let last = cert.shards.last().ok_or(CertificateError::NoShards)?;
    crate::check_input_id_end(input, last.id_end)?;
    let input_id_start = input.id_start as usize - input.clauses.len();
    verify_sharded_parts(&input.clauses, input_id_start, cert)
}

/// Core sharded verifier over raw parts.
///
/// As with [`crate::verify_shard_parts`], the first derived id comes from the
/// clause list, and every shard's AIRs and common data are rebuilt from
/// scratch; the certificate contributes only proofs, `id_end`s and the
/// cross-shard grinding witness.
///
/// The caller obligations of the vendored fork (`FORK.md`, "Soundness") are
/// discharged here: the pair is re-derived from the bindings of exactly the
/// proofs being verified (in certificate order, with `K` their count), the
/// bus layout comes from the statement's AIRs, the cross-shard multiplicity
/// bound is checked, and the shards' terminal sums must add up to zero.
pub fn verify_sharded_parts(
    clauses: &[Vec<i32>],
    input_id_start: usize,
    cert: &ShardedCertificate,
) -> Result<ShardedVerification, ProveVerifyError> {
    let id_start = (input_id_start + clauses.len()) as u32;
    let specs = shard_specs(id_start, &cert.id_ends())?;
    let config = make_config();
    let t0 = Instant::now();

    // Before any shard binding enters the cross-shard transcript.
    for shard in &cert.shards {
        check_cap_sizes(&shard.batch_proof.commitments, &shard.batch_proof.opening_proof)?;
    }

    // Rebuild each shard's statement and the binding its transcript observes.
    let hasher = BindingHasher::new();
    let mut statements = Vec::with_capacity(specs.len());
    let mut digests = Vec::with_capacity(specs.len());
    for (i, (spec, shard)) in specs.iter().zip(&cert.shards).enumerate() {
        let airs = shard_airs(clauses, input_id_start, spec);
        let pvs = shard_pvs(spec);
        let degree_bits = &shard.batch_proof.degree_bits;
        check_degree_bits(&config, &airs, degree_bits, Some(i))?;
        let common = verifier_common(&config, &airs, degree_bits)?;
        let binding = shard_binding(&config, &airs, &shard.batch_proof, &pvs, &common)?;
        digests.push(hasher.binding_digest(&binding));
        statements.push((airs, pvs, common));
    }

    // Multiplicities accumulate across shards. The degree bits were validated
    // by `check_degree_bits` (each at least `is_zk`, below the PCS maximum).
    let heights: Vec<Vec<usize>> = cert
        .shards
        .iter()
        .map(|s| trace_heights(&config, &s.batch_proof.degree_bits))
        .collect();
    check_shared_multiplicity_height_bound(
        statements
            .iter()
            .zip(&heights)
            .map(|((_, _, common), h)| (common.lookups.as_slice(), h.as_slice())),
    )?;

    let bus_layout = statement_bus_layout(clauses, input_id_start)?;
    let root = hasher.root(&digests).expect("shard_specs rejects an empty certificate");
    let num_shards = crate::test_hooks::shard_count_override().unwrap_or(specs.len());
    let shared = replay_shared_lookup_challenges(
        &config,
        num_shards,
        &root,
        bus_layout,
        cert.lookup_pow_witness,
    )?;

    let mut terminal_sum = Challenge::ZERO;
    let mut shards = Vec::with_capacity(specs.len());
    for (((airs, pvs, common), shard), (spec, digest)) in
        statements.iter().zip(&cert.shards).zip(specs.iter().zip(digests))
    {
        let t = verify_batch_shared(&config, airs, &shard.batch_proof, pvs, common, &shared)?;
        terminal_sum += t;
        shards.push(ShardVerification { spec: *spec, binding_digest: digest, terminal_sum: t });
    }
    if terminal_sum != Challenge::ZERO {
        return Err(LookupError::TerminalSumNonZero.into());
    }
    Ok(ShardedVerification {
        shards,
        bindings_root: root,
        alpha: shared.alpha,
        beta: shared.beta,
        elapsed: t0.elapsed(),
    })
}
