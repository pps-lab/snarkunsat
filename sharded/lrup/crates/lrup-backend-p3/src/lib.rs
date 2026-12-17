mod air;
mod caps;
mod config;
mod matrix;
mod sharded;
mod zk_config;

#[cfg(feature = "test-hooks")]
#[doc(hidden)]
pub mod test_hooks;
#[cfg(not(feature = "test-hooks"))]
mod test_hooks {
    pub(crate) const fn wrap<M>(inner: M) -> M {
        inner
    }
    pub(crate) const fn cap_check_disabled() -> bool {
        false
    }
    pub(crate) const fn logup_rows_bits() -> u32 {
        crate::sharded::LOGUP_ROWS_BITS
    }
}

use std::time::{Duration, Instant};

use p3_batch_stark::{
    BatchProof, BatchVerificationError, ProverData, StarkGenericConfig, StarkInstance,
    prove_batch, verify_batch,
};
use p3_air::BaseAir;
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use serde::{Deserialize, Serialize};

use lrup_air::input::InputAir;
use lrup_air::derived::DerivedAir;
use lrup_air::hint::HintAir;
use lrup_air::conflict::ConflictAir;
use lrup_air::range::{RANGE_BITS, RangeAir};
use lrup_core::{Proof, VerifierInput};
use lrup_shard::{CostModel, TableWidths};
use lrup_trace::{Trace, check_chain_lengths, generate};

use air::LrupProofAir;
use config::{MyConfig, Val, make_config};
use zk_config::{ZkConfig, make_zk_commit_config, make_zk_config};

/// The challenge (extension) field of the non-ZK config.
pub use config::Challenge;
pub use sharded::{
    LOGUP_ROWS_BITS, ShardCertificate, ShardSpec, ShardedCertificate, ShardedVerifyError,
    check_logup_size, lookup_rows, occurrences_per_row, prove_sharded, prove_sharded_parts,
    shard_specs, verify_sharded, verify_sharded_parts,
};

type F = Val;

pub type ProveVerifyError = BatchVerificationError<config::PcsError>;
pub type ZkProveVerifyError = BatchVerificationError<zk_config::ZkPcsError>;

/// The portable STARK certificate: everything the verifier needs beyond the
/// CNF formula itself. `id_end` is the prover's claim about the final derived
/// id; the verifier binds it into the public values, so a lie here just makes
/// the batch proof fail to verify.
///
/// Generic over the STARK config so the ZK and non-ZK modes share one type;
/// `Certificate` is the non-ZK alias.
#[derive(Serialize, Deserialize)]
#[serde(bound = "")]
pub struct CertificateFor<SC: StarkGenericConfig> {
    pub batch_proof: BatchProof<SC>,
    pub id_end: u32,
}

pub type Certificate = CertificateFor<MyConfig>;
pub type ZkCertificate = CertificateFor<ZkConfig>;

impl<SC: StarkGenericConfig> CertificateFor<SC> {
    pub fn to_bytes(&self) -> Vec<u8> {
        bincode::serialize(self).expect("certificate serialization failed")
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, bincode::Error> {
        bincode::deserialize(bytes)
    }
}

pub struct ProveStats {
    pub trace_gen: Duration,
    pub prove: Duration,
}

/// Spec §1 (P1): all clause ids must stay below 2^29, the implementation's id bound. The id-gap range argument
/// (h < line via the hi/lo limb lookups against RANGE, 2^RANGE_BITS rows) is
/// only wraparound-free when every id in the system is an integer well below
/// p - 2^29.
const MAX_ID: u64 = 1 << 29;

/// THIS FUNCTION IS JUST A CHECK TO MAKE SURE THE UNSAT PROOF CAN BE CERTIFIED.
/// Enforce the preprocessing contract the AIR assumes (spec §0) on the parts
/// the constraint system cannot see: id numbering and bounds, and the chain
/// length T_range can order-check (at most 2^RANGE_BITS unit hints per derived
/// clause, spec §0.5). Everything else (chain validity, one unit per hint,
/// terminal ⊥) is enforced in-circuit.
pub fn validate_proof_shape(proof: &Proof) {
    assert!(!proof.inputs.is_empty(), "proof has no input clauses");
    assert!(!proof.lrup_lines.is_empty(), "proof has no derived lines");

    let input_start = proof.inputs[0].id as u64;
    for (i, c) in proof.inputs.iter().enumerate() {
        assert_eq!(
            c.id as u64,
            input_start + i as u64,
            "input clause ids must be consecutive"
        );
        assert!(!c.lits.is_empty(), "input clause {} is empty", c.id);
    }

    // Derived ids continue directly after the inputs. This keeps the COPY id
    // space collision-free: no derived segment can shadow an input clause id.
    let derived_start = proof.inputs.last().unwrap().id as u64 + 1;
    for (i, l) in proof.lrup_lines.iter().enumerate() {
        assert_eq!(
            l.id as u64,
            derived_start + i as u64,
            "derived line ids must be consecutive after the last input id"
        );
    }

    // The last hint of a line is its conflict copy, so a single-hint line has no
    // unit copy in the hint table, whose `line` column may only step by 0 or 1
    // between rows (hint.rs, H8): the trace would violate the AIR and the
    // certificate could never verify. Preprocessing remaps such re-derivations.
    for l in &proof.lrup_lines {
        assert!(
            l.hints.len() >= 2,
            "derived line {} has a single hint; remap it with preprocessing/remove_deletions.py",
            l.id
        );
    }

    let id_end = proof.lrup_lines.last().unwrap().id as u64;
    assert!(id_end < MAX_ID, "id space exceeds 2^29 (spec §1, P1)");

    // Spec §0.5: a chain of k unit hints looks up order offsets up to k - 1
    // in T_range, so k <= 2^RANGE_BITS. Beyond it no trace exists.
    if let Err(e) = check_chain_lengths(proof) {
        panic!("{e}");
    }

    assert!(
        proof.lrup_lines.last().unwrap().clause_lits.is_empty(),
        "final derived line must be the empty clause"
    );
}

/// The five AIR instances, in batch order: input, derived, hint, conflict, range.
fn build_airs(clauses: Vec<Vec<i32>>, input_id_start: usize) -> Vec<LrupProofAir> {
    vec![
        LrupProofAir::Input(InputAir {
            id_start: input_id_start,
            clauses,
        }),
        LrupProofAir::Derived(DerivedAir),
        LrupProofAir::Hint(HintAir),
        LrupProofAir::Conflict(ConflictAir),
        LrupProofAir::Range(RangeAir),
    ]
}

/// The five main traces, in batch order matching `build_airs`.
fn build_traces(trace: &Trace, id_end: u32, is_final: bool) -> [RowMajorMatrix<Val>; 5] {
    [
        matrix::input_main_trace(trace),
        matrix::derived_main_trace(trace, id_end, is_final),
        matrix::hint_main_trace(trace, id_end),
        matrix::conflict_main_trace(trace, id_end),
        matrix::range_main_trace(trace),
    ]
}

/// Prover peak bytes per committed cell under `MyConfig` (non-ZK,
/// log_blowup 1, degree-3 extension, Poseidon2 width 12). Cells count LogUp
/// aux columns at their base-field width (`cost_model`), so the extension
/// degree enters mostly through the widths, not here. Recalibrate whenever
/// the FRI parameters, extension degree, hash, or ZK mode change.
///
/// This constant covers the line-indexed tables and T_input only; T_range
/// has its own rate, [`RANGE_BYTES_PER_CELL`]. Calibrated (spec
/// v4.1, Linux, 32 threads) as (VmHWM − post-parse RSS − T_range cells ×
/// `RANGE_BYTES_PER_CELL`) / other committed cells, on shards whose tallest
/// table is T_hint (the regime of large shards): 4col100_9_5 monolithic
/// (T_hint 2^24, 440.5M cells, 26.88 GiB) ≈ 62.2; 4col100_9_5 under
/// `--mem-budget 8G` (peak shard T_hint 2^22, 103.3M cells, 7.43 GiB) ≈ 62.9.
/// 63 rounds the larger up.
/// Small shards, where the 2^20 T_range sets every Merkle tree's height,
/// measure less per line-table cell and the planner over-predicts them.
const BYTES_PER_CELL: f64 = 63.0;

/// Prover bytes per T_range cell (`RANGE_ROWS` rows x its committed width),
/// a fixed floor of every shard: the table is one column wide but, at
/// 2^RANGE_BITS rows, it is the tallest table of most small shards and so sets
/// the height of the main, preprocessed, permutation and quotient Merkle
/// trees and of FRI. Measured (RANGE_BITS = 20, spec v4.1: T_range
/// is 8 cells wide) on TINY, where everything but T_range is negligible:
/// Linux VmHWM 1.347 GiB (three runs within 1.2 MB, 32 threads) minus 2.98 MiB
/// post-parse RSS over 8.39M T_range cells ≈ 172.0. Recalibrate whenever
/// `RANGE_BITS` or the extension degree changes.
const RANGE_BYTES_PER_CELL: f64 = 172.0;

/// Safety margin the shard planner adds on top of each prediction.
const PLAN_HEADROOM: f64 = 0.10;

/// The shard planner's cost model for `MyConfig`. Widths are read from the
/// real AIRs and the packed lookup layout, not hard-coded, so they track AIR
/// changes; only the per-cell constant is empirical.
pub fn cost_model() -> CostModel {
    // Any small instance has the same layout: widths and lookup packing do
    // not depend on the formula or the trace heights.
    let airs = build_airs(vec![vec![1, 2]; 4], 0);
    let degree_bits = [3, 3, 3, 3, RANGE_BITS];
    let config = make_config();
    let common = ProverData::from_airs_and_degrees(&config, &airs, &degree_bits).common;

    let ext = <config::Challenge as BasedVectorSpace<Val>>::DIMENSION;
    let committed = |i: usize| {
        let air = &airs[i];
        let prep = <LrupProofAir as BaseAir<F>>::preprocessed_width(air);
        let main = <LrupProofAir as BaseAir<F>>::width(air);
        let n_lookups = common.lookups[i].len();
        let perm = if n_lookups > 0 { (n_lookups + 1) * ext } else { 0 };
        (prep + main + perm) as u64
    };

    CostModel {
        widths: TableWidths {
            input: committed(0),
            derived: committed(1),
            hint: committed(2),
            conflict: committed(3),
            range: committed(4),
        },
        bytes_per_cell: BYTES_PER_CELL,
        range_bytes_per_cell: RANGE_BYTES_PER_CELL,
        headroom: PLAN_HEADROOM,
    }
}

fn print_trace_dims(airs: &[LrupProofAir], traces: &[RowMajorMatrix<Val>], lookup_counts: &[usize]) {
    let names = ["input", "derived", "hint", "conflict", "range"];
    let ext_degree = <config::Challenge as BasedVectorSpace<Val>>::DIMENSION;
    println!("trace dimensions (padded rows x total cols [prep + main + perm]):");
    for (i, (air, trace)) in airs.iter().zip(traces.iter()).enumerate() {
        let rows = trace.height();
        let prep = <LrupProofAir as BaseAir<F>>::preprocessed_width(air);
        let main = <LrupProofAir as BaseAir<F>>::width(air);
        let n_lookups = lookup_counts[i];
        let perm = if n_lookups > 0 { (n_lookups + 1) * ext_degree } else { 0 };
        let total = prep + main + perm;
        println!("  {:>8}: {:>8} x {:<4} [{} + {} + {}]", names[i], rows, total, prep, main, perm);
    }
}

/// Public values per instance, in batch order. Derived, hint, and conflict
/// take (id_start, id_end); DerivedAir gets a third value, is_final (spec §1:
/// 1 iff this proof ends at the terminal ⊥, via D7). Input and range declare
/// none (InputAir's skeleton is preprocessed, so `id_start` binds through the
/// public clause list, not a public value).
fn build_pvs(id_start: u32, id_end: u32, is_final: bool) -> Vec<Vec<Val>> {
    let derived_pvs = vec![
        F::from_u32(id_start),
        F::from_u32(id_end),
        F::from_bool(is_final),
    ];
    let other_pvs = vec![F::from_u32(id_start), F::from_u32(id_end)];
    vec![vec![], derived_pvs, other_pvs.clone(), other_pvs, vec![]]
}

/// Run the prover on a parsed LRUP proof, producing a portable certificate.
pub fn prove(proof: &Proof) -> (Certificate, ProveStats) {
    validate_proof_shape(proof);

    let t0 = Instant::now();
    let trace = generate(proof);
    let trace_gen = t0.elapsed();

    let clauses = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    let input_id_start = proof.inputs[0].id as usize;
    let id_start = proof.lrup_lines[0].id;
    let id_end = proof.lrup_lines.last().unwrap().id;

    let (cert, prove) = prove_parts(clauses, input_id_start, &trace, id_start, id_end);
    (cert, ProveStats { trace_gen, prove })
}

/// ZK variant of [`prove`]: the certificate hides the refutation itself
/// (derived clauses, hints, propagation trace), revealing only the formula,
/// `id_end`, and the padded trace heights.
pub fn prove_zk(proof: &Proof) -> (ZkCertificate, ProveStats) {
    validate_proof_shape(proof);

    let t0 = Instant::now();
    let trace = generate(proof);
    let trace_gen = t0.elapsed();

    let clauses = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    let input_id_start = proof.inputs[0].id as usize;
    let id_start = proof.lrup_lines[0].id;
    let id_end = proof.lrup_lines.last().unwrap().id;

    let (cert, prove) = prove_parts_zk(clauses, input_id_start, &trace, id_start, id_end);
    (cert, ProveStats { trace_gen, prove })
}

/// Core prover over raw parts. Public so soundness tests can feed a fully
/// hand-forged trace (one that never came from a real proof).
pub fn prove_parts(
    clauses: Vec<Vec<i32>>,
    input_id_start: usize,
    trace: &Trace,
    id_start: u32,
    id_end: u32,
) -> (Certificate, Duration) {
    prove_shard_parts(clauses, input_id_start, trace, id_start, id_end, true)
}

/// [`prove_parts`] with an explicit `is_final` (spec §9). With
/// `is_final = false` the certificate claims only that every line in
/// `id_start..=id_end` is implied by the formula — a refutation prefix —
/// and T_derived must cover `id_end` itself (D7).
pub fn prove_shard_parts(
    clauses: Vec<Vec<i32>>,
    input_id_start: usize,
    trace: &Trace,
    id_start: u32,
    id_end: u32,
    is_final: bool,
) -> (Certificate, Duration) {
    let airs = build_airs(clauses, input_id_start);
    let traces = build_traces(trace, id_end, is_final);
    let pvs = build_pvs(id_start, id_end, is_final);

    let instances: Vec<StarkInstance<'_, MyConfig, LrupProofAir>> = airs
        .iter()
        .zip(traces.iter())
        .zip(pvs.iter())
        .map(|((air, trace), pv)| StarkInstance {
            air,
            trace,
            public_values: pv.clone(),
        })
        .collect();

    let config = make_config();

    let prover_data = ProverData::from_instances(&config, &instances);

    let lookup_counts: Vec<usize> = prover_data.common.lookups.iter().map(|l| l.len()).collect();
    print_trace_dims(&airs, &traces, &lookup_counts);

    let t0 = Instant::now();
    let batch_proof = prove_batch(&config, &instances, &prover_data);
    let prove = t0.elapsed();

    (Certificate { batch_proof, id_end }, prove)
}

/// ZK core prover. Identical statement and traces, but proved under
/// `ZkConfig`. The preprocessed commitment is built with the deterministic
/// commit config (the verifier recomputes it transparently); everything
/// witness-related is committed by the entropy config, whose salts and
/// blinding polynomials are what make the proof hiding.
pub fn prove_parts_zk(
    clauses: Vec<Vec<i32>>,
    input_id_start: usize,
    trace: &Trace,
    id_start: u32,
    id_end: u32,
) -> (ZkCertificate, Duration) {
    let airs = build_airs(clauses, input_id_start);
    let traces = build_traces(trace, id_end, true);
    let pvs = build_pvs(id_start, id_end, true);

    let instances: Vec<StarkInstance<'_, ZkConfig, LrupProofAir>> = airs
        .iter()
        .zip(traces.iter())
        .zip(pvs.iter())
        .map(|((air, trace), pv)| StarkInstance {
            air,
            trace,
            public_values: pv.clone(),
        })
        .collect();

    let commit_config = make_zk_commit_config();
    let config = make_zk_config();

    let prover_data = ProverData::from_instances(&commit_config, &instances);

    let lookup_counts: Vec<usize> = prover_data.common.lookups.iter().map(|l| l.len()).collect();
    print_trace_dims(&airs, &traces, &lookup_counts);

    let t0 = Instant::now();
    let batch_proof = prove_batch(&config, &instances, &prover_data);
    let prove = t0.elapsed();

    (ZkCertificate { batch_proof, id_end }, prove)
}

/// Run the verifier: check the certificate against the CNF formula. The
/// verifier input must carry the certificate's `id_end` claim (the CNF file
/// cannot supply it — see `parse_dimacs`).
///
/// Rebuilds the AIRs from the clause list and the common data (transparent
/// preprocessed commitment, lookup layout) from scratch, so nothing
/// prover-supplied is trusted beyond the certificate itself.
pub fn verify(input: &VerifierInput, cert: &Certificate) -> Result<Duration, ProveVerifyError> {
    assert_eq!(
        input.id_end, cert.id_end,
        "verifier input was parsed with a different id_end than the certificate claims"
    );
    let input_id_start = input.id_start as usize - input.clauses.len();
    verify_parts(input.clauses.clone(), input_id_start, cert)
}

/// ZK variant of [`verify`].
pub fn verify_zk(
    input: &VerifierInput,
    cert: &ZkCertificate,
) -> Result<Duration, ZkProveVerifyError> {
    assert_eq!(
        input.id_end, cert.id_end,
        "verifier input was parsed with a different id_end than the certificate claims"
    );
    let input_id_start = input.id_start as usize - input.clauses.len();
    verify_parts_zk(input.clauses.clone(), input_id_start, cert)
}

/// Core verifier over raw parts.
///
/// `id_start` (the first derived id) is never taken from the caller or the
/// certificate: the verifier computes it from the public clause list, so a
/// prover cannot shadow input clause ids by choosing where derived ids begin
/// (see tests/audit_forgery.rs).
pub fn verify_parts(
    clauses: Vec<Vec<i32>>,
    input_id_start: usize,
    cert: &Certificate,
) -> Result<Duration, ProveVerifyError> {
    verify_shard_parts(clauses, input_id_start, cert, true)
}

/// [`verify_parts`] with an explicit `is_final`: `false` accepts a
/// refutation-prefix certificate from [`prove_shard_parts`]. `is_final` is
/// the verifier's claim, bound as a public value, never read from the
/// certificate.
pub fn verify_shard_parts(
    clauses: Vec<Vec<i32>>,
    input_id_start: usize,
    cert: &Certificate,
    is_final: bool,
) -> Result<Duration, ProveVerifyError> {
    let id_start = (input_id_start + clauses.len()) as u32;

    // The certificate's id_end claim is otherwise existential (any value must
    // still support a valid refutation), but the spec §1 (P1) id bound is not: the
    // id-gap range argument is only wraparound-free below 2^29, and on this path
    // nothing else enforces it (`validate_proof_shape` runs on the prover only).
    assert!(
        (cert.id_end as u64) < MAX_ID,
        "certificate id_end exceeds 2^29 (spec §1, P1)"
    );
    assert!(
        cert.id_end >= id_start,
        "certificate id_end precedes the first derived id"
    );

    let airs = build_airs(clauses, input_id_start);
    let pvs = build_pvs(id_start, cert.id_end, is_final);
    let config = make_config();

    assert_eq!(
        cert.batch_proof.degree_bits.len(),
        airs.len(),
        "certificate instance count mismatch"
    );

    let t0 = Instant::now();
    caps::check_cap_sizes(&cert.batch_proof.commitments, &cert.batch_proof.opening_proof)?;
    let common =
        ProverData::from_airs_and_degrees(&config, &airs, &cert.batch_proof.degree_bits).common;
    verify_batch(&config, &airs, &cert.batch_proof, &pvs, &common)?;
    Ok(t0.elapsed())
}

/// Basically the same as `verify_parts`, but under the ZK config.
pub fn verify_parts_zk(
    clauses: Vec<Vec<i32>>,
    input_id_start: usize,
    cert: &ZkCertificate,
) -> Result<Duration, ZkProveVerifyError> {
    let id_start = (input_id_start + clauses.len()) as u32;

    assert!(
        (cert.id_end as u64) < MAX_ID,
        "certificate id_end exceeds 2^29 (spec §1, P1)"
    );
    assert!(
        cert.id_end >= id_start,
        "certificate id_end precedes the first derived id"
    );

    let airs = build_airs(clauses, input_id_start);
    let pvs = build_pvs(id_start, cert.id_end, true);
    let config = make_zk_commit_config();

    assert_eq!(
        cert.batch_proof.degree_bits.len(),
        airs.len(),
        "certificate instance count mismatch"
    );

    let t0 = Instant::now();
    caps::check_cap_sizes(&cert.batch_proof.commitments, &cert.batch_proof.opening_proof.1)?;
    let common =
        ProverData::from_airs_and_degrees(&config, &airs, &cert.batch_proof.degree_bits).common;
    verify_batch(&config, &airs, &cert.batch_proof, &pvs, &common)?;
    Ok(t0.elapsed())
}

#[cfg(test)]
mod tests {
    use super::*;
    use lrup_core::parse_lrup;

    const TINY: &str = "\
p cnf 4 8
1 1 2 -3 0
2 -1 -2 3 0
3 2 3 -4 0
4 -2 -3 4 0
5 -1 -3 -4 0
6 1 3 4 0
7 -1 2 4 0
8 1 -2 -4 0
9 1 2 0 1 6 3 0
10 1 3 0 9 8 6 0
11 1 0 10 9 4 8 0
12 2 0 11 7 5 3 0
13 0 11 12 2 4 5 0
";

    /// The planner's widths come from the AIRs and the packed lookup layout;
    /// pin them to the spec-v4.1 accounting (base-field columns at the
    /// degree-3 extension) so a layout change is noticed and the per-cell
    /// constants get recalibrated.
    #[test]
    fn cost_model_widths_match_spec() {
        let w = cost_model().widths;
        assert_eq!(
            (w.input, w.derived, w.hint, w.conflict, w.range),
            (11, 16, 23, 20, 8)
        );
    }

    /// The CLI path: prove from the LRUP file, verify from the DIMACS formula
    /// plus the serialized certificate only.
    #[test]
    fn test_tiny_split_prove_verify() {
        let proof = parse_lrup(TINY);
        let (cert, _stats) = prove(&proof);

        let cert = Certificate::from_bytes(&cert.to_bytes()).expect("round-trip failed");

        const TINY_CNF: &str = "\
p cnf 4 8
1 2 -3 0
-1 -2 3 0
2 3 -4 0
-2 -3 4 0
-1 -3 -4 0
1 3 4 0
-1 2 4 0
1 -2 -4 0
";
        let input = lrup_core::parse_dimacs(TINY_CNF, cert.id_end);
        verify(&input, &cert).expect("verify failed");
    }

    /// Same split path under the ZK config: hiding commitments round-trip
    /// through the serialized certificate and verify from the CNF alone.
    #[test]
    fn test_tiny_split_prove_verify_zk() {
        let proof = parse_lrup(TINY);
        let (cert, _stats) = prove_zk(&proof);

        let cert = ZkCertificate::from_bytes(&cert.to_bytes()).expect("round-trip failed");

        const TINY_CNF: &str = "\
p cnf 4 8
1 2 -3 0
-1 -2 3 0
2 3 -4 0
-2 -3 4 0
-1 -3 -4 0
1 3 4 0
-1 2 4 0
1 -2 -4 0
";
        let input = lrup_core::parse_dimacs(TINY_CNF, cert.id_end);
        verify_zk(&input, &cert).expect("zk verify failed");
    }

    /// A shape-only refutation: one input clause and the terminal ⊥ with
    /// `hints` hints. `validate_proof_shape` never reads what a hint cites.
    fn terminal_with_hints(hints: usize) -> Proof {
        Proof {
            header: lrup_core::ProofHeader { num_vars: 1, num_input_clauses: 1 },
            inputs: vec![lrup_core::InputClause { id: 1, lits: vec![1] }],
            lrup_lines: vec![lrup_core::LRUPLine { id: 2, clause_lits: vec![], hints: vec![1; hints] }],
        }
    }

    /// Spec §0.5: up to 2^RANGE_BITS unit hints (plus the conflict) per
    /// derived clause pass the shape check.
    #[test]
    fn chain_at_the_range_bound_is_a_shape() {
        validate_proof_shape(&terminal_with_hints(lrup_trace::MAX_UNITS_PER_LINE + 1));
    }

    /// One unit hint more is rejected before trace generation, with the
    /// chain-length message rather than an index panic in the generator.
    #[test]
    #[should_panic(expected = "derived line 2 has 1048577 unit hints, but the range table")]
    fn chain_over_the_range_bound_is_rejected() {
        assert_eq!(RANGE_BITS, 20, "update the expected message with RANGE_BITS");
        validate_proof_shape(&terminal_with_hints(lrup_trace::MAX_UNITS_PER_LINE + 2));
    }
}
