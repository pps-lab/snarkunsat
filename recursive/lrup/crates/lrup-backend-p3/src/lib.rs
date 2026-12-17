mod air;
pub mod binding_tree;
mod caps;
mod config;
mod error;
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
    pub(crate) const fn shard_count_override() -> Option<usize> {
        None
    }
    pub(crate) fn edit_private_skeleton<F>(_: &mut p3_matrix::dense::RowMajorMatrix<F>) {}
}

use std::fmt::Debug;
use std::time::{Duration, Instant};

use p3_air::BaseAir;
use p3_batch_stark::{
    BatchProof, CommonData, ProverData, StarkGenericConfig, StarkInstance, prove_batch,
    verify_batch,
};
use p3_commit::UnivariateStarkPcs;
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::validate_degree_bits;
use serde::{Deserialize, Serialize};

use lrup_air::conflict::ConflictAir;
use lrup_air::derived::DerivedAir;
use lrup_air::hint::HintAir;
use lrup_air::input::InputAir;
use lrup_air::range::{RANGE_BITS, RangeAir};
use lrup_core::{Proof, VerifierInput};
use lrup_shard::{CostModel, TableWidths};
use lrup_trace::{Trace, check_chain_lengths, generate};

use zk_config::{ZK_MIN_HEIGHT, ZkConfig, make_zk_commit_config, make_zk_config};

pub use air::{LrupProofAir, PaddedInputAir};
pub use lrup_air::input_private::{PrivateInputAir, PrivateInputError};
pub use config::{
    CAP_ROOTS, Cap, Challenge, DIGEST_ELEMS, Digest, MyCompress, MyConfig, MyHash, Perm, Val,
    make_config, poseidon_perm,
};
pub use error::{CertificateError, VerifyError};
pub use sharded::{
    Padding, ShardCertificate, ShardCommitment, ShardLayout, ShardSpec, ShardVerification,
    ShardedCertificate, ShardedProveError, ShardedProver, ShardedSetup, ShardedVerification,
    commit_shard, commit_shards, commit_specs, finish_commit, formula_commitment, prove_shard, prove_sharded, prove_sharded_capped, prove_sharded_layout,
    prove_sharded_parts, shard_specs, verify_sharded, verify_sharded_parts,
};
// Private-formula mode (`sharded/private.rs`).
pub use sharded::{
    PrivateShardedProver, commit_shard_private, commit_shards_private, finish_commit_private,
    private_formula_commitment, private_shard_airs, private_shard_pvs, private_statement_airs,
    prove_shard_private, prove_sharded_layout_private, verify_sharded_private,
    verify_sharded_private_committed,
};

type F = Val;

pub type ProveVerifyError = VerifyError<config::PcsError>;
pub type ZkProveVerifyError = VerifyError<zk_config::ZkPcsError>;

/// The portable STARK certificate: everything the verifier needs beyond the
/// CNF formula itself. `id_end` is the prover's claim about the final derived
/// id; the verifier binds it into the public values, so a lie here just makes
/// the batch proof fail to verify.
///
/// Generic over the STARK config so the ZK and non-ZK modes share one type.
///
/// Wire format: plain bincode 1 (fixed-width integers, little endian) of
/// this struct, with no magic or version tag, for both `Certificate` and
/// `ZkCertificate`. Nothing in the bytes identifies the encoding (the
/// `BatchProof` layout and the degree-3 challenge field), so a certificate
/// in any other encoding fails closed, with a generic decode or
/// verification error rather than a version message. Sharded certificates
/// do carry a magic ([`ShardedCertificate::MAGIC`]).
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

    /// Decode a certificate. Every byte must belong to it: trailing bytes
    /// are an error.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, bincode::Error> {
        decode_exact(bytes)
    }
}

/// Decode with exactly the encoding `bincode::serialize` writes (fixed-width
/// integers, little endian, no size limit), but reject trailing bytes, which
/// bincode 1's top-level `deserialize` silently ignores.
pub(crate) fn decode_exact<T: serde::de::DeserializeOwned>(
    bytes: &[u8],
) -> Result<T, bincode::Error> {
    use bincode::Options;
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_little_endian()
        .with_no_limit()
        .reject_trailing_bytes()
        .deserialize(bytes)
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
    build_airs_min(clauses, input_id_start, 1)
}

/// [`build_airs`] with T_input's skeleton padded to at least `min_height`.
fn build_airs_min(
    clauses: Vec<Vec<i32>>,
    input_id_start: usize,
    min_height: usize,
) -> Vec<LrupProofAir> {
    let input = InputAir {
        id_start: input_id_start,
        clauses,
    };
    vec![
        LrupProofAir::Input(PaddedInputAir::with_min_height(input, min_height)),
        LrupProofAir::Derived(DerivedAir),
        LrupProofAir::Hint(HintAir),
        LrupProofAir::Conflict(ConflictAir),
        LrupProofAir::Range(RangeAir),
    ]
}

/// Padded heights of the witness tables (T_range is always 2^RANGE_BITS). T_input's
/// must equal its AIR's preprocessed height ([`PaddedInputAir`]); it is
/// ignored for a shard without T_input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct TableHeights {
    pub input: usize,
    pub derived: usize,
    pub hint: usize,
    pub conflict: usize,
}

impl TableHeights {
    /// The minimum: each table to the next power of two of its rows.
    pub(crate) fn pow2(trace: &Trace) -> Self {
        Self {
            input: trace.input_rows.len().next_power_of_two(),
            derived: trace.derived_rows.len().next_power_of_two(),
            hint: trace.hint_rows.len().next_power_of_two(),
            conflict: trace.conflict_rows.len().next_power_of_two(),
        }
    }

    /// Every table raised to at least `min` rows (a power of two).
    pub(crate) fn at_least(self, min: usize) -> Self {
        Self {
            input: self.input.max(min),
            derived: self.derived.max(min),
            hint: self.hint.max(min),
            conflict: self.conflict.max(min),
        }
    }
}

/// The five main traces, in batch order matching `build_airs`.
fn build_traces(
    trace: &Trace,
    id_end: u32,
    is_final: bool,
    heights: TableHeights,
) -> [RowMajorMatrix<Val>; 5] {
    [
        matrix::input_main_trace(trace, heights.input),
        matrix::derived_main_trace(trace, id_end, is_final, heights.derived),
        matrix::hint_main_trace(trace, id_end, heights.hint),
        matrix::conflict_main_trace(trace, id_end, heights.conflict),
        matrix::range_main_trace(trace),
    ]
}

/// Prover peak bytes per committed cell under `MyConfig` (non-ZK,
/// log_blowup 1, degree-3 extension, Poseidon2 width 12). Cells count LogUp
/// aux columns at their base-field width (`cost_model`), so the extension
/// degree enters mostly through the widths, not here. Calibrated
/// on p3 0.9.0-rc.2, 32 threads, glibc malloc, as measured VmHWM minus
/// post-parse RSS over committed cells of the largest shard: hole7
/// monolithic (14.9M cells) 62.3, hole7 2-shard (8.3M) 62.8, hole6
/// monolithic (2.3M) 64.6. Small shards in a many-shard run measure more
/// (hole7 at 4.4M cells x 3 shards: 75; 3.8M x 6: 78), from malloc arenas
/// retaining earlier shards' memory, so budgets of a few hundred MiB can be
/// overshot by ~30-50 MiB. Rechecked at 285 FRI queries
/// (five runs each, `/usr/bin/time` max RSS): hole7
/// monolithic 62.9 (62.8-63.1), hole7 2-shard 62.7 (62.1-63.7), within 1%
/// of the calibration. Recalibrate whenever
/// the FRI parameters, extension degree, hash, allocator, or ZK mode change.
///
/// With T_range at 2^20 rows (`RANGE_BITS`) this constant
/// covers the line-indexed tables and T_input only; T_range has its own rate,
/// [`RANGE_BYTES_PER_CELL`]. The 64 is kept from the calibration above, which
/// measured shards whose tallest table was T_hint, the regime of large shards.
/// With the 2^20 T_range setting every Merkle tree's height, small and
/// mid-sized shards measure less per line-table cell (hole7 monolithic, five
/// runs: VmHWM 1.80-1.82 GiB, 40 B per line-table cell after the T_range
/// floor; hole7 2-shard at `--mem-budget 1200M`: 1.57-1.58 GiB, 42 B), so the
/// planner over-predicts them (2.35 and 1.91 GiB predicted with headroom).
/// Many-shard runs still measure at or just above the prediction from
/// retained arenas: K = 5 at `--shard-caps 14,17,13` peaks at 1.63-1.67 GiB
/// against 1.64 GiB predicted.
const BYTES_PER_CELL: f64 = 64.0;

/// Prover bytes per T_range cell (`RANGE_ROWS` rows x its committed width),
/// a fixed floor of every shard: the table is one column wide but, at
/// 2^RANGE_BITS rows, it is the tallest table of most shards and so sets the
/// height of the main, preprocessed, permutation and quotient Merkle trees
/// and of FRI. Calibrated at RANGE_BITS = 20 (same setup and
/// config as [`BYTES_PER_CELL`]) on TINY (13 lines; everything but T_range is
/// negligible): VmHWM 1.27 GiB minus 3 MiB resident over 8.39M T_range cells,
/// three runs at 162.5-162.6. Recalibrate whenever `RANGE_BITS` changes.
const RANGE_BYTES_PER_CELL: f64 = 163.0;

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
    let common = ProverData::from_airs_and_degrees(&config, &airs, &degree_bits)
        .expect("cost-model prover data")
        .common;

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

/// [`cost_model`] for a private-formula proof: T_input's width is the
/// private table's (7 skeleton + 1 main + its COPY LogUp columns),
/// everything else unchanged. Its height is not the public one: pass
/// `lrup_shard::private_input_height(rows, cap)` (a power of two, so the
/// model's padding keeps it) wherever the model takes T_input's rows.
pub fn private_cost_model() -> CostModel {
    let air = LrupProofAir::PrivateInput(
        PrivateInputAir::new(vec![vec![1, 2]; 3], None).expect("a valid formula"),
    );
    let config = make_config();
    let common = ProverData::from_airs_and_degrees(&config, std::slice::from_ref(&air), &[3])
        .expect("cost-model prover data")
        .common;
    let ext = <config::Challenge as BasedVectorSpace<Val>>::DIMENSION;
    let prep = <LrupProofAir as BaseAir<F>>::preprocessed_width(&air);
    let main = <LrupProofAir as BaseAir<F>>::width(&air);
    let n_lookups = common.lookups[0].len();
    let perm = if n_lookups > 0 { (n_lookups + 1) * ext } else { 0 };
    let mut model = cost_model();
    model.widths.input = (prep + main + perm) as u64;
    model
}

fn print_trace_dims(airs: &[LrupProofAir], traces: &[RowMajorMatrix<Val>], lookup_counts: &[usize]) {
    let names = ["input", "derived", "hint", "conflict", "range"];
    let names = &names[names.len() - airs.len()..];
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

/// `log2` of the fixed height of an AIR's preprocessed table, if it has one.
fn preprocessed_log_height(air: &LrupProofAir) -> Option<usize> {
    match air {
        LrupProofAir::Input(a) => Some(a.height().trailing_zeros() as usize),
        LrupProofAir::PrivateInput(a) => Some(a.height().trailing_zeros() as usize),
        LrupProofAir::Range(_) | LrupProofAir::PrivateRange(_) => Some(RANGE_BITS),
        _ => None,
    }
}

/// Validate a proof's per-instance degree bits against the statement before
/// any of them is used: the instance count, the PCS's height bounds (as
/// `verify_batch` checks them, but before `from_airs_and_degrees`, which
/// shifts and asserts on them), and the fixed heights of the preprocessed
/// tables (which `from_airs_and_degrees` asserts).
pub(crate) fn check_degree_bits<SC: StarkGenericConfig, E: Debug>(
    config: &SC,
    airs: &[LrupProofAir],
    degree_bits: &[usize],
    shard: Option<usize>,
) -> Result<(), VerifyError<E>> {
    if degree_bits.len() != airs.len() {
        return Err(CertificateError::InstanceCount {
            shard,
            expected: airs.len(),
            got: degree_bits.len(),
        }
        .into());
    }
    let pcs = config.pcs();
    for (i, (air, &db)) in airs.iter().zip(degree_bits).enumerate() {
        validate_degree_bits(
            Some(i),
            db,
            config.is_zk(),
            pcs.log_min_trace_height(),
            pcs.log_max_trace_height(),
        )?;
        if let Some(log_h) = preprocessed_log_height(air) {
            let expected = log_h + config.is_zk();
            if db != expected {
                return Err(CertificateError::PreprocessedHeight {
                    shard,
                    air: i,
                    expected_degree_bits: expected,
                    got: db,
                }
                .into());
            }
        }
    }
    Ok(())
}

/// The verifier's common data (transparent preprocessed commitment, lookup
/// layout), rebuilt from the AIRs and degree bits already validated by
/// [`check_degree_bits`].
pub(crate) fn verifier_common<SC, E: Debug>(
    config: &SC,
    airs: &[LrupProofAir],
    degree_bits: &[usize],
) -> Result<CommonData<SC>, VerifyError<E>>
where
    SC: StarkGenericConfig,
    p3_air::symbolic::SymbolicExpressionExt<p3_uni_stark::Val<SC>, SC::Challenge>:
        p3_field::Algebra<SC::Challenge>,
    SC::Challenge: BasedVectorSpace<p3_uni_stark::Val<SC>>,
    LrupProofAir:
        p3_air::Air<p3_lookup::InteractionSymbolicBuilder<p3_uni_stark::Val<SC>, SC::Challenge>>,
    p3_uni_stark::PcsProverError<SC>: Debug,
{
    ProverData::from_airs_and_degrees(config, airs, degree_bits)
        .map(|d| d.common)
        .map_err(|e| CertificateError::Preprocessing(format!("{e:?}")).into())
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
    let traces = build_traces(trace, id_end, is_final, TableHeights::pow2(trace));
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

    let prover_data =
        ProverData::from_instances(&config, &instances).expect("preprocessed commitment failed");

    let lookup_counts: Vec<usize> = prover_data.common.lookups.iter().map(|l| l.len()).collect();
    print_trace_dims(&airs, &traces, &lookup_counts);

    let t0 = Instant::now();
    let batch_proof = prove_batch(&config, &instances, &prover_data).expect("proving failed");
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
    // Every table at least ZK_MIN_HEIGHT rows: p3 0.9's HidingFriPcs refuses
    // to commit a matrix below its hiding budget.
    let airs = build_airs_min(clauses, input_id_start, ZK_MIN_HEIGHT);
    let heights = TableHeights::pow2(trace).at_least(ZK_MIN_HEIGHT);
    let traces = build_traces(trace, id_end, true, heights);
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

    let prover_data = ProverData::from_instances(&commit_config, &instances)
        .expect("preprocessed commitment failed");

    let lookup_counts: Vec<usize> = prover_data.common.lookups.iter().map(|l| l.len()).collect();
    print_trace_dims(&airs, &traces, &lookup_counts);

    let t0 = Instant::now();
    let batch_proof = prove_batch(&config, &instances, &prover_data).expect("proving failed");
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
    check_input_id_end(input, cert.id_end)?;
    let input_id_start = input.id_start as usize - input.clauses.len();
    verify_parts(input.clauses.clone(), input_id_start, cert)
}

/// ZK variant of [`verify`].
pub fn verify_zk(
    input: &VerifierInput,
    cert: &ZkCertificate,
) -> Result<Duration, ZkProveVerifyError> {
    check_input_id_end(input, cert.id_end)?;
    let input_id_start = input.id_start as usize - input.clauses.len();
    verify_parts_zk(input.clauses.clone(), input_id_start, cert)
}

fn check_input_id_end(input: &VerifierInput, id_end: u32) -> Result<(), CertificateError> {
    if input.id_end != id_end {
        return Err(CertificateError::IdEndMismatch {
            input: input.id_end,
            certificate: id_end,
        });
    }
    Ok(())
}

/// The spec §1 (P1) id bound on a certificate's `id_end` claim, and that it covers
/// at least its first id. The claim is otherwise existential (any value must
/// still support a valid refutation), but the bound is not: the id-gap range
/// argument is only wraparound-free below 2^29, and on the verify path
/// nothing else enforces it (`validate_proof_shape` runs on the prover only).
fn check_id_end(
    id_start: u32,
    id_end: u32,
    shard: Option<usize>,
) -> Result<(), CertificateError> {
    if id_end as u64 >= MAX_ID {
        return Err(CertificateError::IdEndOutOfRange { shard, id_end });
    }
    if id_end < id_start {
        return Err(CertificateError::IdEndBeforeStart { shard, id_start, id_end });
    }
    Ok(())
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
    check_id_end(id_start, cert.id_end, None)?;

    let airs = build_airs(clauses, input_id_start);
    let pvs = build_pvs(id_start, cert.id_end, is_final);
    let config = make_config();

    let t0 = Instant::now();
    let bp = &cert.batch_proof;
    caps::check_cap_sizes(&bp.commitments, &bp.opening_proof)?;
    check_degree_bits(&config, &airs, &bp.degree_bits, None)?;
    let common = verifier_common(&config, &airs, &bp.degree_bits)?;
    verify_batch(&config, &airs, bp, &pvs, &common)?;
    Ok(t0.elapsed())
}

/// Basically the same as `verify_parts`, but under the ZK config.
pub fn verify_parts_zk(
    clauses: Vec<Vec<i32>>,
    input_id_start: usize,
    cert: &ZkCertificate,
) -> Result<Duration, ZkProveVerifyError> {
    let id_start = (input_id_start + clauses.len()) as u32;
    check_id_end(id_start, cert.id_end, None)?;

    let airs = build_airs_min(clauses, input_id_start, ZK_MIN_HEIGHT);
    let pvs = build_pvs(id_start, cert.id_end, true);
    let config = make_zk_commit_config();

    let t0 = Instant::now();
    let bp = &cert.batch_proof;
    caps::check_cap_sizes(&bp.commitments, &bp.opening_proof.1)?;
    check_degree_bits(&config, &airs, &bp.degree_bits, None)?;
    let common = verifier_common(&config, &airs, &bp.degree_bits)?;
    verify_batch(&config, &airs, bp, &pvs, &common)?;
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
    /// pin them to the spec-v4 accounting (base-field columns at the
    /// degree-3 extension) so a layout change is noticed and the per-cell
    /// constant gets recalibrated.
    /// The private T_input: 7 skeleton + 1 main + (COPY, acc) x 3.
    #[test]
    fn private_cost_model_input_width() {
        let (public, private) = (cost_model().widths, private_cost_model().widths);
        assert_eq!(private.input, 14);
        assert_eq!(
            (private.derived, private.hint, private.conflict, private.range),
            (public.derived, public.hint, public.conflict, public.range)
        );
        // Shard 0's PrivateRangeAir commits exactly RangeAir's columns, so the
        // model's T_range width holds for it too.
        let shape = |air: &LrupProofAir| {
            let lookups = p3_lookup::Lookups::<Val>::from_air::<config::Challenge, _>(air);
            (
                <LrupProofAir as BaseAir<F>>::preprocessed_width(air),
                <LrupProofAir as BaseAir<F>>::width(air),
                lookups.len(),
            )
        };
        assert_eq!(
            shape(&LrupProofAir::PrivateRange(lrup_air::range::PrivateRangeAir)),
            shape(&LrupProofAir::Range(RangeAir))
        );
    }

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

    /// Plonky3 #2590 (fixed in the vendored p3-batch-stark, ZK only): a ZK certificate's LogUp
    /// terminals are masked, so they are re-randomized on every proof of the same refutation
    /// and still sum to zero. Non-ZK terminals stay deterministic (rc.2 byte-identical).
    #[test]
    fn zk_lookup_terminals_are_fresh_and_balanced() {
        fn terminals<SC: StarkGenericConfig>(proof: &BatchProof<SC>) -> Vec<SC::Challenge> {
            proof.lookup_terminals.iter().flatten().map(|t| t.0).collect()
        }
        let proof = parse_lrup(TINY);

        let (a, _) = prove_zk(&proof);
        let (b, _) = prove_zk(&proof);
        let (ta, tb) = (terminals(&a.batch_proof), terminals(&b.batch_proof));
        assert!(ta.len() >= 2, "the ZK batch has lookup AIRs");
        for t in [&ta, &tb] {
            assert_eq!(t.iter().copied().sum::<Challenge>(), Challenge::ZERO);
        }
        assert_ne!(ta, tb, "ZK terminals must be re-randomized per proof");

        let (c, _) = prove(&proof);
        let (d, _) = prove(&proof);
        assert_eq!(terminals(&c.batch_proof), terminals(&d.batch_proof));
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
