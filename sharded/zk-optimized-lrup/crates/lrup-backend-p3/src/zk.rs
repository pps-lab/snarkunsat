//! Monolithic zero-knowledge proving with a **private formula**
//!.
//!
//! **Statement.** `com_F`, a hiding, binding commitment to T_input's
//! skeleton ([`FormulaCommitment`]: one Merkle root and T_input's log
//! height), and the claim `id_end`. The verifier never sees the CNF: it is
//! given `com_F` (the `.fcom` file) and checks that the formula committed in
//! it is UNSAT.
//!
//! **`com_F`.** In ZK mode T_input's skeleton is the batch's only
//! preprocessed matrix (T_range's value column lives in the main trace,
//! `ZkRangeAir`). The prover commits it with the hiding PCS exactly as a
//! main trace — interleaved random rows, `NUM_RANDOM_CODEWORDS` random
//! codeword columns, salted leaves — under
//! [`crate::zk_config::formula_commit_config`], whose streams are keyed by a
//! secret 32-byte **formula seed** ([`FormulaOpening`], the `.fopen` file).
//! The root is `com_F`. The fork's prover-committed preprocessed round
//! (`GlobalPreprocessed::hiding`) opens it like a main trace; the verifier
//! takes the root from the statement and never recomputes it.
//!
//! **Opening.** Whoever holds the CNF and the formula seed recomputes
//! `com_F` ([`formula_commitment`], [`check_formula`]): that is how a
//! designated verifier learns which formula was proved. The seed keys only
//! the commitment's randomness, so revealing it reveals nothing else of the
//! proof.

use std::time::{Duration, Instant};

use p3_batch_stark::{
    BatchProof, CommonData, ProverData, StarkGenericConfig, StarkInstance, prove_batch,
    verify_batch,
};
use p3_commit::Pcs;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::{InvalidProofShapeError, VerificationError, validate_degree_bits};
use serde::{Deserialize, Serialize};

use lrup_air::anchor::Anchor;
use lrup_air::conflict::{AnchoredConflictAir, PrivConflictAir};
use lrup_air::derived::{AnchoredDerivedAir, PrivDerivedAir};
use lrup_air::hint::{AnchoredHintAir, PrivHintAir};
use lrup_air::input_zk::ZkInputAir;
use lrup_air::range::{RANGE_ROWS, ZkRangeAir};
use lrup_air::{conflict::ConflictAir, derived::DerivedAir, hint::HintAir};
use lrup_core::Proof;
use lrup_trace::{Trace, generate};

use crate::air::{LrupProofAir, ZkProofAir, masked};
use crate::config::{Cap, Challenge, Challenger, DIGEST_ELEMS, Val};
use crate::zk_ids::{IdMap, ZkShardSpec};
use crate::zk_config::{
    FormulaSeed, ZK_MIN_HEIGHT, ZkConfig, formula_commit_config, fresh_run_seed, make_zk_config,
    make_zk_verifier_config, terminal_offsets,
};
use crate::{MAX_ID, ProveStats, ZkProveVerifyError, build_pvs, matrix, validate_proof_shape};

/// The statement of a ZK certificate: `com_F` (the root of T_input's
/// hidden skeleton commitment) and T_input's committed log height.
///
/// File format (`.fcom`, 60 bytes): the magic `LRUPFCM2`, `log_height` as a
/// little-endian `u32` (log2 of T_input's committed row count, *not* the
/// extended degree), then the root's 6 Goldilocks elements, each a canonical
/// (`< p`) little-endian `u64`. `LRUPFCM1`, an earlier format, committed
/// the 8-column skeleton with the literal range check (`sgn, lit_mag`); its
/// roots mean nothing to this verifier, so it is refused by name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FormulaCommitment {
    /// log2 of T_input's committed height (its padded size bucket).
    pub log_height: u32,
    /// The Merkle root, canonical Goldilocks elements.
    pub root: [u64; DIGEST_ELEMS],
}

/// Largest `log_height` a [`FormulaCommitment`] may declare: T_input is one
/// table of a batch whose LDE must fit the two-adic subgroup.
const MAX_INPUT_LOG_HEIGHT: u32 = 30;

impl FormulaCommitment {
    pub const MAGIC: &[u8; 8] = b"LRUPFCM2";
    /// Earlier formats, refused with a "prove again" message.
    pub const OLD_MAGICS: [&[u8; 8]; 1] = [b"LRUPFCM1"];
    /// Serialized length.
    pub const LEN: usize = 8 + 4 + 8 * DIGEST_ELEMS;

    fn from_cap(cap: &Cap, log_height: u32) -> Self {
        let roots: &[[Val; DIGEST_ELEMS]] = cap.as_ref();
        assert_eq!(roots.len(), 1, "a formula commitment is a single root");
        Self {
            log_height,
            root: roots[0].map(|v| v.as_canonical_u64()),
        }
    }

    /// The root as the PCS's commitment type.
    pub fn cap(&self) -> Cap {
        Cap::new(vec![self.root.map(Val::from_u64)])
    }

    /// T_input's committed height.
    pub fn height(&self) -> usize {
        1usize << self.log_height
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(Self::LEN);
        b.extend_from_slice(Self::MAGIC);
        b.extend_from_slice(&self.log_height.to_le_bytes());
        for v in self.root {
            b.extend_from_slice(&v.to_le_bytes());
        }
        b
    }

    /// Decode, rejecting another magic or length, a non-canonical element, or
    /// a log height above the batch's limit.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if let Some(old) = Self::OLD_MAGICS.iter().find(|m| bytes.starts_with(&m[..])) {
            return Err(format!(
                "an old-format formula commitment ({}: 8-column T_input skeleton with the \
                 literal range check), not accepted by this verifier ({}); prove again",
                String::from_utf8_lossy(&old[..]),
                String::from_utf8_lossy(Self::MAGIC)
            ));
        }
        if bytes.len() != Self::LEN || !bytes.starts_with(Self::MAGIC) {
            return Err(format!(
                "not a formula commitment ({} bytes, expected {} starting with LRUPFCM2)",
                bytes.len(),
                Self::LEN
            ));
        }
        let log_height = u32::from_le_bytes(bytes[8..12].try_into().unwrap());
        let mut root = [0u64; DIGEST_ELEMS];
        for (i, r) in root.iter_mut().enumerate() {
            let at = 12 + 8 * i;
            *r = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
            if *r >= Val::ORDER_U64 {
                return Err("formula commitment root element is not canonical".into());
            }
        }
        let fcom = Self { log_height, root };
        fcom.check_bounds()?;
        Ok(fcom)
    }

    fn check_bounds(&self) -> Result<(), String> {
        if self.log_height > MAX_INPUT_LOG_HEIGHT
            || self.height() < ZK_MIN_HEIGHT
            || self.root.iter().any(|&r| r >= Val::ORDER_U64)
        {
            return Err(format!(
                "formula commitment out of range (log height {}, root canonical: {})",
                self.log_height,
                self.root.iter().all(|&r| r < Val::ORDER_U64)
            ));
        }
        Ok(())
    }
}

/// The opening of a [`FormulaCommitment`]: the secret formula seed.
/// **Secret**: with the CNF it identifies the proved formula; keep it from
/// anyone who must not learn which formula was proved.
///
/// File format (`.fopen`, 40 bytes): the magic `LRUPFOP1`, then the 32-byte
/// seed.
#[derive(Clone, PartialEq, Eq)]
pub struct FormulaOpening {
    pub seed: FormulaSeed,
}

impl std::fmt::Debug for FormulaOpening {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("FormulaOpening(<secret>)")
    }
}

impl FormulaOpening {
    pub const MAGIC: &[u8; 8] = b"LRUPFOP1";
    pub const LEN: usize = 8 + 32;

    /// A fresh opening from OS entropy.
    pub fn fresh() -> Self {
        Self { seed: fresh_run_seed() }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = Self::MAGIC.to_vec();
        b.extend_from_slice(&self.seed);
        b
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() != Self::LEN || !bytes.starts_with(Self::MAGIC) {
            return Err(format!(
                "not a formula opening ({} bytes, expected {} starting with LRUPFOP1)",
                bytes.len(),
                Self::LEN
            ));
        }
        Ok(Self { seed: bytes[8..].try_into().unwrap() })
    }
}

/// A monolithic ZK certificate: the statement it was proved for (`com_F`,
/// checked against the verifier's own), the batch proof, and `id_end`.
#[derive(Serialize, Deserialize)]
pub struct ZkCertificate {
    pub formula: FormulaCommitment,
    pub batch_proof: BatchProof<ZkConfig>,
    pub id_end: u32,
}

impl ZkCertificate {
    pub fn to_bytes(&self) -> Vec<u8> {
        bincode::serialize(self).expect("certificate serialization failed")
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, bincode::Error> {
        bincode::deserialize(bytes)
    }
}

/// T_input's committed height for `clauses`:
/// `max(ZK_MIN_HEIGHT, (rows + 1).next_power_of_two(), input_cap)`.
pub fn zk_input_height(clauses: &[Vec<i32>], input_cap: Option<usize>) -> usize {
    let rows: usize = clauses.iter().map(Vec::len).sum();
    lrup_shard::zk_input_height(rows as u64, ZK_MIN_HEIGHT as u64, input_cap.map(|c| c as u64))
        as usize
}

/// The masked AIRs of a ZK batch in batch order. With T_input (`Some`):
/// `ZkInput, AnchoredDerived, AnchoredHint, AnchoredConflict, ZkRange`;
/// without (sharded ZK, shards ≥ 1): `Derived, Hint, Conflict, ZkRange`.
pub(crate) fn zk_airs(input: Option<ZkInputAir>) -> Vec<ZkProofAir> {
    let mut airs = Vec::with_capacity(5);
    match input {
        Some(input) => airs.extend([
            LrupProofAir::ZkInput(input),
            LrupProofAir::AnchoredDerived(AnchoredDerivedAir),
            LrupProofAir::AnchoredHint(AnchoredHintAir),
            LrupProofAir::AnchoredConflict(AnchoredConflictAir),
        ]),
        None => airs.extend([
            LrupProofAir::Derived(DerivedAir),
            LrupProofAir::Hint(HintAir),
            LrupProofAir::Conflict(ConflictAir),
        ]),
    }
    airs.push(LrupProofAir::ZkRange(ZkRangeAir));
    masked(airs)
}

/// The masked AIRs of a sharded-ZK batch with private shard boundaries,
/// in batch order. With T_input (`Some`, shard 0):
/// `ZkInput`, then the line tables anchored by the ANCHOR bus; without
/// (shards ≥ 1): the line tables anchored by their public base. `ZkRange`
/// last in both.
pub(crate) fn zk_priv_airs(input: Option<ZkInputAir>) -> Vec<ZkProofAir> {
    let anchor = if input.is_some() { Anchor::Bus } else { Anchor::Public };
    let mut airs = Vec::with_capacity(5);
    airs.extend(input.map(LrupProofAir::ZkInput));
    airs.extend([
        LrupProofAir::PrivDerived(PrivDerivedAir(anchor)),
        LrupProofAir::PrivHint(PrivHintAir(anchor)),
        LrupProofAir::PrivConflict(PrivConflictAir(anchor)),
        LrupProofAir::ZkRange(ZkRangeAir),
    ]);
    masked(airs)
}

/// Public values of a private-boundary batch in [`zk_priv_airs`] order:
/// T_derived `(id_start, is_final)`, T_hint and T_conflict `(id_start)`;
/// T_input and T_range declare none. `id_start` is the shard's base (0 in
/// shard 0, unread).
pub(crate) fn zk_priv_pvs(spec: &ZkShardSpec) -> Vec<Vec<Val>> {
    let base = Val::from_u64(spec.id_start);
    let mut pvs = Vec::with_capacity(5);
    if spec.with_input {
        pvs.push(vec![]);
    }
    pvs.extend([vec![base, Val::from_bool(spec.is_final)], vec![base], vec![base], vec![]]);
    pvs
}

/// Main traces of a private-boundary batch in [`zk_priv_airs`] order, over
/// the renumbered ids `ids`; otherwise as [`zk_traces`].
pub(crate) fn zk_priv_traces(
    trace: &Trace,
    input: Option<(&[Vec<i32>], usize)>,
    ids: &IdMap,
    line_heights: [usize; 3],
    offsets: &[Challenge],
) -> Vec<RowMajorMatrix<Val>> {
    let n = 4 + usize::from(input.is_some());
    assert_eq!(offsets.len(), n, "one terminal-mask offset per table");
    let at = n - 4;
    let d = |i: usize| Some(offsets[at + i]);
    let [hd, hh, hc] = line_heights;
    let anchored = |m: RowMajorMatrix<Val>, col: usize| {
        if input.is_some() { matrix::with_is_first(m, col) } else { m }
    };
    // T_conflict first: T_derived's first padding row answers its padding.
    let conflict = matrix::priv_conflict_main_trace(trace, ids, hc, d(2));
    let conflict_pad_rows = conflict.height() - trace.conflict_rows.len();
    let derived = matrix::priv_derived_main_trace(trace, ids, conflict_pad_rows, hd, d(0));

    let mut traces = Vec::with_capacity(n);
    if let Some((_, height)) = input {
        traces.push(matrix::zk_input_main_trace(trace, height, Some(offsets[0])));
    }
    traces.push(anchored(derived, 7));
    traces.push(anchored(matrix::priv_hint_main_trace(trace, ids, hh, d(1)), 11));
    traces.push(anchored(conflict, 8));
    traces.push(matrix::zk_range_main_trace_of(&matrix::priv_range_mults(trace, ids), d(3)));
    traces
}

/// Public values of a ZK batch in [`zk_airs`] order. `id_start = None`: the
/// batch holds T_input, its line tables are anchored by the ANCHOR bus, and
/// the `id_start` slot is 0 (unread). T_range declares none.
pub(crate) fn zk_pvs(id_start: Option<u32>, id_end: u32, is_final: bool) -> Vec<Vec<Val>> {
    let mut pvs = build_pvs(id_start.unwrap_or(0), id_end, is_final);
    if id_start.is_some() {
        pvs.remove(0);
    }
    pvs
}

/// Main traces of a ZK batch in [`zk_airs`] order. `input`: the clauses
/// and T_input's height, for the batch holding T_input (its line tables get
/// the `is_first` column).
/// `line_heights`: minimum heights of T_derived, T_hint, T_conflict.
/// `offsets`: one terminal-mask offset per table.
pub(crate) fn zk_traces(
    trace: &Trace,
    input: Option<(&[Vec<i32>], usize)>,
    id_end: u32,
    is_final: bool,
    line_heights: [usize; 3],
    offsets: &[Challenge],
) -> Vec<RowMajorMatrix<Val>> {
    let n = 4 + usize::from(input.is_some());
    assert_eq!(offsets.len(), n, "one terminal-mask offset per table");
    let mut d = offsets.iter().copied().map(Some);
    let mut traces = Vec::with_capacity(n);
    if let Some((_, height)) = input {
        traces.push(matrix::zk_input_main_trace(trace, height, d.next().unwrap()));
    }
    let [hd, hh, hc] = line_heights;
    let anchored = |m: RowMajorMatrix<Val>, at: usize| {
        if input.is_some() { matrix::with_is_first(m, at) } else { m }
    };
    traces.push(anchored(
        matrix::derived_main_trace(trace, id_end, is_final, hd, d.next().unwrap()),
        7,
    ));
    traces.push(anchored(matrix::hint_main_trace(trace, id_end, hh, d.next().unwrap()), 11));
    traces.push(anchored(matrix::conflict_main_trace(trace, id_end, hc, d.next().unwrap()), 8));
    traces.push(matrix::zk_range_main_trace(trace, d.next().unwrap()));
    traces
}

/// Extended degree bits (`log2(height) + 1`) of `traces`.
pub(crate) fn ext_degree_bits(traces: &[RowMajorMatrix<Val>]) -> Vec<usize> {
    traces.iter().map(|t| t.height().trailing_zeros() as usize + 1).collect()
}

/// A ZK batch's prover data: with `seed` (the batch holds T_input), the
/// skeleton is committed as the hiding preprocessed round under
/// [`formula_commit_config`]; without, the batch has no preprocessed matrix.
pub(crate) fn zk_prover_data(
    airs: &[ZkProofAir],
    traces: &[RowMajorMatrix<Val>],
    seed: Option<&FormulaSeed>,
) -> ProverData<ZkConfig> {
    let config = make_zk_verifier_config();
    let degree_bits = ext_degree_bits(traces);
    let data = match seed {
        Some(seed) => ProverData::from_airs_and_degrees_committed(
            &config,
            airs,
            &degree_bits,
            &formula_commit_config(seed),
        ),
        None => ProverData::from_airs_and_degrees(&config, airs, &degree_bits),
    };
    assert!(
        data.common.lookups.iter().all(|l| !l.is_empty()),
        "every table carries a terminal-mask offset, so every table must have lookups"
    );
    assert_eq!(
        data.common.preprocessed.is_some(),
        seed.is_some(),
        "in ZK mode T_input's skeleton is the only preprocessed matrix"
    );
    data
}

/// `com_F` of a batch's prover data.
pub(crate) fn formula_of(data: &ProverData<ZkConfig>, log_height: u32) -> FormulaCommitment {
    let pre = data.common.preprocessed.as_ref().expect("the batch holds T_input");
    assert!(pre.hiding);
    FormulaCommitment::from_cap(&pre.commitment, log_height)
}

/// The verifier's common data for a ZK batch: with `formula`, the
/// prover-committed preprocessed round of T_input with root `com_F`
/// (nothing recomputed); without, no preprocessed round.
pub(crate) fn zk_verifier_common(
    airs: &[ZkProofAir],
    degree_bits: &[usize],
    formula: Option<&FormulaCommitment>,
) -> CommonData<ZkConfig> {
    let config = make_zk_verifier_config();
    match formula {
        Some(f) => CommonData::from_airs_and_degrees_committed(&config, airs, degree_bits, f.cap()),
        None => ProverData::from_airs_and_degrees(&config, airs, degree_bits).common,
    }
}

/// `com_F` of `clauses` under `opening` at T_input height `2^log_height`:
/// the commitment the prover made, recomputed (the same fork constructor,
/// the same seeded config). `None` when the formula does not fit the height
/// or is not a valid ZK formula (empty clause, zero literal).
pub fn formula_commitment(
    clauses: &[Vec<i32>],
    opening: &FormulaOpening,
    log_height: u32,
) -> Option<FormulaCommitment> {
    if log_height > MAX_INPUT_LOG_HEIGHT || clauses.is_empty() {
        return None;
    }
    let height = 1usize << log_height;
    let rows: usize = clauses.iter().map(Vec::len).sum();
    let valid = clauses.iter().flatten().all(|&l| l != 0);
    if rows >= height || !valid || clauses.iter().any(Vec::is_empty) {
        return None;
    }
    let airs = masked(vec![LrupProofAir::ZkInput(ZkInputAir {
        clauses: Some(clauses.to_vec()),
        height,
    })]);
    let data = ProverData::from_airs_and_degrees_committed(
        &make_zk_verifier_config(),
        &airs,
        &[log_height as usize + 1],
        &formula_commit_config(&opening.seed),
    );
    Some(formula_of(&data, log_height))
}

/// Whether `fcom` commits to exactly `clauses` (in order) under `opening`.
pub fn check_formula(
    clauses: &[Vec<i32>],
    opening: &FormulaOpening,
    fcom: &FormulaCommitment,
) -> bool {
    formula_commitment(clauses, opening, fcom.log_height).as_ref() == Some(fcom)
}

/// Prove a parsed refutation in ZK mode with a private formula: the
/// certificate (which carries `com_F`), and the opening of `com_F`.
/// `input_cap`: pad T_input to at least this many rows (a power of two).
pub fn prove_zk(proof: &Proof, input_cap: Option<usize>) -> (ZkCertificate, FormulaOpening, ProveStats) {
    validate_proof_shape(proof);
    validate_zk_inputs(proof);

    let t0 = Instant::now();
    let trace = generate(proof);
    let trace_gen = t0.elapsed();

    let clauses: Vec<Vec<i32>> = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    let id_end = proof.lrup_lines.last().unwrap().id;
    let height = zk_input_height(&clauses, input_cap);
    let opening = FormulaOpening::fresh();
    let offsets = terminal_offsets(5);
    let (cert, prove) = prove_parts_zk_with(&clauses, &trace, id_end, height, &opening, &offsets);
    (cert, opening, ProveStats { trace_gen, prove })
}

/// The ZK preconditions on the input formula beyond `validate_proof_shape`:
/// clause ids from 1 (T_input's row-0 anchor) and no zero literal
/// (T_input's I8' nonzero check). There is no bound on the variable index.
pub fn validate_zk_inputs(proof: &Proof) {
    assert_eq!(
        proof.inputs[0].id, 1,
        "ZK mode needs input clause ids 1..=n (T_input starts at id 1)"
    );
    for c in &proof.inputs {
        assert!(
            !c.lits.contains(&0),
            "input clause {}: literal 0 (a literal must be a nonzero variable index)",
            c.id
        );
    }
}

/// Core ZK prover over raw parts (input clause ids `1..=n`): fresh OS
/// randomness for the formula seed, salts, blinding and terminal-mask
/// offsets; T_input at its default height.
pub fn prove_parts_zk(
    clauses: Vec<Vec<i32>>,
    trace: &Trace,
    id_end: u32,
) -> (ZkCertificate, FormulaOpening, Duration) {
    let height = zk_input_height(&clauses, None);
    let opening = FormulaOpening::fresh();
    let offsets = terminal_offsets(5);
    let (cert, d) = prove_parts_zk_with(&clauses, trace, id_end, height, &opening, &offsets);
    (cert, opening, d)
}

/// [`prove_parts_zk`] with an explicit T_input height, opening and offsets.
pub(crate) fn prove_parts_zk_with(
    clauses: &[Vec<i32>],
    trace: &Trace,
    id_end: u32,
    input_height: usize,
    opening: &FormulaOpening,
    offsets: &[Challenge],
) -> (ZkCertificate, Duration) {
    let (airs, traces, pvs) = zk_batch(clauses, trace, id_end, input_height, offsets);
    prove_zk_batch(&airs, &traces, &pvs, id_end, opening)
}

/// The monolithic ZK batch (AIRs, main traces, public values). Every line
/// table at least `ZK_MIN_HEIGHT` rows (the hiding budget).
pub(crate) fn zk_batch(
    clauses: &[Vec<i32>],
    trace: &Trace,
    id_end: u32,
    input_height: usize,
    offsets: &[Challenge],
) -> (Vec<ZkProofAir>, Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>) {
    let airs = zk_airs(Some(ZkInputAir {
        clauses: Some(clauses.to_vec()),
        height: input_height,
    }));
    let traces = zk_traces(
        trace,
        Some((clauses, input_height)),
        id_end,
        true,
        [ZK_MIN_HEIGHT; 3],
        offsets,
    );
    (airs, traces, zk_pvs(None, id_end, true))
}

/// Prove a ZK batch from [`zk_batch`] (or a test's tampered copy of one).
/// `com_F` is committed under the opening's seed.
pub(crate) fn prove_zk_batch(
    airs: &[ZkProofAir],
    traces: &[RowMajorMatrix<Val>],
    pvs: &[Vec<Val>],
    id_end: u32,
    opening: &FormulaOpening,
) -> (ZkCertificate, Duration) {
    let instances: Vec<StarkInstance<'_, ZkConfig, ZkProofAir>> = airs
        .iter()
        .zip(traces)
        .zip(pvs)
        .map(|((air, trace), pv)| StarkInstance {
            air,
            trace,
            public_values: pv.clone(),
        })
        .collect();

    let prover_data = zk_prover_data(airs, traces, Some(&opening.seed));
    let formula = formula_of(&prover_data, traces[0].height().trailing_zeros());
    let config = make_zk_config();

    let lookup_counts: Vec<usize> = prover_data.common.lookups.iter().map(|l| l.len()).collect();
    crate::print_trace_dims(airs, traces, &lookup_counts);

    let t0 = Instant::now();
    let batch_proof = prove_batch(&config, &instances, &prover_data);
    let prove = t0.elapsed();

    (
        ZkCertificate {
            formula,
            batch_proof,
            id_end,
        },
        prove,
    )
}

/// Reject `degree_bits` the hiding config cannot hold (`0`, or past the
/// PCS's largest LDE) and tables declared at another height than the
/// statement fixes — T_input at `com_F`'s height, T_range at
/// `2^RANGE_BITS` (its ramp pins `0..height`, so the height is the range
/// table: a taller one would weaken every range check) — before any
/// commitment data is built. ZK `degree_bits` are extended degrees,
/// `log2(height) + 1`.
pub(crate) fn check_zk_degree_bits(
    airs: &[ZkProofAir],
    degree_bits: &[usize],
) -> Result<(), ZkProveVerifyError> {
    let shape = |e: InvalidProofShapeError| -> ZkProveVerifyError { e.into() };
    if airs.len() != degree_bits.len() {
        return Err(shape(InvalidProofShapeError::InstanceCountMismatch));
    }
    let config = make_zk_verifier_config();
    let max_log = Pcs::<Challenge, Challenger>::log_max_lde_height(config.pcs());
    for (i, (air, &db)) in airs.iter().zip(degree_bits).enumerate() {
        validate_degree_bits(Some(i), db, 1, max_log).map_err(shape)?;
        let fixed = match &air.inner {
            LrupProofAir::ZkInput(input) => Some(input.height),
            LrupProofAir::ZkRange(_) => Some(RANGE_ROWS),
            _ => None,
        };
        if let Some(h) = fixed {
            let expected = h.trailing_zeros() as usize + 1;
            if db != expected {
                return Err(shape(InvalidProofShapeError::PreprocessedDegreeMismatch {
                    vk_degree_bits: expected,
                    proof_degree_bits: db,
                }));
            }
        }
    }
    Ok(())
}

/// The certificate's statement must be the verifier's: reported as an
/// inconsistent preprocessed verifier key.
pub(crate) fn check_formula_statement(
    given: &FormulaCommitment,
    embedded: &FormulaCommitment,
) -> Result<(), ZkProveVerifyError> {
    if given != embedded || given.check_bounds().is_err() {
        return Err(VerificationError::InvalidProofShape(
            InvalidProofShapeError::PreprocessedVerifierKeyInconsistency,
        )
        .into());
    }
    Ok(())
}

/// Verify a ZK certificate against the statement `com_F` (no CNF): on
/// success, the formula committed in `com_F` is UNSAT.
///
/// Checks, in order: the certificate's embedded `com_F` equals `fcom`;
/// `id_end < 2^29`; Merkle cap sizes; table heights (T_input at `fcom`'s,
/// T_range at 2^20); the hidden-opening shape (incl. the hiding
/// preprocessed round); then the batch proof with T_input's preprocessed
/// root taken from `fcom`.
pub fn verify_zk(fcom: &FormulaCommitment, cert: &ZkCertificate) -> Result<Duration, ZkProveVerifyError> {
    check_formula_statement(fcom, &cert.formula)?;
    assert!(
        (cert.id_end as u64) < MAX_ID,
        "certificate id_end exceeds 2^29 (spec §1, P1)"
    );

    let airs = zk_airs(Some(ZkInputAir {
        clauses: None,
        height: fcom.height(),
    }));
    let pvs = zk_pvs(None, cert.id_end, true);
    let proof = &cert.batch_proof;

    let t0 = Instant::now();
    crate::caps::check_cap_sizes(&proof.commitments, &proof.opening_proof.1)?;
    check_zk_degree_bits(&airs, &proof.degree_bits)?;
    let common = zk_verifier_common(&airs, &proof.degree_bits, Some(fcom));
    crate::hiding_shape::check_hidden_openings(&airs, &common, &proof.opening_proof.0)?;
    verify_batch(&make_zk_verifier_config(), &airs, proof, &pvs, &common)?;
    Ok(t0.elapsed())
}
