//! The per-shard leaf circuit: [`verify_batch_shared_circuit`] at a fixed,
//! explicit [`LeafShape`], with the shard's statement checks and its public outputs
//! ([`LeafOutputs`]).
//!
//! # Shape
//!
//! A [`LeafCircuit`] is built once per [`LeafShape`] and then verifies any shard proof of that
//! shape. The shape is a parameter of construction, never read from the proof being verified:
//! [`LeafCircuit::pack`] captures the proof's shape and refuses it unless it equals the circuit's.
//! The shape fixes everything the circuit's layout depends on:
//! - whether the shard carries T_input (`with_input`; 5 AIRs, else 4);
//! - every AIR's degree bits (circuit constants: the transcript observes them, the domains are
//!   built from them). They are validated as lrup's `check_degree_bits` validates them: the
//!   PCS's height bounds, and the fixed preprocessed heights (T_range at 2^`RANGE_BITS` = 2^20;
//!   T_input at its own height, which is part of the shape);
//! - one root per commitment (cap height 0): main, permutation, quotient and every FRI
//!   commit-phase commitment; no randomization commitment. This replaces lrup's
//!   `check_cap_sizes`;
//! - every opened-value width, quotient chunk count, lookup-terminal presence, and the FRI
//!   proof's structure (commit rounds and arities, final polynomial length, query count, input
//!   openings), captured with `p3-recursion`'s `PreparedRecursive` shapes.
//!
//! A shape is realised by a reference proof ([`LeafShape::from_reference`]): `p3-recursion`
//! allocates targets from a native proof, and its `PreparedRecursive` contract guarantees that two
//! proofs of equal shape select the same allocations, constants and layout. The reference proof's
//! values never enter the circuit; only those of the proof passed to [`LeafCircuit::pack`] do.
//! Without any proof, [`LeafShape::from_degree_bits`] realises the shape from the degree bits
//! alone with a synthesized zero-valued reference ([`crate::keys`]); the two constructors give
//! equal shapes (`tests/keys.rs`). In production the shape follows from the run's shard caps,
//! which the planner chooses per run (`crate::budget`); tests take it from the
//! fixtures.
//!
//! The shard-0 variant does not depend on the formula: T_input's constraints read only its
//! preprocessed columns, so the circuit is built from a T_input of the shape's height with no
//! clauses. The formula enters only through the preprocessed commitment, which is an output.
//!
//! # Formula mode (shard 0 only)
//!
//! The shard-0 variant exists in two formula modes ([`FormulaMode`], part of the shape):
//! - **public** (SNARK): lrup's `InputAir` (no public value, no local constraint) and `RangeAir`.
//!   Sound because the outer verifier recomputes the preprocessed commitment from the CNF.
//! - **private** (`--zk`): lrup's `PrivateInputAir` (the skeleton constrained to be a well-formed
//!   CNF with ids `1..=n`, constraints I1'–I8', and `is_final · (id − n) = 0` for its one public
//!   value `n`) and `PrivateRangeAir` (the range column constrained to `0, 1, 2, …`). Nobody
//!   recomputes the preprocessed commitment, so the circuit checks only what those AIRs check and
//!   pins nothing about the commitment: it stays an unpinned output, as in the public mode.
//!   **`n` is not an input:** its target is the ALU difference `id_start − 1`, with `id_start` the
//!   one id target the line tables share. So the T_input instance the circuit verifies has
//!   `n = id_start − 1` by construction (the derived ids start right after the formula's last
//!   clause), and the proof's own value of `n` is checked against it by the transcript and the
//!   constraint `is_final · (id − n) = 0` (lrup's batch proof alone does not tie `n` to the
//!   derived tables). No Const or Public target is aliased.
//!
//! Every other shard's variant is the same in both modes (plain `RangeAir`, its commitment pinned
//! to lrup's constant), and so is its shape.
//!
//! # Statement checks
//!
//! - `id_start`, `id_end` and `is_final` are one set of targets shared by every AIR's public
//!   values (T_derived `[id_start, id_end, is_final]`, T_hint and T_conflict `[id_start,
//!   id_end]`), so the AIRs cannot disagree on them;
//! - lrup's `check_id_end`: `id_start < 2^29`, `id_end < 2^29` and `id_end - id_start < 2^29`
//!   (so `id_end >= id_start`), each by a bit decomposition;
//! - `is_final` is boolean;
//! - without T_input, the preprocessed commitment (T_range's alone) is the constant lrup
//!   recomputes; with T_input it is an output, bound to the formula at the root;
//! - private formula mode only: T_input's `n` is `id_start − 1` (module docs, "Formula mode").
//!
//! Done by the native outer verifier ([`crate::verify`]): the formula-commitment
//! binding. Public mode: the shard-0 preprocessed root reaches the root's public `formula_root`,
//! which must equal lrup's `formula_commitment` recomputed from the CNF, with T_input at its
//! minimum height (the height the shard-0 shape is built at,
//! [`crate::keys::formula_input_degree_bits`]). Private mode: the root's `formula_root` and `n`
//! stay inside the `--zk` wrap, which publishes only a salted hash of them
//! ([`crate::formula`]); whoever holds the CNF and the opening checks it
//! ([`crate::formula::check_formula`]).
//!
//! Done by the aggregation tree ([`crate::node`]): lrup's cross-shard multiplicity bound (a
//! build-time check over the leaf shapes, [`LeafShape::multiplicity_weight`]), `id_start` from
//! the clause count (the root's public `n`) and contiguity across shards.
//!
//! # Public outputs
//!
//! The outputs are the circuit's Statement exports (`CircuitBuilder::set_statement_exports`),
//! which a layer proof's verifier checks against the caller's expected values. The circuit's
//! public inputs (the Public table) are not outputs: the layer verifier does not see them. See
//! [`LeafOutputs`] for the layout.
//!
//! # Aliasing
//!
//! `connect`-ing two targets that are each written by a Const or a Public row (a public input
//! to a constant, or two public inputs) makes both rows create the same witness on the witness
//! bus; execution still succeeds, but the layer proof's lookups do not balance and it fails
//! native verification (`TerminalSumNonZero`). The leaf never does this: it shares targets
//! instead of connecting public inputs, pins constants through an ALU difference, and
//! [`check_single_source`] refuses a built circuit with such a witness.

use std::fmt;
use std::sync::Arc;

use lrup_air::conflict::ConflictAir;
use lrup_air::derived::DerivedAir;
use lrup_air::hint::HintAir;
use lrup_air::input::InputAir;
use lrup_air::range::{RANGE_BITS, RangeAir};
use lrup_backend_p3::{Cap, LrupProofAir, PaddedInputAir, ShardSpec};
use p3_batch_stark::{BatchProof, BusLayout, CommonData, ProverData};
use p3_circuit::ops::{NpoTypeId, StatementTrace};
use p3_circuit::tables::Traces;
use p3_circuit::{
    Circuit, CircuitBuilder, CircuitBuilderError, NonPrimitiveOpId, Op, StatementExport,
    StatementSchema, WitnessId,
};
use p3_commit::UnivariateStarkPcs;
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use p3_lookup::logup::LogUpGadget;
use p3_lookup::{Lookup, Lookups};
use p3_recursion::pcs::{FriQueryPaths, set_fri_mmcs_private_data};
use p3_recursion::prepared::ConstrainConstantCommitment;
use p3_recursion::shape_reference::batch_proof_shape_reference;
use p3_recursion::types::{CommitmentTargets, OpenedValuesTargetsWithLookups};
use p3_recursion::{FriRecursionConfig, PreparedRecursive, Recursive, RecursiveAir, Target};
use p3_uni_stark::StarkGenericConfig;

use crate::FormulaMode;
use crate::config::{
    Challenger, Commitment, D3Config, DIGEST, EF, F, NativePcs, OpeningProof, PERM, inner_common,
};
use crate::mono::RunError;
use crate::shard::verify_batch_shared_circuit;
use crate::shard::{ShardOutputs, ShardProofTargets, SharedPairTargets, flatten};

/// lrup's id bound (`lrup-backend-p3` `MAX_ID = 1 << 29`, spec §1, P1): every id is below
/// `2^MAX_ID_BITS`.
pub const MAX_ID_BITS: usize = 29;

/// The degree bits T_range's fixed preprocessed table has (lrup's `RANGE_BITS`).
const RANGE_DEGREE_BITS: usize = RANGE_BITS;

/// The FRI proof's allocation shape (`p3-recursion`'s `FriShape` for lrup's PCS).
type OpeningShape = <OpeningProof as PreparedRecursive<EF>>::Shape;

/// Opened-value widths of one AIR instance (in extension elements).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedWidths {
    pub trace_local: usize,
    pub trace_next: Option<usize>,
    pub preprocessed_local: Option<usize>,
    pub preprocessed_next: Option<usize>,
    /// The width of each quotient chunk.
    pub quotient_chunks: Vec<usize>,
    pub random: Option<usize>,
    pub permutation_local: usize,
    pub permutation_next: usize,
}

/// Why a proof or a shape is refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShapeError {
    /// The number of AIR instances is not the shape's (5 with T_input, 4 without).
    InstanceCount { expected: usize, got: usize },
    /// A commitment has other than one cap root (cap height 0).
    CapRoots {
        commitment: &'static str,
        roots: usize,
    },
    /// A randomization commitment (a hiding proof): leaves verify non-hiding shard proofs.
    Randomized,
    /// Degree bits the statement does not allow.
    DegreeBits(String),
    /// The FRI proof is malformed (`p3-recursion`'s shape capture refused it).
    Opening(String),
    /// The proof's shape differs from the circuit's in this part.
    Mismatch(&'static str),
    /// The shard's `with_input` disagrees with the circuit's variant.
    WithInput { circuit: bool, shard: bool },
}

impl fmt::Display for ShapeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InstanceCount { expected, got } => {
                write!(f, "{got} AIR instances, the shape has {expected}")
            }
            Self::CapRoots { commitment, roots } => {
                write!(
                    f,
                    "the {commitment} commitment has {roots} cap roots, not 1"
                )
            }
            Self::Randomized => write!(f, "a randomization (hiding) commitment is present"),
            Self::DegreeBits(e) => write!(f, "degree bits: {e}"),
            Self::Opening(e) => write!(f, "FRI proof shape: {e}"),
            Self::Mismatch(part) => write!(f, "the proof's {part} differ from the circuit's shape"),
            Self::WithInput { circuit, shard } => write!(
                f,
                "the shard has with_input = {shard}, the circuit variant {circuit}"
            ),
        }
    }
}

impl std::error::Error for ShapeError {}

/// The fixed shape of one leaf-circuit variant (module docs). Two shapes are equal when every
/// layout-relevant part is equal; the reference proof that realises a shape is not part of the
/// comparison.
#[derive(Clone)]
pub struct LeafShape {
    with_input: bool,
    /// Shard 0's formula mode (module docs); always [`FormulaMode::Public`] without T_input,
    /// whose variant is the same in both modes.
    formula: FormulaMode,
    degree_bits: Vec<usize>,
    opened: Vec<OpenedWidths>,
    lookup_terminals: Vec<bool>,
    has_permutation: bool,
    opening: OpeningShape,
    /// Realises the shape for target allocation; its values are never used.
    reference: Arc<BatchProof<D3Config>>,
}

impl PartialEq for LeafShape {
    fn eq(&self, other: &Self) -> bool {
        self.with_input == other.with_input
            && self.formula == other.formula
            && self.degree_bits == other.degree_bits
            && self.opened == other.opened
            && self.lookup_terminals == other.lookup_terminals
            && self.has_permutation == other.has_permutation
            && self.opening == other.opening
    }
}

impl fmt::Debug for LeafShape {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LeafShape")
            .field("with_input", &self.with_input)
            .field("formula", &self.formula)
            .field("degree_bits", &self.degree_bits)
            .field("opened", &self.opened)
            .field("lookup_terminals", &self.lookup_terminals)
            .field("has_permutation", &self.has_permutation)
            .finish_non_exhaustive()
    }
}

/// The parts of a proof's shape that are compared, in comparison order.
struct Captured {
    degree_bits: Vec<usize>,
    opened: Vec<OpenedWidths>,
    lookup_terminals: Vec<bool>,
    has_permutation: bool,
    opening: OpeningShape,
}

fn one_root(commitment: &'static str, cap: &Cap) -> Result<(), ShapeError> {
    match cap.num_roots() {
        1 => Ok(()),
        roots => Err(ShapeError::CapRoots { commitment, roots }),
    }
}

/// Capture `proof`'s shape, refusing anything but one root per commitment (lrup's
/// `check_cap_sizes`) and a non-hiding proof.
fn capture(proof: &BatchProof<D3Config>) -> Result<Captured, ShapeError> {
    let c = &proof.commitments;
    one_root("main", &c.main)?;
    if let Some(p) = &c.permutation {
        one_root("permutation", p)?;
    }
    one_root("quotient", &c.quotient_chunks)?;
    if c.random.is_some() {
        return Err(ShapeError::Randomized);
    }
    for cap in &proof.opening_proof.commit_phase_commits {
        one_root("FRI commit-phase", cap)?;
    }
    let opened = proof
        .opened_values
        .instances
        .iter()
        .map(|i| {
            let b = &i.base_opened_values;
            OpenedWidths {
                trace_local: b.trace_local.len(),
                trace_next: b.trace_next.as_ref().map(Vec::len),
                preprocessed_local: b.preprocessed.as_ref().map(|p| p.local.len()),
                preprocessed_next: b
                    .preprocessed
                    .as_ref()
                    .and_then(|p| p.next.as_ref().map(Vec::len)),
                quotient_chunks: b.quotient_chunks.iter().map(Vec::len).collect(),
                random: b.random.as_ref().map(Vec::len),
                permutation_local: i.permutation_local.len(),
                permutation_next: i.permutation_next.len(),
            }
        })
        .collect();
    let opening = <OpeningProof as PreparedRecursive<EF>>::input_shape(&proof.opening_proof)
        .map_err(|e| ShapeError::Opening(format!("{e:?}")))?;
    Ok(Captured {
        degree_bits: proof.degree_bits.clone(),
        opened,
        lookup_terminals: proof.lookup_terminals.iter().map(Option::is_some).collect(),
        has_permutation: c.permutation.is_some(),
        opening,
    })
}

impl LeafShape {
    /// The shape of `reference`, a shard proof of a shard with (or without) T_input, validated
    /// against lrup's statement: the instance count, one root per commitment, and degree bits
    /// that lrup's `check_degree_bits` accepts. Use a proof of the target shape (the
    /// fixtures in tests), never the proof a circuit is then asked to verify.
    pub fn from_reference(
        reference: BatchProof<D3Config>,
        with_input: bool,
    ) -> Result<Self, ShapeError> {
        Self::from_reference_in(FormulaMode::Public, reference, with_input)
    }

    /// [`Self::from_reference`] in formula mode `formula` (module docs; it matters for shard 0
    /// only: a variant without T_input is the public one in both modes).
    pub fn from_reference_in(
        formula: FormulaMode,
        reference: BatchProof<D3Config>,
        with_input: bool,
    ) -> Result<Self, ShapeError> {
        let formula = if with_input {
            formula
        } else {
            FormulaMode::Public
        };
        let expected = if with_input { 5 } else { 4 };
        let got = reference.opened_values.instances.len();
        if got != expected
            || reference.degree_bits.len() != expected
            || reference.lookup_terminals.len() != expected
        {
            return Err(ShapeError::InstanceCount { expected, got });
        }
        check_degree_bits(&reference.degree_bits)?;
        let captured = capture(&reference)?;
        let shape = Self {
            with_input,
            formula,
            degree_bits: captured.degree_bits,
            opened: captured.opened,
            lookup_terminals: captured.lookup_terminals,
            has_permutation: captured.has_permutation,
            opening: captured.opening,
            reference: Arc::new(reference),
        };
        Ok(shape)
    }

    /// The shape of a shard proof with per-AIR `degree_bits` (batch order: [input,] derived,
    /// hint, conflict, range), from lrup's AIRs and inner config alone: no proof. The degree
    /// bits are validated as lrup's `check_degree_bits` validates them (the instance count, the
    /// PCS's height bounds, T_range at 2^`RANGE_BITS`) before anything else reads them; the shape
    /// is then realised by `p3-recursion`'s zero-valued shape reference
    /// ([`p3_recursion::shape_reference::batch_proof_shape_reference`]), which has exactly the
    /// structure lrup's prover outputs (`tests/keys.rs` checks it against the fixtures).
    pub fn from_degree_bits(with_input: bool, degree_bits: &[usize]) -> Result<Self, ShapeError> {
        Self::from_degree_bits_in(FormulaMode::Public, with_input, degree_bits)
    }

    /// [`Self::from_degree_bits`] in formula mode `formula` (module docs; shard 0 only). In the
    /// private mode T_input's degree bits come from the proof header (the verifier has no CNF);
    /// they are validated like every other table's, against the inner PCS's height bounds.
    pub fn from_degree_bits_in(
        formula: FormulaMode,
        with_input: bool,
        degree_bits: &[usize],
    ) -> Result<Self, ShapeError> {
        let formula = if with_input {
            formula
        } else {
            FormulaMode::Public
        };
        let expected = if with_input { 5 } else { 4 };
        if degree_bits.len() != expected {
            return Err(ShapeError::InstanceCount {
                expected,
                got: degree_bits.len(),
            });
        }
        check_degree_bits(degree_bits)?;
        let airs = shape_airs(formula, with_input, degree_bits);
        let common = shape_common(formula, with_input, &airs, degree_bits)
            .map_err(ShapeError::Opening)?;
        let lookups: Vec<Vec<Lookup<F>>> = common
            .lookups
            .iter()
            .map(|l| l.iter().cloned().collect())
            .collect();
        let mut reference = batch_proof_shape_reference(
            &D3Config::lrup_inner(),
            &airs,
            degree_bits,
            &common,
            &lookups,
            &LogUpGadget,
        )
        .map_err(|e| ShapeError::Opening(format!("{e:?}")))?;
        // Shard mode: the shared LogUp pair is drawn once by the cross-shard transcript, so a
        // shard proof carries no per-shard lookup grind (the leaf allocates no target for it).
        reference.lookup_pow_witness = None;
        Self::from_reference_in(formula, reference, with_input)
    }

    /// The reference proof that realises this shape (a fixture's, or a synthesized one).
    pub fn reference(&self) -> &BatchProof<D3Config> {
        &self.reference
    }

    pub fn with_input(&self) -> bool {
        self.with_input
    }

    /// The formula mode of this variant ([`FormulaMode::Public`] without T_input).
    pub fn formula(&self) -> FormulaMode {
        self.formula
    }

    /// Per-AIR degree bits, in batch order ([input,] derived, hint, conflict, range).
    pub fn degree_bits(&self) -> &[usize] {
        &self.degree_bits
    }

    /// This shape's term of lrup's cross-shard LogUp multiplicity bound
    /// (`check_shared_multiplicity_height_bound`): `Σ w_i · h_i` over its AIRs, with
    /// `w_i` an AIR's total lookup count weight and `h_i = 2^degree_bits[i]` its trace height
    /// (the inner proofs are not hiding, so the height is the un-extended one lrup uses).
    pub fn multiplicity_weight(&self) -> u128 {
        self.airs()
            .iter()
            .zip(&self.degree_bits)
            .map(|(air, &bits)| {
                let weight = Lookups::<F>::from_air::<EF, _>(air).total_count_weight();
                u128::from(weight) << bits
            })
            .sum()
    }

    /// Refuse `proof` unless its shape is this one.
    pub fn check(&self, proof: &BatchProof<D3Config>) -> Result<(), ShapeError> {
        let n = self.degree_bits.len();
        let got = proof.opened_values.instances.len();
        if got != n || proof.degree_bits.len() != n || proof.lookup_terminals.len() != n {
            return Err(ShapeError::InstanceCount { expected: n, got });
        }
        let c = capture(proof)?;
        if c.degree_bits != self.degree_bits {
            return Err(ShapeError::Mismatch("degree bits"));
        }
        if c.opened != self.opened {
            return Err(ShapeError::Mismatch("opened-value widths"));
        }
        if c.lookup_terminals != self.lookup_terminals || c.has_permutation != self.has_permutation
        {
            return Err(ShapeError::Mismatch(
                "lookup terminals or permutation commitment",
            ));
        }
        if c.opening != self.opening {
            return Err(ShapeError::Mismatch("FRI proof structure"));
        }
        Ok(())
    }

    /// The shard's AIRs as the circuit sees them: T_input (if any) with the shape's height and no
    /// clauses (its constraints read only preprocessed columns), then T_derived, T_hint,
    /// T_conflict, T_range.
    fn airs(&self) -> Vec<LrupProofAir> {
        shape_airs(self.formula, self.with_input, &self.degree_bits)
    }
}

/// The common data a leaf shape (and its circuit) is built from: the statement's preprocessed
/// metadata and lookups at the shape's degree bits.
///
/// - **Private shard 0:** built by the fork's `CommonData::from_airs_and_degrees_committed`, which
///   reads no preprocessed trace and commits nothing, with the fixed public dummy commitment
///   [`private_shape_commitment`] (one all-zero root). The cost does not depend on T_input's
///   (header-declared) height. Sound because the value is never used: the private shard-0 leaf
///   takes the real preprocessed commitment as circuit inputs and pins nothing
///   ([`LeafCircuit::fixed_preprocessed`] is `None`); only the shape (one cap root, the
///   per-instance widths and degree bits) enters the circuit. `tests/private_formula.rs` checks
///   that the keys equal those of the reference derivation, which commits the all-zero skeleton.
/// - **Every other variant** (public shard 0, and shards ≥ 1 in both modes): lrup's preprocessed
///   commitment of the clause-less AIRs. Shards ≥ 1 need its real value (the leaf pins
///   T_range's commitment as a constant).
fn shape_common(
    formula: FormulaMode,
    with_input: bool,
    airs: &[LrupProofAir],
    degree_bits: &[usize],
) -> Result<CommonData<D3Config>, String> {
    let config = lrup_backend_p3::make_config();
    let common = if with_input && formula.is_private() && !legacy_private_common() {
        CommonData::from_airs_and_degrees_committed(
            &config,
            airs,
            degree_bits,
            private_shape_commitment(),
        )
    } else {
        ProverData::from_airs_and_degrees(&config, airs, degree_bits)
            .map_err(|e| format!("{e:?}"))?
            .common
    };
    Ok(inner_common(common))
}

/// The dummy preprocessed commitment of a private shard-0 shape: one all-zero root (a fixed
/// public constant; [`shape_common`]).
pub fn private_shape_commitment() -> Cap {
    Cap::new(vec![[F::ZERO; DIGEST]])
}

thread_local! {
    static LEGACY_PRIVATE_COMMON: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn legacy_private_common() -> bool {
    LEGACY_PRIVATE_COMMON.with(std::cell::Cell::get)
}

/// Test reference only: run `f` with private shard-0 shapes derived by the reference derivation on this thread
/// (the all-zero T_input skeleton and T_range materialised and committed, as
/// `ProverData::from_airs_and_degrees` does; cost linear in T_input's height). For the test that
/// [`shape_common`]'s default derivation gives byte-identical keys; never use it in production.
#[doc(hidden)]
pub fn with_legacy_private_common<R>(f: impl FnOnce() -> R) -> R {
    struct Reset(bool);
    impl Drop for Reset {
        fn drop(&mut self) {
            LEGACY_PRIVATE_COMMON.with(|c| c.set(self.0));
        }
    }
    let _reset = Reset(LEGACY_PRIVATE_COMMON.with(|c| c.replace(true)));
    f()
}

/// lrup's `check_degree_bits` on a shape's degree bits (batch order): the PCS's height bounds,
/// T_range at 2^`RANGE_BITS`. T_input's height is the shape's own; nothing in the leaf ties it to
/// the formula. Public mode: the root's formula binding does (the commitment recomputed
/// from the CNF at this height; [`crate::keys`] takes the height from the CNF). Private mode: the
/// height is a public header field (a power-of-two bucket of the formula's size), and the
/// formula commitment's opening is checked at it ([`crate::formula::check_formula`]).
fn check_degree_bits(degree_bits: &[usize]) -> Result<(), ShapeError> {
    let pcs = D3Config::lrup_inner();
    let pcs = pcs.pcs();
    for (i, &db) in degree_bits.iter().enumerate() {
        p3_uni_stark::validate_degree_bits(
            Some(i),
            db,
            0,
            <NativePcs as UnivariateStarkPcs<EF, Challenger>>::log_min_trace_height(pcs),
            <NativePcs as UnivariateStarkPcs<EF, Challenger>>::log_max_trace_height(pcs),
        )
        .map_err(|e| ShapeError::DegreeBits(e.to_string()))?;
    }
    let range = *degree_bits
        .last()
        .ok_or_else(|| ShapeError::DegreeBits("no AIR".into()))?;
    if range != RANGE_DEGREE_BITS {
        return Err(ShapeError::DegreeBits(format!(
            "T_range has degree bits {range}, its preprocessed table {RANGE_DEGREE_BITS}"
        )));
    }
    Ok(())
}

/// A shape's AIRs (see [`LeafShape::airs`]). A private shard 0 has lrup's private statement
/// (`PrivateInputAir` with no clauses, `PrivateRangeAir`); a shard without T_input has the public
/// four in both modes (plain `RangeAir`), never the private ones minus T_input.
fn shape_airs(formula: FormulaMode, with_input: bool, degree_bits: &[usize]) -> Vec<LrupProofAir> {
    if with_input && formula.is_private() {
        return lrup_backend_p3::private_statement_airs(1usize << degree_bits[0]);
    }
    let mut airs = statement_airs(with_input.then(|| 1usize << degree_bits[0]));
    if !with_input {
        airs.remove(0);
    }
    airs
}

/// The five AIRs, with T_input of `input_height` rows (no clauses) or of one row.
fn statement_airs(input_height: Option<usize>) -> Vec<LrupProofAir> {
    let input = InputAir {
        id_start: 0,
        clauses: Vec::new(),
    };
    vec![
        LrupProofAir::Input(PaddedInputAir::with_min_height(
            input,
            input_height.unwrap_or(1),
        )),
        LrupProofAir::Derived(DerivedAir),
        LrupProofAir::Hint(HintAir),
        LrupProofAir::Conflict(ConflictAir),
        LrupProofAir::Range(RangeAir),
    ]
}

/// The statement's bus table, which depends only on the five AIRs' lookups, not on the formula
/// (`crate::statement::statement_bus_layout` gives the same table).
pub fn leaf_bus_layout() -> BusLayout {
    let lookups: Vec<Lookups<F>> = statement_airs(None)
        .iter()
        .map(Lookups::<F>::from_air::<EF, _>)
        .collect();
    BusLayout::from_lookups(lookups.iter().flat_map(|l| l.iter()))
        .expect("lrup's statement has a valid bus layout")
}

/// The leaf's public outputs, in Statement order (25 base-field elements):
///
/// | slots | value | type |
/// |---|---|---|
/// | 0..6 | `binding_digest` = `H(ShardBinding)` | 6 × base |
/// | 6..9 | `alpha` | extension (3 coefficients) |
/// | 9..12 | `beta` | extension |
/// | 12..15 | `terminal_sum`, the sum of the shard's LogUp terminals | extension |
/// | 15 | `id_start` | base, `< 2^29` |
/// | 16 | `id_end` | base, `< 2^29`, `>= id_start` |
/// | 17 | `is_final` | base, 0 or 1 |
/// | 18 | `with_input` (the variant; a constant of the circuit) | base, 0 or 1 |
/// | 19..25 | `preprocessed_root`: the shard's preprocessed commitment (cap height 0, one root; with T_input it binds the formula, without it is T_range's constant) | 6 × base |
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafOutputs {
    pub binding_digest: [F; DIGEST],
    pub alpha: EF,
    pub beta: EF,
    pub terminal_sum: EF,
    pub id_start: u32,
    pub id_end: u32,
    pub is_final: bool,
    pub with_input: bool,
    pub preprocessed_root: [F; DIGEST],
}

impl LeafOutputs {
    /// Base-field elements in the Statement.
    pub const LEN: usize = 2 * DIGEST + 3 * D3 + 4;

    /// The Statement values, in order.
    pub fn to_statement(&self) -> Vec<F> {
        let mut out = Vec::with_capacity(Self::LEN);
        out.extend(self.binding_digest);
        for e in [self.alpha, self.beta, self.terminal_sum] {
            out.extend_from_slice(e.as_basis_coefficients_slice());
        }
        out.extend([
            F::from_u32(self.id_start),
            F::from_u32(self.id_end),
            F::from_bool(self.is_final),
            F::from_bool(self.with_input),
        ]);
        out.extend(self.preprocessed_root);
        out
    }

    /// Parse Statement values; `None` unless well formed (the length, ids below 2^32, flags 0 or
    /// 1).
    pub fn from_statement(values: &[F]) -> Option<Self> {
        if values.len() != Self::LEN {
            return None;
        }
        let digest = |at: usize| -> [F; DIGEST] { values[at..at + DIGEST].try_into().unwrap() };
        let ext = |at: usize| EF::from_basis_coefficients_slice(&values[at..at + D3]);
        let u32_at = |at: usize| u32::try_from(values[at].as_canonical_u64()).ok();
        let flag = |at: usize| match values[at].as_canonical_u64() {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        };
        let base = DIGEST + 3 * D3;
        Some(Self {
            binding_digest: digest(0),
            alpha: ext(DIGEST)?,
            beta: ext(DIGEST + D3)?,
            terminal_sum: ext(DIGEST + 2 * D3)?,
            id_start: u32_at(base)?,
            id_end: u32_at(base + 1)?,
            is_final: flag(base + 2)?,
            with_input: flag(base + 3)?,
            preprocessed_root: digest(base + 4),
        })
    }
}

/// The extension degree.
const D3: usize = crate::config::D;

/// `lrup`'s `check_id_end` in circuit: `id_start`, `id_end` and `id_end - id_start` are each
/// below `2^MAX_ID_BITS`, so `id_start <= id_end < 2^29` as integers.
pub fn assert_id_range(
    circuit: &mut CircuitBuilder<EF>,
    id_start: Target,
    id_end: Target,
) -> Result<(), CircuitBuilderError> {
    circuit.decompose_to_bits::<F>(id_start, MAX_ID_BITS)?;
    circuit.decompose_to_bits::<F>(id_end, MAX_ID_BITS)?;
    let span = circuit.sub(id_end, id_start);
    circuit.decompose_to_bits::<F>(span, MAX_ID_BITS)?;
    Ok(())
}

/// The first witness written by more than one Const or Public row, if any (module docs,
/// "Aliasing"): such a circuit executes but its layer proof does not verify.
pub fn check_single_source(circuit: &Circuit<EF>) -> Result<(), WitnessId> {
    let mut seen = std::collections::HashSet::new();
    for op in &circuit.ops {
        let out = match op {
            Op::Const { out, .. } | Op::Public { out, .. } => *out,
            _ => continue,
        };
        if !seen.insert(out) {
            return Err(out);
        }
    }
    Ok(())
}

/// Why a leaf circuit could not be built or filled.
#[derive(Debug)]
pub enum LeafError {
    Shape(ShapeError),
    /// The in-circuit verifier refused to build (its message).
    Verifier(String),
    Builder(CircuitBuilderError),
    /// The built circuit writes this witness from two Const/Public rows.
    Aliased(WitnessId),
    /// The common data could not be rebuilt for the shape (its message).
    Common(String),
}

impl fmt::Display for LeafError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Shape(e) => write!(f, "shape: {e}"),
            Self::Verifier(e) => write!(f, "in-circuit verifier: {e}"),
            Self::Builder(e) => write!(f, "circuit builder: {e:?}"),
            Self::Aliased(w) => write!(f, "witness {w:?} is written by two Const/Public rows"),
            Self::Common(e) => write!(f, "common data: {e}"),
        }
    }
}

impl std::error::Error for LeafError {}

impl From<ShapeError> for LeafError {
    fn from(e: ShapeError) -> Self {
        Self::Shape(e)
    }
}

impl From<CircuitBuilderError> for LeafError {
    fn from(e: CircuitBuilderError) -> Self {
        Self::Builder(e)
    }
}

/// What a shard's prover supplies to fill a leaf circuit.
pub struct LeafWitness<'a> {
    pub proof: &'a BatchProof<D3Config>,
    /// The shard's place in the refutation (from the certificate's `id_end`s).
    pub spec: ShardSpec,
    /// The shared LogUp pair.
    pub shared: (EF, EF),
    /// The shard's preprocessed commitment (from its statement).
    pub preprocessed_commitment: &'a Cap,
    /// The proof's per-query FRI Merkle paths ([`crate::shard::shard_query_paths`]).
    pub query_paths: &'a [FriQueryPaths<F, DIGEST>],
}

/// A built leaf circuit (module docs).
pub struct LeafCircuit {
    pub circuit: Circuit<EF>,
    shape: LeafShape,
    schema: StatementSchema,
    mmcs_op_ids: Vec<NonPrimitiveOpId>,
    /// Without T_input: the constant preprocessed commitment (T_range's).
    fixed_preprocessed: Option<Cap>,
    /// Test outputs: the transcript values of [`ShardOutputs`].
    pub outputs: ShardOutputs,
}

impl LeafCircuit {
    /// Build the leaf circuit of `shape` under `config` (lrup's inner config, or a variant of it
    /// for negative tests).
    pub fn build(config: &D3Config, shape: &LeafShape) -> Result<Self, LeafError> {
        let airs = shape.airs();
        let common = shape_common(shape.formula, shape.with_input, &airs, &shape.degree_bits)
            .map_err(LeafError::Common)?;
        let layout = leaf_bus_layout();
        let reference = &*shape.reference;

        let mut builder = CircuitBuilder::<EF>::new();
        config
            .prepare_circuit_for_verification(&mut builder)
            .map_err(|e| LeafError::Verifier(format!("{e:?}")))?;

        // Allocation, in `ShardProofTargets::allocate`'s order (and `Self::pack`'s): the shard's
        // ids, the proof, its terminals, the preprocessed commitment, the shared pair. The ids
        // are one set of targets, shared by every AIR's public values.
        let id_start = builder.alloc_public_input("leaf id_start");
        let id_end = builder.alloc_public_input("leaf id_end");
        let is_final = builder.alloc_public_input("leaf is_final");
        // Private formula (module docs): T_input's public value `n` is no input but the ALU
        // difference `id_start - 1`, so the verified instance has `n = id_start - 1` by
        // construction. Only the private variant allocates it (the public circuits are
        // unchanged); `id_start` is a Public row and stays its only writer.
        let private_n = if airs
            .iter()
            .any(|a| matches!(a, LrupProofAir::PrivateInput(_)))
        {
            let one = builder.define_const(EF::ONE);
            Some(builder.sub(id_start, one))
        } else {
            None
        };
        let mut air_public_targets: Vec<Vec<Target>> = Vec::with_capacity(airs.len());
        for air in &airs {
            air_public_targets.push(match air {
                LrupProofAir::Derived(_) => vec![id_start, id_end, is_final],
                LrupProofAir::Hint(_) | LrupProofAir::Conflict(_) => vec![id_start, id_end],
                LrupProofAir::PrivateInput(_) => {
                    debug_assert_eq!(lrup_air::input_private::pv::N, 0);
                    vec![private_n.expect("allocated for a private T_input")]
                }
                LrupProofAir::Input(_) | LrupProofAir::Range(_) | LrupProofAir::PrivateRange(_) => {
                    vec![]
                }
            });
        }
        for (air, pv) in airs.iter().zip(&air_public_targets) {
            let air: &dyn RecursiveAir<F, EF, p3_lookup::logup::LogUpGadget> = air;
            if air.expected_public_input_count() != Some(pv.len()) {
                return Err(LeafError::Verifier(
                    "an AIR's public value count changed".into(),
                ));
            }
        }
        let commitments =
            CommitmentTargets::<EF, Commitment>::new(&mut builder, &reference.commitments);
        let instances: Vec<OpenedValuesTargetsWithLookups<D3Config>> = reference
            .opened_values
            .instances
            .iter()
            .map(|instance| OpenedValuesTargetsWithLookups::new(&mut builder, instance))
            .collect();
        let opening_proof = OpeningProof::new(&mut builder, &reference.opening_proof);
        let lookup_terminals = shape
            .lookup_terminals
            .iter()
            .map(|&present| present.then(|| builder.alloc_public_input("lookup terminal")))
            .collect();
        let preprocessed = common
            .preprocessed
            .as_ref()
            .ok_or_else(|| LeafError::Common("lrup's statement has preprocessed tables".into()))?;
        let preprocessed_commitment = Commitment::new(&mut builder, &preprocessed.commitment);
        let shared = SharedPairTargets {
            alpha: builder.alloc_public_input("shared lookup alpha"),
            beta: builder.alloc_public_input("shared lookup beta"),
        };
        let flattened = flatten(&instances);
        let targets = ShardProofTargets {
            air_public_targets,
            commitments,
            instances,
            flattened,
            opening_proof,
            lookup_terminals,
            degree_bits: shape.degree_bits.clone(),
            preprocessed_commitment: Some(preprocessed_commitment.clone()),
            shared,
        };

        let outputs =
            verify_batch_shared_circuit(config, &airs, &mut builder, &targets, &common, &layout)
                .map_err(|e| LeafError::Verifier(format!("{e:?}")))?;

        // Statement checks.
        assert_id_range(&mut builder, id_start, id_end)?;
        builder.assert_bool(is_final);
        let fixed_preprocessed = if shape.with_input {
            None
        } else {
            // T_range's commitment alone: formula-independent, so a constant.
            preprocessed_commitment
                .constrain_constant(&mut builder, &preprocessed.commitment)
                .map_err(|e| LeafError::Verifier(format!("{e:?}")))?;
            Some(preprocessed.commitment.clone())
        };

        // Public outputs, in `LeafOutputs` order.
        let with_input = builder.define_const(EF::from_bool(shape.with_input));
        let [root] = preprocessed_commitment.cap_targets.as_slice() else {
            return Err(ShapeError::CapRoots {
                commitment: "preprocessed",
                roots: preprocessed_commitment.cap_targets.len(),
            }
            .into());
        };
        let mut exports: Vec<StatementExport> = outputs
            .binding_digest
            .iter()
            .map(|&t| StatementExport::Base(t))
            .collect();
        exports.extend(
            [outputs.alpha, outputs.beta, outputs.terminal_sum].map(StatementExport::Extension),
        );
        exports.extend([id_start, id_end, is_final, with_input].map(StatementExport::Base));
        exports.extend(root.iter().map(|&t| StatementExport::Base(t)));
        let schema = builder.set_statement_exports::<F>(&exports)?;
        debug_assert_eq!(schema.base_len(), LeafOutputs::LEN);

        let circuit = builder.build()?;
        check_single_source(&circuit).map_err(LeafError::Aliased)?;
        Ok(Self {
            circuit,
            shape: shape.clone(),
            schema,
            mmcs_op_ids: outputs.mmcs_op_ids.clone(),
            fixed_preprocessed,
            outputs,
        })
    }

    pub fn shape(&self) -> &LeafShape {
        &self.shape
    }

    /// The Statement schema of the outputs (25 base elements).
    pub fn statement_schema(&self) -> &StatementSchema {
        &self.schema
    }

    /// The constant preprocessed commitment of a variant without T_input.
    pub fn fixed_preprocessed(&self) -> Option<&Cap> {
        self.fixed_preprocessed.as_ref()
    }

    /// The (public, private) input values for `w`, after checking that the proof has this
    /// circuit's shape and the shard this variant.
    pub fn pack(&self, w: &LeafWitness<'_>) -> Result<(Vec<EF>, Vec<EF>), ShapeError> {
        if w.spec.with_input != self.shape.with_input {
            return Err(ShapeError::WithInput {
                circuit: self.shape.with_input,
                shard: w.spec.with_input,
            });
        }
        self.shape.check(w.proof)?;
        Ok(Self::pack_unchecked(w))
    }

    /// [`Self::pack`] without the shape check: for negative tests of what the circuit itself
    /// rejects.
    #[doc(hidden)]
    pub fn pack_unchecked(w: &LeafWitness<'_>) -> (Vec<EF>, Vec<EF>) {
        let proof = w.proof;
        let mut public: Vec<EF> = vec![
            EF::from_u32(w.spec.id_start),
            EF::from_u32(w.spec.id_end),
            EF::from_bool(w.spec.is_final),
        ];
        public.extend(CommitmentTargets::<EF, Commitment>::get_values(
            &proof.commitments,
        ));
        public.extend(OpeningProof::get_values(&proof.opening_proof));
        public.extend(proof.lookup_terminals.iter().flatten().map(|t| t.0));
        public.extend(<Commitment as Recursive<EF>>::get_values(
            w.preprocessed_commitment,
        ));
        public.extend([w.shared.0, w.shared.1]);

        let mut private = Vec::new();
        for instance in &proof.opened_values.instances {
            private
                .extend(OpenedValuesTargetsWithLookups::<D3Config>::get_private_values(instance));
        }
        private.extend(OpeningProof::get_private_values(&proof.opening_proof));
        (public, private)
    }

    /// Fill and execute the circuit for `w` (shape-checked).
    pub fn run(&self, w: &LeafWitness<'_>) -> Result<Traces<EF>, LeafRunError> {
        let (public, private) = self.pack(w).map_err(LeafRunError::Shape)?;
        self.run_packed(&public, &private, w.query_paths)
            .map_err(LeafRunError::Run)
    }

    /// Execute with already packed inputs.
    pub fn run_packed(
        &self,
        public: &[EF],
        private: &[EF],
        query_paths: &[FriQueryPaths<F, DIGEST>],
    ) -> Result<Traces<EF>, RunError> {
        let mut runner = self.circuit.runner();
        runner.set_public_inputs(public)?;
        runner.set_private_inputs(private)?;
        set_fri_mmcs_private_data::<F, EF, DIGEST>(
            &mut runner,
            &self.mmcs_op_ids,
            query_paths,
            PERM,
        )
        .map_err(RunError::PrivateData)?;
        Ok(runner.run()?)
    }
}

/// Why filling and executing a leaf circuit failed.
#[derive(Debug)]
pub enum LeafRunError {
    /// Refused before execution: the proof's shape or the shard's variant.
    Shape(ShapeError),
    /// Execution (a failed check is a witness conflict) or the private data.
    Run(RunError),
}

impl fmt::Display for LeafRunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Shape(e) => write!(f, "refused before execution: {e}"),
            Self::Run(e) => write!(f, "execution: {e}"),
        }
    }
}

impl std::error::Error for LeafRunError {}

/// The Statement values an execution produced (the leaf's outputs, see [`LeafOutputs`]).
pub fn statement_values(traces: &Traces<EF>) -> Option<Vec<F>> {
    traces
        .non_primitive_trace::<StatementTrace<F>>(&NpoTypeId::statement())
        .map(|t| t.values.clone())
}

/// The common data a shard's prover holds for its own statement (for its preprocessed
/// commitment and query paths): `crate::statement::ShardStatement::common`.
pub fn preprocessed_commitment(common: &CommonData<D3Config>) -> Option<&Cap> {
    common.preprocessed.as_ref().map(|p| &p.commitment)
}
