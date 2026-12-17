//! The aggregation tree's nodes and root.
//!
//! # What a node proves
//!
//! A node verifies two child layer proofs (each a leaf or a node) in circuit and combines their
//! statements. Every child statement, leaf or node, is the same 25 base elements
//! ([`SubtreeOutputs`], the leaf's [`LeafOutputs`] layout), so the node's own statement is one
//! too and nodes compose at any level. For children `l`, `r` the node enforces exactly:
//!
//! | relation | output |
//! |---|---|
//! | `l.alpha = r.alpha`, `l.beta = r.beta` (per coefficient) | `alpha`, `beta` = `l`'s |
//! | — | `binding_digest = compress(l.digest, r.digest)` (`MyCompress`, lrup's binding-tree node) |
//! | `l.id_end + 1 = r.id_start` | `id_start = l.id_start`, `id_end = r.id_end` |
//! | `l.is_final = 0` | `is_final = r.is_final` |
//! | `r.with_input = 0` | `with_input = l.with_input` |
//! | — | `terminal_sum = l.terminal_sum + r.terminal_sum` |
//! | — | `preprocessed_root = l.preprocessed_root` |
//!
//! Ids stay below `2^29` as integers (every leaf range-checks its own), so `+ 1` cannot wrap.
//! Every leaf but the last is the rightmost leaf of some left child, so `is_final = 0` reaches
//! all of them; every leaf but the first is the leftmost leaf of some right child, so
//! `with_input = 0` does. `r.preprocessed_root` is dropped: `r`'s leftmost leaf has no T_input,
//! and such a leaf pins its preprocessed commitment to T_range's constant itself.
//!
//! # Which circuit is each child
//!
//! A node verifies each child against a **fixed verifying key**: the child circuit's
//! [`CircuitVerifier`] (its config, its table AIRs and heights, and its preprocessed
//! commitment, which commits to the circuit's whole program). `p3-recursion`'s trusted path
//! builds the child verifier from that descriptor, never from the proof, and pins the child's
//! preprocessed commitment to the descriptor's as circuit constants
//! (`TrustedPcsRecursionBackend::constrain_trusted_preprocessing`, an ALU difference per limb).
//! A proof of any other circuit, even one of identical shape, observes another commitment and
//! fails that pin (`tests/aggregation.rs`, `wrong_circuit_child_is_rejected`). The child's
//! in-circuit verifier is allocated either from one of its proofs ([`ChildKey::leaf`],
//! [`NodeCircuit::key`]) or from its verifier alone through the fork's shape-only trusted path
//! ([`ChildKey::leaf_from_shape`], [`NodeCircuit::key_from_verifier`]; [`crate::keys`]); both give
//! the same circuit (`tests/keys.rs`).
//!
//! The key is a constant of the node, so a node circuit is determined by its two children's
//! keys: a node over (shard-0 leaf, middle leaf) differs from one over (middle, middle) and
//! from one over two nodes. The keys therefore form a tower: the root's verifying key pins its
//! children's, which pin theirs, down to the leaf variants. A node never needs to "know" whether
//! a child is a leaf or a node at run time: each slot accepts exactly one circuit. One tree of
//! `K` shards needs one circuit per distinct subtree class ([`crate::tree::Tree::kind`]): with
//! one shard-0 and one middle leaf variant that is `O(log K)` node circuits, all perfect
//! all-middle subtrees of one size sharing theirs. The tree's shape is checked when each node is
//! built ([`ChildKey::num_shards`]: the left child must be the RFC 6962 split), so the root's
//! verifying key implies the shape and `K`.
//!
//! # The root
//!
//! The root is the top node with these checks added, for its shard count `K` (a constant):
//! - `(alpha, beta)` is recomputed in circuit from the cross-shard transcript
//!   (`p3_batch_stark::shard`: the domain-separated `"p3-batch-stark/SHRD"` seed, then `K`, then
//!   the binding root, a zero-bit grind that absorbs nothing, then two extension samples) with
//!   the circuit challenger, and must equal the propagated pair;
//! - `with_input = 1`, `is_final = 1`, `terminal_sum = 0`;
//! - `id_end < 2^29` (already true of every leaf; checked again), and the public
//!   `n = id_start - 1 < 2^29` (lrup derives `id_start = n + 1` from the clause list:
//!   `parse_dimacs` numbers inputs from 1, `verify_sharded_parts` starts derived ids after them);
//! - the cross-shard multiplicity bound, at build time: see [`multiplicity_bound`].
//!
//! For `K = 1` the root has a single child (shard 0's leaf, which must then be final).
//!
//! **Binding `K`.** `K` is implied by the shape (the root's verifying key is built for one
//! `K`), and it is also a public value: the verifier must know `K` to pick the root's verifying
//! key anyway, and stating it makes a proof self-describing and lets the outer verifier reject a
//! proof for another `K` by its statement alone. In the SNARK mode nothing is hidden, so
//! publishing `K` costs nothing (for `--zk`, see [`crate::outer_zk`]).
//!
//! **Root public values** ([`RootOutputs`], 8 base elements): the formula commitment (shard 0's
//! preprocessed root: T_input and T_range under one commitment), `n`, `K`.
//!
//! # Aliasing
//!
//! As in the leaf ([`crate::leaf`], "Aliasing"): no Public or Const target is ever connected to
//! another. Equalities go through an ALU output ([`assert_equal`]), and every built circuit is
//! checked with [`check_single_source`].

use std::fmt;
use std::sync::Arc;
use std::time::Duration;

use lrup_backend_p3::binding_tree::{BindingHasher, split_point};
use p3_batch_stark::shard::shared_lookup_domain_separator;
use p3_batch_stark::{BusLayout, replay_shared_lookup_challenges};
use p3_circuit::ops::{PermCall, PermConfig};
use p3_circuit::tables::Traces;
use p3_circuit::{Circuit, CircuitBuilder, CircuitBuilderError, StatementExport};
use p3_circuit_prover::{BatchStarkProof, CircuitVerifier};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use p3_recursion::traits::RecursiveChallenger;
use p3_recursion::transcript::domain_separator_seed;
use p3_recursion::{
    BatchOnly, CircuitChallenger, PcsRecursionBackend, Poseidon2Config,
    PreparedPcsRecursionBackend, RecursionInput, Target, TrustedChildStatementLayout,
    TrustedPcsRecursionBackend, VerificationError, VerifierCircuitResult,
};
use p3_uni_stark::StarkGenericConfig;

use crate::config::{Backend, D, D3Config, DIGEST, EF, F, PERM, RATE, WIDTH, backend};
use crate::leaf::{LeafOutputs, LeafShape, MAX_ID_BITS, check_single_source, statement_values};
use crate::mono::{ProvedLayer, prove_layer_with_statement};

/// Every subtree's statement: the leaf's 25-element layout ([`LeafOutputs`]).
pub type SubtreeOutputs = LeafOutputs;

type VerifierResult = <Backend as PcsRecursionBackend<D3Config, BatchOnly, D>>::VerifierResult;
type InputContract =
    <Backend as PreparedPcsRecursionBackend<D3Config, BatchOnly, D>>::InputContract;
type Ch = CircuitChallenger<WIDTH, RATE, Poseidon2Config>;

/// The extension degree.
const D3: usize = D;

/// What a parent's in-circuit verifier of a child slot is allocated from.
#[derive(Clone)]
enum Reference {
    /// A proof of the child circuit and its statement: they fix the in-circuit verifier's
    /// allocation shape (`p3-recursion`'s trusted contract); their values never enter a parent
    /// circuit, and the proof is verified natively first.
    Proof {
        proof: Arc<BatchStarkProof<D3Config>>,
        statement: Vec<F>,
    },
    /// The verifier alone: `p3-recursion`'s shape-only trusted path synthesizes the allocation
    /// shape from the verifier ([`crate::keys`]). The same circuit as from any proof.
    Shape,
}

/// The fixed verifying key of one child slot, with what the tree needs to know about the
/// subtree it proves.
#[derive(Clone)]
pub struct ChildKey {
    verifier: CircuitVerifier<D3Config>,
    reference: Reference,
    num_shards: usize,
    multiplicity_weight: u128,
    /// Leaves with T_input under the subtree, and whether the leftmost is one.
    input_leaves: usize,
    leftmost_with_input: bool,
    label: String,
    /// The key of a root circuit (its statement is [`RootOutputs`]); only the outer wrap
    /// ([`crate::outer_zk`]) takes one.
    root: bool,
}

impl fmt::Debug for ChildKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChildKey")
            .field("label", &self.label)
            .field("num_shards", &self.num_shards)
            .field("multiplicity_weight", &self.multiplicity_weight)
            .finish_non_exhaustive()
    }
}

impl ChildKey {
    /// The key of a leaf variant: the verifier of the leaf circuit of `shape` (from proving it,
    /// [`ProvedLayer::verifier`]), with one of its proofs and that proof's statement.
    pub fn leaf(
        shape: &LeafShape,
        verifier: CircuitVerifier<D3Config>,
        reference: Arc<BatchStarkProof<D3Config>>,
        reference_statement: Vec<F>,
    ) -> Self {
        let with_input = shape.with_input();
        Self {
            verifier,
            reference: Reference::Proof {
                proof: reference,
                statement: reference_statement,
            },
            num_shards: 1,
            multiplicity_weight: shape.multiplicity_weight(),
            input_leaves: usize::from(with_input),
            leftmost_with_input: with_input,
            label: format!("L{}", if with_input { "0" } else { "M" }),
            root: false,
        }
    }

    /// The key of a leaf variant from the verifier of the leaf circuit of `shape` alone
    /// ([`crate::mono::layer_verifier`]), with no proof ([`crate::keys`]).
    pub fn leaf_from_shape(shape: &LeafShape, verifier: CircuitVerifier<D3Config>) -> Self {
        let with_input = shape.with_input();
        Self {
            verifier,
            reference: Reference::Shape,
            num_shards: 1,
            multiplicity_weight: shape.multiplicity_weight(),
            input_leaves: usize::from(with_input),
            leftmost_with_input: with_input,
            label: format!("L{}", if with_input { "0" } else { "M" }),
            root: false,
        }
    }

    pub fn verifier(&self) -> &CircuitVerifier<D3Config> {
        &self.verifier
    }

    /// Whether this key was derived without a proof (the shape-only path).
    pub const fn is_shape_only(&self) -> bool {
        matches!(self.reference, Reference::Shape)
    }

    /// The preprocessed commitment (cap height 0: one root) that pins this circuit.
    pub fn preprocessed_root(&self) -> Option<[F; DIGEST]> {
        self.verifier
            .common_data()
            .preprocessed
            .as_ref()
            .map(|g| g.commitment.roots()[0])
    }

    /// The same verifying key and subtree class: equal preprocessed commitments (which commit to
    /// the circuit's whole program), equal relations (tables, heights, packing, non-primitive
    /// manifest, Statement layout), and equal tree metadata. How the key was derived (from a
    /// proof or from shapes) is not compared.
    pub fn same_key(&self, other: &Self) -> bool {
        self.preprocessed_root() == other.preprocessed_root()
            && self.verifier.relation() == other.verifier.relation()
            && self.num_shards == other.num_shards
            && self.multiplicity_weight == other.multiplicity_weight
            && self.input_leaves == other.input_leaves
            && self.leftmost_with_input == other.leftmost_with_input
            && self.label == other.label
            && self.root == other.root
    }

    /// Shards under the subtree this circuit proves.
    pub const fn num_shards(&self) -> usize {
        self.num_shards
    }

    /// `Σ w·h` of lrup's multiplicity bound over those shards.
    pub const fn multiplicity_weight(&self) -> u128 {
        self.multiplicity_weight
    }

    /// The subtree class, as [`crate::tree::Tree::kind`] (`L0` shard-0 leaf, `LM` other leaf).
    pub fn label(&self) -> &str {
        &self.label
    }

    /// Whether this is a root circuit's key (statement [`RootOutputs`]).
    pub const fn is_root(&self) -> bool {
        self.root
    }
}

/// One proved subtree: a layer proof (leaf or node) and its statement.
#[derive(Clone)]
pub struct Subtree {
    pub proof: Arc<BatchStarkProof<D3Config>>,
    /// [`SubtreeOutputs::to_statement`].
    pub statement: Vec<F>,
}

impl Subtree {
    pub fn outputs(&self) -> Option<SubtreeOutputs> {
        SubtreeOutputs::from_statement(&self.statement)
    }
}

/// The root's public values, in Statement order (8 base elements).
///
/// | slots | value |
/// |---|---|
/// | 0..6 | `formula_root`: shard 0's preprocessed commitment (one root; T_input and T_range), recomputed from the CNF by the outer verifier |
/// | 6 | `n`, the number of input clauses (`id_start - 1`) |
/// | 7 | `num_shards`, `K` |
///
/// The public statement of a SNARK. In `--zk` mode the same root circuit code runs over the
/// private-formula tree, and these values never leave the prover: the wrap publishes only a
/// salted commitment to `formula_root` and `n`, and `K` ([`crate::formula::ZkStatement`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RootOutputs {
    pub formula_root: [F; DIGEST],
    pub n: u32,
    pub num_shards: u32,
}

impl RootOutputs {
    pub const LEN: usize = DIGEST + 2;

    pub fn to_statement(&self) -> Vec<F> {
        let mut out = self.formula_root.to_vec();
        out.extend([F::from_u32(self.n), F::from_u32(self.num_shards)]);
        out
    }

    pub fn from_statement(values: &[F]) -> Option<Self> {
        if values.len() != Self::LEN {
            return None;
        }
        let u32_at = |at: usize| u32::try_from(values[at].as_canonical_u64()).ok();
        Some(Self {
            formula_root: values[..DIGEST].try_into().unwrap(),
            n: u32_at(DIGEST)?,
            num_shards: u32_at(DIGEST + 1)?,
        })
    }
}

/// A relation a node or the root enforces, failed (the native mirror's error; the circuit
/// rejects the same inputs at execution).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RelationError {
    /// The children carry different shared pairs.
    SharedPairMismatch,
    /// `left.id_end + 1 != right.id_start`.
    Contiguity {
        left_id_end: u32,
        right_id_start: u32,
    },
    /// A left child ends at the terminal line.
    LeftIsFinal,
    /// A right child carries T_input.
    RightHasInput,
    /// Root: the last shard is not final.
    NotFinal,
    /// Root: the first shard has no T_input.
    NoInput,
    /// Root: the terminals do not cancel.
    TerminalSumNonZero,
    /// Root: the propagated pair is not the one the cross-shard transcript draws for `K` and the
    /// binding root.
    SharedPairNotDrawn,
    /// Root: an id at or above `2^29`, or `id_start = 0`.
    IdRange,
}

impl fmt::Display for RelationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self, f)
    }
}

impl std::error::Error for RelationError {}

/// The node relations natively (module docs): the statement a node over `left` and `right`
/// outputs.
pub fn combine(
    left: &SubtreeOutputs,
    right: &SubtreeOutputs,
) -> Result<SubtreeOutputs, RelationError> {
    if left.alpha != right.alpha || left.beta != right.beta {
        return Err(RelationError::SharedPairMismatch);
    }
    if u64::from(left.id_end) + 1 != u64::from(right.id_start) {
        return Err(RelationError::Contiguity {
            left_id_end: left.id_end,
            right_id_start: right.id_start,
        });
    }
    if left.is_final {
        return Err(RelationError::LeftIsFinal);
    }
    if right.with_input {
        return Err(RelationError::RightHasInput);
    }
    Ok(SubtreeOutputs {
        binding_digest: BindingHasher::new().node(left.binding_digest, right.binding_digest),
        alpha: left.alpha,
        beta: left.beta,
        terminal_sum: left.terminal_sum + right.terminal_sum,
        id_start: left.id_start,
        id_end: right.id_end,
        is_final: right.is_final,
        with_input: left.with_input,
        preprocessed_root: left.preprocessed_root,
    })
}

/// The root checks natively (module docs): the public values of a root over `top` (the whole
/// tree's combined statement) for `num_shards` shards. `layout` is the statement's bus table
/// ([`crate::leaf::leaf_bus_layout`]).
pub fn root_outputs(
    top: &SubtreeOutputs,
    num_shards: usize,
    layout: &BusLayout,
) -> Result<RootOutputs, RelationError> {
    if !top.with_input {
        return Err(RelationError::NoInput);
    }
    if !top.is_final {
        return Err(RelationError::NotFinal);
    }
    if top.terminal_sum != EF::ZERO {
        return Err(RelationError::TerminalSumNonZero);
    }
    let bound = 1u32 << MAX_ID_BITS;
    if top.id_start == 0 || top.id_start > bound || top.id_end >= bound {
        return Err(RelationError::IdRange);
    }
    let shared = replay_shared_lookup_challenges(
        &lrup_backend_p3::make_config(),
        num_shards,
        &top.binding_digest,
        layout.clone(),
        F::ZERO,
    )
    .map_err(|_| RelationError::SharedPairNotDrawn)?;
    if shared.alpha != top.alpha || shared.beta != top.beta {
        return Err(RelationError::SharedPairNotDrawn);
    }
    Ok(RootOutputs {
        formula_root: top.preprocessed_root,
        n: top.id_start - 1,
        num_shards: u32::try_from(num_shards).map_err(|_| RelationError::IdRange)?,
    })
}

/// lrup's cross-shard multiplicity bound: `Σ w·h < p` over every AIR of every
/// shard, with `total_weight` that sum ([`ChildKey::multiplicity_weight`]).
pub fn multiplicity_bound(total_weight: u128) -> Result<(), NodeError> {
    let p = u128::from(F::ORDER_U64);
    if total_weight >= p {
        return Err(NodeError::MultiplicityBound {
            weighted_height_sum: total_weight,
        });
    }
    Ok(())
}

/// The most shards a tree of one shard-0 leaf of weight `shard0_weight` and middle leaves of
/// weight `middle_weight` can have under the bound: the largest `K` with
/// `shard0_weight + (K - 1) · middle_weight < p`. `None` if not even `K = 1` fits.
pub fn max_shards(shard0_weight: u128, middle_weight: u128) -> Option<u128> {
    let p = u128::from(F::ORDER_U64);
    if shard0_weight >= p {
        return None;
    }
    if middle_weight == 0 {
        return Some(u128::MAX);
    }
    Some(1 + (p - 1 - shard0_weight) / middle_weight)
}

/// `x == y` for any two targets, Public and Const ones included: the difference goes through an
/// ALU output before it is connected to zero, so no Public or Const row's witness is aliased
/// (module docs, "Aliasing").
pub fn assert_equal(b: &mut CircuitBuilder<EF>, x: Target, y: Target) {
    let difference = b.sub(x, y);
    // `sub` folds `x - 0` to `x` itself; `0 - difference` is always an ALU output.
    let negated = b.sub(Target::ZERO, difference);
    b.assert_zero(negated);
}

/// One subtree statement's targets, in [`SubtreeOutputs`] order.
#[derive(Clone, Debug)]
pub struct SubtreeTargets {
    pub binding_digest: [Target; DIGEST],
    pub alpha: [Target; D3],
    pub beta: [Target; D3],
    pub terminal_sum: [Target; D3],
    pub id_start: Target,
    pub id_end: Target,
    pub is_final: Target,
    pub with_input: Target,
    pub preprocessed_root: [Target; DIGEST],
}

impl SubtreeTargets {
    /// From 25 flattened Statement targets.
    pub fn from_flat(t: &[Target]) -> Option<Self> {
        if t.len() != SubtreeOutputs::LEN {
            return None;
        }
        let digest = |at: usize| -> [Target; DIGEST] { t[at..at + DIGEST].try_into().unwrap() };
        let ext = |at: usize| -> [Target; D3] { t[at..at + D3].try_into().unwrap() };
        let base = DIGEST + 3 * D3;
        Some(Self {
            binding_digest: digest(0),
            alpha: ext(DIGEST),
            beta: ext(DIGEST + D3),
            terminal_sum: ext(DIGEST + 2 * D3),
            id_start: t[base],
            id_end: t[base + 1],
            is_final: t[base + 2],
            with_input: t[base + 3],
            preprocessed_root: digest(base + 4),
        })
    }

    pub fn flat(&self) -> Vec<Target> {
        let mut out = self.binding_digest.to_vec();
        out.extend(self.alpha);
        out.extend(self.beta);
        out.extend(self.terminal_sum);
        out.extend([self.id_start, self.id_end, self.is_final, self.with_input]);
        out.extend(self.preprocessed_root);
        out
    }
}

/// `MyCompress` (`TruncatedPermutation<Poseidon2 W12, 2, 6, 12>`) in circuit: the state
/// `left ‖ right` packed into four lanes with coefficient-bound recomposition, one Poseidon2
/// row, the first six output elements unpacked the same way.
pub fn compress(
    b: &mut CircuitBuilder<EF>,
    left: &[Target; DIGEST],
    right: &[Target; DIGEST],
) -> Result<[Target; DIGEST], CircuitBuilderError> {
    let perm: PermConfig = PERM.into();
    let d = <EF as BasedVectorSpace<F>>::DIMENSION;
    assert_eq!(
        perm.width_ext() * d,
        2 * DIGEST,
        "the state is left ‖ right"
    );
    assert_eq!(perm.rate_ext() * d, DIGEST, "the output is the rate");
    let state: Vec<Target> = left.iter().chain(right).copied().collect();
    let inputs = state
        .chunks(d)
        .map(|lane| {
            b.recompose_base_coeffs_to_ext_with_coeff_lookups::<F>(lane)
                .map(Some)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let (_, out) = b.add_perm(
        perm,
        &PermCall {
            new_start: true,
            merkle_path: false,
            mmcs_bit: None,
            mmcs_bit2: None,
            inputs,
            out_ctl: vec![true; perm.rate_ext()],
            return_all_outputs: false,
        },
    )?;
    let mut digest = Vec::with_capacity(DIGEST);
    for lane in out.into_iter().take(perm.rate_ext()) {
        let lane = lane.ok_or(CircuitBuilderError::MissingOutput)?;
        digest.extend(b.decompose_ext_to_base_coeffs_with_coeff_lookups::<F>(lane)?);
    }
    Ok(digest.try_into().expect("rate_ext * D = DIGEST"))
}

/// The node relations in circuit (module docs; [`combine`] natively): the combined statement's
/// targets.
pub fn constrain_node(
    b: &mut CircuitBuilder<EF>,
    left: &SubtreeTargets,
    right: &SubtreeTargets,
) -> Result<SubtreeTargets, CircuitBuilderError> {
    for i in 0..D3 {
        assert_equal(b, left.alpha[i], right.alpha[i]);
        assert_equal(b, left.beta[i], right.beta[i]);
    }
    let one = b.define_const(EF::ONE);
    let next = b.add(left.id_end, one);
    assert_equal(b, next, right.id_start);
    assert_equal(b, left.is_final, Target::ZERO);
    assert_equal(b, right.with_input, Target::ZERO);
    let binding_digest = compress(b, &left.binding_digest, &right.binding_digest)?;
    let terminal_sum = core::array::from_fn(|i| b.add(left.terminal_sum[i], right.terminal_sum[i]));
    Ok(SubtreeTargets {
        binding_digest,
        alpha: left.alpha,
        beta: left.beta,
        terminal_sum,
        id_start: left.id_start,
        id_end: right.id_end,
        is_final: right.is_final,
        with_input: left.with_input,
        preprocessed_root: left.preprocessed_root,
    })
}

/// The root checks in circuit (module docs; [`root_outputs`] natively) over the whole tree's
/// statement `top`, for `num_shards` shards: the root outputs' targets, in [`RootOutputs`]
/// order. `layout` is the statement's bus table; `lookup_pow_bits` the inner config's lookup
/// grinding, which must be zero (the grind is not replayed).
pub fn constrain_root(
    b: &mut CircuitBuilder<EF>,
    top: &SubtreeTargets,
    num_shards: usize,
    layout: &BusLayout,
    lookup_pow_bits: usize,
) -> Result<Vec<Target>, NodeError> {
    if lookup_pow_bits != 0 {
        return Err(NodeError::Unsupported(
            "the cross-shard grind is not replayed in circuit; lookup PoW must be 0 bits",
        ));
    }
    if num_shards == 0 || num_shards as u64 >= F::ORDER_U64 {
        return Err(NodeError::Unsupported("shard count out of range"));
    }
    let one = b.define_const(EF::ONE);
    assert_equal(b, top.with_input, one);
    assert_equal(b, top.is_final, one);
    for &t in &top.terminal_sum {
        assert_equal(b, t, Target::ZERO);
    }
    b.decompose_to_bits::<F>(top.id_end, MAX_ID_BITS)?;
    let n = b.sub(top.id_start, one);
    b.decompose_to_bits::<F>(n, MAX_ID_BITS)?;

    // The cross-shard transcript (vendored p3-batch-stark `sample_shared_lookup_challenges`):
    // seed, K, the binding root, a zero-bit grind (absorbs nothing), alpha, beta.
    let separator = shared_lookup_domain_separator::<F, EF>(DIGEST, lookup_pow_bits, layout);
    let mut challenger = Ch::new(PERM);
    <Ch as RecursiveChallenger<F, EF>>::observe_seed(
        &mut challenger,
        b,
        &domain_separator_seed(&separator),
    );
    let k = b.define_const(EF::from(F::from_usize(num_shards)));
    <Ch as RecursiveChallenger<F, EF>>::observe(&mut challenger, b, k);
    <Ch as RecursiveChallenger<F, EF>>::observe_slice(&mut challenger, b, &top.binding_digest);
    for propagated in [top.alpha, top.beta] {
        let drawn = <Ch as RecursiveChallenger<F, EF>>::sample_ext(&mut challenger, b);
        let coeffs = b.decompose_ext_to_base_coeffs_with_coeff_lookups::<F>(drawn)?;
        for (c, p) in coeffs.into_iter().zip(propagated) {
            assert_equal(b, c, p);
        }
    }

    let mut out = top.preprocessed_root.to_vec();
    out.extend([n, k]);
    Ok(out)
}

/// A node's role in the tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeRole {
    /// An inner node: outputs the combined [`SubtreeOutputs`].
    Inner,
    /// The root: adds the root checks and outputs [`RootOutputs`].
    Root,
}

/// Why a node could not be built or run.
#[derive(Debug)]
pub enum NodeError {
    /// The children do not form this node's place in an RFC 6962 tree (its message).
    Shape(String),
    /// `p3-recursion` refused to build or fill the in-circuit verifier.
    Verifier(VerificationError),
    Builder(CircuitBuilderError),
    /// The built circuit writes this witness from two Const/Public rows.
    Aliased(p3_circuit::WitnessId),
    /// lrup's cross-shard multiplicity bound fails for this tree.
    MultiplicityBound {
        weighted_height_sum: u128,
    },
    Unsupported(&'static str),
    /// A child statement is malformed (not 25 elements, an id or flag out of range).
    Statement,
    /// The children's statements fail a relation (the native mirror).
    Relation(RelationError),
    /// A child proof does not verify natively against its slot's key (its message).
    Child(String),
    /// Execution (a failed relation or check is a witness conflict) (its message).
    Run(String),
    /// Proving or native verification of the node's layer proof (its message).
    Prove(String),
}

impl fmt::Display for NodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Shape(e) => write!(f, "tree shape: {e}"),
            Self::Verifier(e) => write!(f, "in-circuit verifier: {e:?}"),
            Self::Builder(e) => write!(f, "circuit builder: {e:?}"),
            Self::Aliased(w) => write!(f, "witness {w:?} is written by two Const/Public rows"),
            Self::MultiplicityBound {
                weighted_height_sum,
            } => write!(
                f,
                "cross-shard multiplicity bound: sum w*h = {weighted_height_sum} reaches p"
            ),
            Self::Unsupported(e) => write!(f, "unsupported: {e}"),
            Self::Statement => write!(f, "malformed child statement"),
            Self::Relation(e) => write!(f, "relation: {e}"),
            Self::Child(e) => write!(f, "child proof: {e}"),
            Self::Run(e) => write!(f, "execution: {e}"),
            Self::Prove(e) => write!(f, "layer proof: {e}"),
        }
    }
}

impl std::error::Error for NodeError {}

impl From<VerificationError> for NodeError {
    fn from(e: VerificationError) -> Self {
        Self::Verifier(e)
    }
}

impl From<CircuitBuilderError> for NodeError {
    fn from(e: CircuitBuilderError) -> Self {
        Self::Builder(e)
    }
}

impl From<RelationError> for NodeError {
    fn from(e: RelationError) -> Self {
        Self::Relation(e)
    }
}

struct Slot {
    key: ChildKey,
    result: VerifierResult,
    contract: InputContract,
}

/// Child proofs verified in one circuit, each against its fixed key on `p3-recursion`'s trusted
/// path (module docs, "Which circuit is each child"): shared by the node and root circuits and
/// by the outer wrap ([`crate::outer_zk`]).
pub(crate) struct TrustedSlots {
    slots: Vec<Slot>,
}

impl TrustedSlots {
    /// Allocate in `b` the verifier of each child against its key, and pin each child's
    /// preprocessed commitment to the key's. Returns the slots and each child's verified
    /// statement targets (base elements, in the child's Statement order).
    pub(crate) fn build(
        b: &mut CircuitBuilder<EF>,
        children: &[&ChildKey],
    ) -> Result<(Self, Vec<Vec<Target>>), NodeError> {
        let backend = trusted();
        for c in children {
            <Backend as PcsRecursionBackend<D3Config, BatchOnly, D>>::prepare_circuit(
                &backend,
                c.verifier.config(),
                b,
            )?;
        }
        let mut slots = Vec::with_capacity(children.len());
        for c in children {
            let (contract, result) = match &c.reference {
                Reference::Proof { proof, statement } => (
                    <Backend as TrustedPcsRecursionBackend<D3Config, BatchOnly, D>>::capture_trusted_batch_input_contract(
                        &backend,
                        &c.verifier,
                        proof,
                        statement,
                    )?,
                    <Backend as TrustedPcsRecursionBackend<D3Config, BatchOnly, D>>::build_trusted_batch_verifier_circuit(
                        &backend,
                        &c.verifier,
                        proof,
                        statement,
                        b,
                    )?,
                ),
                Reference::Shape => (
                    <Backend as TrustedPcsRecursionBackend<D3Config, BatchOnly, D>>::capture_trusted_batch_shape_contract(
                        &backend,
                        &c.verifier,
                    )?,
                    <Backend as TrustedPcsRecursionBackend<D3Config, BatchOnly, D>>::build_trusted_batch_verifier_circuit_from_shape(
                        &backend,
                        &c.verifier,
                        b,
                    )?,
                ),
            };
            slots.push(Slot {
                key: (*c).clone(),
                result,
                contract,
            });
        }
        for slot in &slots {
            <Backend as TrustedPcsRecursionBackend<D3Config, BatchOnly, D>>::constrain_trusted_preprocessing(
                &backend,
                b,
                &slot.result,
                slot.key
                    .verifier
                    .common_data()
                    .preprocessed
                    .as_ref()
                    .map(|g| &g.commitment),
            )?;
        }
        let mut statements = Vec::with_capacity(slots.len());
        for slot in &slots {
            let layout = TrustedChildStatementLayout::batch(slot.key.verifier.statement_layout());
            let targets = <Backend as TrustedPcsRecursionBackend<D3Config, BatchOnly, D>>::verified_statement_targets(
                &backend,
                &slot.result,
                &layout,
                b,
            )?;
            statements.push(targets.base_targets().to_vec());
        }
        Ok((Self { slots }, statements))
    }

    pub(crate) fn key(&self, slot: usize) -> &ChildKey {
        &self.slots[slot].key
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = &ChildKey> {
        self.slots.iter().map(|s| &s.key)
    }

    fn check_arity(&self, inputs: usize) -> Result<(), NodeError> {
        if inputs != self.slots.len() {
            return Err(NodeError::Shape(format!(
                "{inputs} children for a circuit of {}",
                self.slots.len()
            )));
        }
        Ok(())
    }

    /// Each child proof verifies natively against its slot's key and fits the slot's allocation
    /// contract.
    pub(crate) fn check(&self, inputs: &[&Subtree]) -> Result<(), NodeError> {
        self.check_arity(inputs.len())?;
        let backend = trusted();
        for (slot, input) in self.slots.iter().zip(inputs) {
            let v = &slot.key.verifier;
            v.verify(&input.proof, &input.statement)
                .map_err(|e| NodeError::Child(format!("{}: {e:?}", slot.key.label())))?;
            <Backend as TrustedPcsRecursionBackend<D3Config, BatchOnly, D>>::validate_trusted_batch_input(
                &backend,
                v,
                &slot.contract,
                &input.proof,
                &input.statement,
            )?;
        }
        Ok(())
    }

    /// Fill `circuit` with each child packed and its FRI paths restored under the given
    /// verifier, and execute. No native check (see [`Self::check`]).
    pub(crate) fn run(
        &self,
        circuit: &Circuit<EF>,
        inputs: &[(&CircuitVerifier<D3Config>, &Subtree)],
    ) -> Result<Traces<EF>, NodeError> {
        self.run_with_private(circuit, inputs, &[])
    }

    /// [`Self::run`] for a circuit that allocates `extra_private` more private inputs after the
    /// children's verifiers (the `--zk` wrap's commitment salt); they are set after the
    /// children's.
    pub(crate) fn run_with_private(
        &self,
        circuit: &Circuit<EF>,
        inputs: &[(&CircuitVerifier<D3Config>, &Subtree)],
        extra_private: &[EF],
    ) -> Result<Traces<EF>, NodeError> {
        self.check_arity(inputs.len())?;
        let backend = trusted();
        let mut public = Vec::new();
        let mut private = Vec::new();
        for (slot, (verifier, input)) in self.slots.iter().zip(inputs) {
            let table_public_inputs = verifier
                .table_public_values(&input.statement)
                .map_err(|e| NodeError::Child(e.to_string()))?;
            let prev: RecursionInput<'_, D3Config, BatchOnly> = RecursionInput::BatchStark {
                proof: &input.proof,
                common_data: verifier.common_data(),
                table_public_inputs,
            };
            public.extend(<VerifierResult as VerifierCircuitResult<
                D3Config,
                BatchOnly,
            >>::pack_public_inputs(&slot.result, &prev)?);
            private.extend(<VerifierResult as VerifierCircuitResult<
                D3Config,
                BatchOnly,
            >>::pack_private_inputs(&slot.result, &prev)?);
        }
        private.extend_from_slice(extra_private);
        let mut runner = circuit.runner();
        runner
            .set_public_inputs(&public)
            .map_err(|e| NodeError::Run(format!("{e:?}")))?;
        runner
            .set_private_inputs(&private)
            .map_err(|e| NodeError::Run(format!("{e:?}")))?;
        for (slot, (verifier, input)) in self.slots.iter().zip(inputs) {
            <Backend as TrustedPcsRecursionBackend<D3Config, BatchOnly, D>>::set_private_data_for_trusted_batch(
                &backend,
                verifier,
                &input.proof,
                &input.statement,
                &mut runner,
                <VerifierResult as VerifierCircuitResult<D3Config, BatchOnly>>::op_ids(&slot.result),
            )?;
        }
        runner.run().map_err(|e| NodeError::Run(format!("{e:?}")))
    }
}

/// A built node or root circuit (module docs).
pub struct NodeCircuit {
    pub circuit: Circuit<EF>,
    slots: TrustedSlots,
    role: NodeRole,
    num_shards: usize,
    layout: BusLayout,
}

fn trusted() -> Backend {
    backend()
}

impl NodeCircuit {
    /// Build the node over `children` (two, or one for the root of a single shard), each
    /// verified against its fixed key. Refuses children that are not this node's place in an
    /// RFC 6962 tree, and a root whose tree fails the multiplicity bound.
    pub fn build(children: &[&ChildKey], role: NodeRole) -> Result<Self, NodeError> {
        let num_shards: usize = children.iter().map(|c| c.num_shards).sum();
        let input_leaves: usize = children.iter().map(|c| c.input_leaves).sum();
        let weight: u128 = children.iter().map(|c| c.multiplicity_weight).sum();
        if children.iter().any(|c| c.root) {
            return Err(NodeError::Shape("a root circuit is not a subtree".into()));
        }
        match (children, role) {
            ([left, right], _) => {
                let k = split_point(num_shards);
                if left.num_shards != k {
                    return Err(NodeError::Shape(format!(
                        "{} shards split {} + {}, RFC 6962 splits {k} + {}",
                        num_shards,
                        left.num_shards,
                        right.num_shards,
                        num_shards - k
                    )));
                }
                if right.input_leaves != 0 {
                    return Err(NodeError::Shape(
                        "a right subtree has a T_input leaf".into(),
                    ));
                }
            }
            ([_], NodeRole::Root) => {}
            _ => return Err(NodeError::Shape("a node has two children".into())),
        }
        if role == NodeRole::Root {
            if input_leaves != 1 || !children[0].leftmost_with_input {
                return Err(NodeError::Shape(
                    "the tree's T_input leaf must be its first and only".into(),
                ));
            }
            multiplicity_bound(weight)?;
        }
        let layout = crate::leaf::leaf_bus_layout();
        let lookup_pow_bits = D3Config::lrup_inner().lookup_proof_of_work_bits();

        let mut b = CircuitBuilder::<EF>::new();
        let (slots, child_statements) = TrustedSlots::build(&mut b, children)?;
        let statements = child_statements
            .iter()
            .map(|t| SubtreeTargets::from_flat(t).ok_or(NodeError::Statement))
            .collect::<Result<Vec<_>, _>>()?;

        let top = match statements.as_slice() {
            [left, right] => constrain_node(&mut b, left, right)?,
            [only] => only.clone(),
            _ => unreachable!("one or two children"),
        };
        let outputs = match role {
            NodeRole::Inner => top.flat(),
            NodeRole::Root => constrain_root(&mut b, &top, num_shards, &layout, lookup_pow_bits)?,
        };
        let exports: Vec<StatementExport> =
            outputs.into_iter().map(StatementExport::Base).collect();
        b.set_statement_exports::<F>(&exports)?;
        let circuit = b.build()?;
        check_single_source(&circuit).map_err(NodeError::Aliased)?;
        Ok(Self {
            circuit,
            slots,
            role,
            num_shards,
            layout,
        })
    }

    pub const fn role(&self) -> NodeRole {
        self.role
    }

    /// Shards under this node.
    pub const fn num_shards(&self) -> usize {
        self.num_shards
    }

    /// The label of this node's subtree class (`N(<left>,<right>)`, `R(...)` for the root).
    pub fn label(&self) -> String {
        let children: Vec<&str> = self.slots.keys().map(ChildKey::label).collect();
        match self.role {
            NodeRole::Inner => format!("N({})", children.join(",")),
            NodeRole::Root => format!("R({})", children.join(",")),
        }
    }

    fn check_arity(&self, inputs: &[&Subtree]) -> Result<(), NodeError> {
        self.slots.check_arity(inputs.len())
    }

    /// The statement this node outputs over `inputs` (the native mirror of its relations), or
    /// the relation they fail.
    pub fn expected_statement(&self, inputs: &[&Subtree]) -> Result<Vec<F>, NodeError> {
        self.check_arity(inputs)?;
        let outputs: Vec<SubtreeOutputs> = inputs
            .iter()
            .map(|s| s.outputs().ok_or(NodeError::Statement))
            .collect::<Result<_, _>>()?;
        let top = match outputs.as_slice() {
            [left, right] => combine(left, right)?,
            [only] => only.clone(),
            _ => unreachable!("arity checked"),
        };
        Ok(match self.role {
            NodeRole::Inner => top.to_statement(),
            NodeRole::Root => root_outputs(&top, self.num_shards, &self.layout)?.to_statement(),
        })
    }

    /// Check `inputs` against the slots (each child proof verifies natively against its slot's
    /// key and fits its allocation contract), then execute.
    pub fn run(&self, inputs: &[&Subtree]) -> Result<Traces<EF>, NodeError> {
        self.slots.check(inputs)?;
        let authorities: Vec<(&CircuitVerifier<D3Config>, &Subtree)> = self
            .slots
            .keys()
            .zip(inputs)
            .map(|(k, i)| (&k.verifier, *i))
            .collect();
        self.run_with_authorities(&authorities)
    }

    /// Fill and execute with each child packed and its FRI paths restored under the given
    /// verifier, skipping every native check of [`Self::run`]: for negative tests of what the
    /// circuit itself rejects (a malicious prover controls every packed value).
    #[doc(hidden)]
    pub fn run_with_authorities(
        &self,
        inputs: &[(&CircuitVerifier<D3Config>, &Subtree)],
    ) -> Result<Traces<EF>, NodeError> {
        self.slots.run(&self.circuit, inputs)
    }

    /// Run on `inputs`, check the outputs against the native mirror, and prove the layer under
    /// `config`; the proof is verified natively against its statement.
    pub fn prove(
        &self,
        config: &D3Config,
        inputs: &[&Subtree],
    ) -> Result<ProvedSubtree, NodeError> {
        let expected = self.expected_statement(inputs)?;
        let traces = self.run(inputs)?;
        if statement_values(&traces).as_deref() != Some(expected.as_slice()) {
            return Err(NodeError::Run(
                "the circuit's outputs differ from the native mirror".into(),
            ));
        }
        let layer = prove_layer_with_statement(config, &self.circuit, &traces, &expected)
            .map_err(NodeError::Prove)?;
        Ok(ProvedSubtree::new(layer, expected))
    }

    /// The key of this node's circuit, for its parent (an inner node's) or for the outer wrap
    /// (the root's, [`crate::outer_zk::WrapCircuit`]): the layer verifier and one proof from
    /// [`Self::prove`].
    pub fn key(&self, proved: &ProvedSubtree) -> ChildKey {
        self.make_key(
            proved.verifier.clone(),
            Reference::Proof {
                proof: Arc::clone(&proved.subtree.proof),
                statement: proved.subtree.statement.clone(),
            },
        )
    }

    /// The key of this node's circuit from its verifier alone ([`crate::mono::layer_verifier`]
    /// of [`Self::circuit`]), with no proof ([`crate::keys`]). Equal to [`Self::key`] of any of
    /// its proofs ([`ChildKey::same_key`]).
    pub fn key_from_verifier(&self, verifier: CircuitVerifier<D3Config>) -> ChildKey {
        self.make_key(verifier, Reference::Shape)
    }

    fn make_key(&self, verifier: CircuitVerifier<D3Config>, reference: Reference) -> ChildKey {
        ChildKey {
            verifier,
            reference,
            num_shards: self.num_shards,
            multiplicity_weight: self.slots.keys().map(|k| k.multiplicity_weight).sum(),
            input_leaves: self.slots.keys().map(|k| k.input_leaves).sum(),
            leftmost_with_input: self.slots.key(0).leftmost_with_input,
            label: self.label(),
            root: self.role == NodeRole::Root,
        }
    }
}

/// A proved leaf or node: its subtree (proof and statement), its circuit's verifier, and the
/// time each stage took.
pub struct ProvedSubtree {
    pub subtree: Subtree,
    pub verifier: CircuitVerifier<D3Config>,
    pub prepare: Duration,
    pub prove: Duration,
    pub verify: Duration,
}

impl ProvedSubtree {
    /// From a layer proved against `statement` ([`prove_layer_with_statement`]).
    pub fn new(layer: ProvedLayer, statement: Vec<F>) -> Self {
        let ProvedLayer {
            proof,
            verifier,
            prepare,
            prove,
            verify,
        } = layer;
        Self {
            subtree: Subtree {
                proof: Arc::new(proof),
                statement,
            },
            verifier,
            prepare,
            prove,
            verify,
        }
    }
}
