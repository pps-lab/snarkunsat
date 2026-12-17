//! The proof-free key tower: every verifying key of the aggregation tree, and of
//! the outer wrap, from public data alone.
//!
//! # Inputs
//!
//! - the tree header ([`TowerHeader`]), which travels in the proof file and is **untrusted**: the
//!   shard count `K` and, per leaf variant, the degree bits of the three line-indexed tables
//!   (T_derived, T_hint, T_conflict; [`LineDegreeBits`]). Shard 0's variant carries T_input; every
//!   other shard has the middle variant, absent when `K = 1`;
//! - T_input's degree bits, which the **formula** fixes: in the public (SNARK) mode the caller
//!   computes them from the CNF ([`formula_input_degree_bits`], as lrup's verifier recomputes
//!   T_input at its minimum height), never from the header; in the private (`--zk`) mode they are
//!   a field of the [`ZkHeader`] (below). T_range is fixed at 2^`RANGE_BITS` rows;
//! - the recursion-layer config.
//!
//! # Derivation (no proof anywhere)
//!
//! 1. Each leaf variant's [`LeafShape`] from its degree bits ([`LeafShape::from_degree_bits`]: lrup's
//!    AIRs and inner config, realised by `p3-recursion`'s zero-valued shape reference), its
//!    [`LeafCircuit`], and its verifying key ([`crate::mono::layer_verifier`]: the preprocessing
//!    commitment is deterministic for the non-hiding layer config).
//! 2. Every node class bottom-up, then the root. A node's circuit pins its children's keys
//!    through `p3-recursion`'s shape-only trusted path (the child's in-circuit verifier is
//!    allocated from the child's verifying key alone), so it is the same circuit the
//!    proof-referenced path builds (`tests/keys.rs`, and the fork's own test).
//! 3. Optionally the wrap's key ([`KeyTower::wrap_verifier`], [`WrapVerifier::recompute`]).
//!
//! The streaming prover and the native verifier both call [`KeyTower::derive`], so
//! their keys agree by construction.
//!
//! # What an untrusted header can choose
//!
//! Only `K` and the line-indexed tables' degree bits enter a circuit (as constants of the leaf
//! and node circuits). They are validated before any circuit is built, exactly as lrup validates
//! them: every degree bit within the inner PCS's height bounds (lrup's `check_degree_bits`;
//! the per-variant table count is fixed by [`LineDegreeBits`]); `K >= 1`, the middle variant
//! present iff `K > 1`; and lrup's cross-shard LogUp multiplicity bound over the whole tree
//! ([`multiplicity_bound`], also enforced when the root is built). A header can only pick which
//! well-formed tree is verified, and the root key it yields is then bound to the proof by the
//! root's (or wrap's) verification. T_input's height is not a header field: the verifier takes
//! it from the CNF ([`formula_input_degree_bits`]), the height at which it also recomputes the
//! formula commitment, so the shard-0 leaf's T_input domain and the commitment checked
//! against the root's public `formula_root` are the formula's. Nothing else in the header reaches
//! a circuit; the formula commitment, `n` and every id are witness values checked against the
//! root's public values.
//!
//! # Private formula mode (`--zk`)
//!
//! [`KeyTower::derive_in`] with [`FormulaMode::Private`] builds shard 0's leaf from lrup's
//! private statement (`private_statement_airs`: the clause-less `PrivateInputAir` and
//! `PrivateRangeAir`, [`LeafShape::from_degree_bits_in`]); every other leaf variant, the node
//! classes and the root are built by the same code as in the public mode, so their keys differ
//! only because shard 0's leaf key does (it is a constant of every ancestor). The verifier has no
//! CNF, so T_input's degree bits are an untrusted header field ([`ZkHeader`], ZK files only),
//! validated against the inner PCS's height bounds like every other degree bit. What they reveal
//! (the power-of-two bucket of the formula's literal count) is listed in [`crate::outer_zk`].
//! A private tower's root key never equals a public one's for the same header: shard 0's leaf
//! circuits verify different AIRs.
//!
//! # Cost
//!
//! One leaf circuit per variant, one node circuit per subtree class (`O(log K)`: classes are
//! memoized on (whether the subtree holds shard 0, its size), so no `K`-sized structure is
//! allocated), each prepared once to commit its preprocessing. See `tests/keys.rs` for
//! measurements.

use std::collections::HashMap;
use std::fmt;

use lrup_air::range::RANGE_BITS;
use lrup_backend_p3::PaddedInputAir;
use lrup_backend_p3::binding_tree::split_point;
use lrup_core::VerifierInput;

use crate::FormulaMode;
use crate::config::D3Config;
use crate::leaf::{LeafCircuit, LeafError, LeafShape, ShapeError};
use crate::mono::layer_verifier;
use crate::node::{ChildKey, NodeCircuit, NodeError, NodeRole, multiplicity_bound};
use crate::outer_zk::{OuterZkConfig, WrapError, WrapVerifier};

/// The degree bits of one leaf variant's line-indexed tables, in batch order: what the proof
/// header carries per variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LineDegreeBits {
    pub derived: usize,
    pub hint: usize,
    pub conflict: usize,
}

impl LineDegreeBits {
    /// From a header's list for one variant; refuses any count but three.
    pub fn from_slice(bits: &[usize]) -> Result<Self, KeyError> {
        match *bits {
            [derived, hint, conflict] => Ok(Self {
                derived,
                hint,
                conflict,
            }),
            _ => Err(KeyError::Header(format!(
                "a variant has {} line-indexed degree bits, not 3",
                bits.len()
            ))),
        }
    }

    /// The line-indexed degree bits of `shape` (to build a header from proofs, in tests and in
    /// the prover).
    pub fn of_shape(shape: &LeafShape) -> Self {
        let b = shape.degree_bits();
        let line = &b[usize::from(shape.with_input())..b.len() - 1];
        Self::from_slice(line).expect("a leaf shape has three line-indexed tables")
    }

    /// The variant's full degree bits, batch order ([input,] derived, hint, conflict, range).
    fn with(self, input_degree_bits: Option<usize>) -> Vec<usize> {
        input_degree_bits
            .into_iter()
            .chain([self.derived, self.hint, self.conflict, RANGE_BITS])
            .collect()
    }
}

/// The tree data a proof header carries (untrusted; module docs).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TowerHeader {
    pub num_shards: usize,
    pub shard0: LineDegreeBits,
    /// The variant of every shard but the first; `None` exactly when `num_shards == 1`.
    pub middle: Option<LineDegreeBits>,
}

impl TowerHeader {
    fn check(&self) -> Result<(), KeyError> {
        if self.num_shards == 0 {
            return Err(KeyError::Header("zero shards".into()));
        }
        if self.middle.is_some() != (self.num_shards > 1) {
            return Err(KeyError::Header(format!(
                "{} shards with{} a middle variant",
                self.num_shards,
                if self.middle.is_some() { "" } else { "out" }
            )));
        }
        Ok(())
    }
}

/// The largest private T_input degree bits any shard proof can have: the inner PCS's two-adic
/// domains end at `2^TWO_ADICITY` (Goldilocks: 2^32), and shard 0's trace is committed (and its
/// quotient evaluated) on a domain `2^log_blowup` times taller (`FriParams::LRUP_INNER`: 2^1), so
/// `TWO_ADICITY - log_blowup` = 31. Not a formula-size cap: no proof exists above it, and the
/// verifier's cost does not depend on T_input's height (the private shard-0 leaf's shape is
/// derived without materialising any table of that height, `crate::leaf`). A ZK header declaring
/// more is refused before any circuit is built.
pub const MAX_INPUT_DEGREE_BITS: usize =
    <crate::config::F as p3_field::TwoAdicField>::TWO_ADICITY
        - crate::config::FriParams::LRUP_INNER.log_blowup;

/// The header of a ZK (private-formula) proof file: the tree header and T_input's degree bits,
/// which in this mode only the prover can compute from the formula (module docs). Untrusted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkHeader {
    pub tower: TowerHeader,
    /// T_input's degree bits: `log2` of the private T_input's height
    /// ([`private_input_degree_bits`]).
    pub input_degree_bits: usize,
}

/// T_input's degree bits of a private-formula proof of `clauses` (ids `1..=n`): `log2` of
/// `lrup_shard::private_input_height(literals, input_cap)` (the literal rows plus one reserved
/// pad row, to a power of two, raised to the optional cap). Refuses a formula the private T_input
/// cannot hold (no clause, an empty clause, a zero literal; any nonzero `i32` literal is valid)
/// and a cap that is not a power of two at least that height.
pub fn private_input_degree_bits(
    clauses: &[Vec<i32>],
    input_cap: Option<usize>,
) -> Result<usize, lrup_backend_p3::PrivateInputError> {
    let rows = lrup_air::input_private::validate_clauses(clauses)?;
    let height = lrup_air::input_private::private_input_height(rows, input_cap)?;
    Ok(height.trailing_zeros() as usize)
}

/// Refuse private-mode T_input degree bits above [`MAX_INPUT_DEGREE_BITS`] (no shard proof can
/// have them).
pub fn check_input_degree_bits(bits: usize) -> Result<(), KeyError> {
    if bits > MAX_INPUT_DEGREE_BITS {
        return Err(KeyError::Header(format!(
            "T_input of 2^{bits} rows: above 2^{MAX_INPUT_DEGREE_BITS}, the largest trace the \
             inner PCS's domains hold at its blowup"
        )));
    }
    Ok(())
}

/// T_input's degree bits as `input`'s formula fixes them: lrup's `preprocessed_log_height` of
/// T_input at its minimum height (the height lrup's verifier recomputes the formula commitment
/// at). The native outer verifier computes this from the CNF it was given and recomputes
/// the formula commitment at the same height.
pub fn formula_input_degree_bits(input: &VerifierInput) -> usize {
    let input_id_start = input.id_start as usize - input.clauses.len();
    let air = lrup_air::input::InputAir {
        id_start: input_id_start,
        clauses: input.clauses.clone(),
    };
    PaddedInputAir::new(air).height().trailing_zeros() as usize
}

/// Why a tower could not be derived.
#[derive(Debug)]
pub enum KeyError {
    /// The header is malformed (its message).
    Header(String),
    /// A variant's degree bits are refused.
    Shape(ShapeError),
    Leaf(LeafError),
    Node(NodeError),
    /// Preparing a layer for its verifying key (its message).
    Layer(String),
}

impl fmt::Display for KeyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Header(e) => write!(f, "header: {e}"),
            Self::Shape(e) => write!(f, "leaf shape: {e}"),
            Self::Leaf(e) => write!(f, "leaf circuit: {e}"),
            Self::Node(e) => write!(f, "node circuit: {e}"),
            Self::Layer(e) => write!(f, "layer key: {e}"),
        }
    }
}

impl std::error::Error for KeyError {}

impl From<ShapeError> for KeyError {
    fn from(e: ShapeError) -> Self {
        Self::Shape(e)
    }
}

impl From<LeafError> for KeyError {
    fn from(e: LeafError) -> Self {
        Self::Leaf(e)
    }
}

impl From<NodeError> for KeyError {
    fn from(e: NodeError) -> Self {
        Self::Node(e)
    }
}

/// Whether the tower keeps its circuits (the prover needs them; a verifier needs only keys).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Retain {
    KeysOnly,
    Circuits,
}

/// One leaf variant: its shape, its circuit (if retained) and its key.
pub struct LeafVariant {
    pub shape: LeafShape,
    pub circuit: Option<LeafCircuit>,
    pub key: ChildKey,
}

/// One subtree class (or the root): the subtree it covers, its circuit (if retained) and key.
pub struct NodeClass {
    /// Whether the subtree's leftmost shard is shard 0.
    pub first: bool,
    /// Shards under the subtree.
    pub len: usize,
    pub circuit: Option<NodeCircuit>,
    pub key: ChildKey,
}

/// Every verifying key of one tree (module docs).
pub struct KeyTower {
    header: TowerHeader,
    formula: FormulaMode,
    input_degree_bits: usize,
    shard0: LeafVariant,
    middle: Option<LeafVariant>,
    /// Inner node classes, bottom-up (children before parents).
    nodes: Vec<NodeClass>,
    by_class: HashMap<(bool, usize), usize>,
    root: NodeClass,
}

impl KeyTower {
    /// Derive the tower for `header` and the formula's T_input degree bits
    /// ([`formula_input_degree_bits`]), with recursion layers under `layer` (module docs).
    pub fn derive(
        header: &TowerHeader,
        input_degree_bits: usize,
        layer: &D3Config,
        retain: Retain,
    ) -> Result<Self, KeyError> {
        Self::derive_in(
            FormulaMode::Public,
            header,
            input_degree_bits,
            layer,
            retain,
        )
    }

    /// [`Self::derive`] in formula mode `formula` (module docs, "Private formula mode"): only
    /// shard 0's leaf variant depends on it. In the private mode `input_degree_bits` is the ZK
    /// header's ([`ZkHeader::input_degree_bits`]).
    pub fn derive_in(
        formula: FormulaMode,
        header: &TowerHeader,
        input_degree_bits: usize,
        layer: &D3Config,
        retain: Retain,
    ) -> Result<Self, KeyError> {
        header.check()?;
        if formula.is_private() {
            check_input_degree_bits(input_degree_bits)?;
        }
        // Every degree bit is validated before any circuit or allocation reads it.
        let shard0_shape = LeafShape::from_degree_bits_in(
            formula,
            true,
            &header.shard0.with(Some(input_degree_bits)),
        )?;
        let middle_shape = header
            .middle
            .map(|m| LeafShape::from_degree_bits(false, &m.with(None)))
            .transpose()?;
        // lrup's cross-shard multiplicity bound, before building anything K-dependent.
        let w0 = shard0_shape.multiplicity_weight();
        let wm = middle_shape
            .as_ref()
            .map_or(0, LeafShape::multiplicity_weight);
        // `w0 + (K - 1) * wm`, saturating: a sum at or above p is refused either way.
        let total = (header.num_shards as u128 - 1)
            .checked_mul(wm)
            .and_then(|t| t.checked_add(w0))
            .unwrap_or(u128::MAX);
        multiplicity_bound(total)?;

        let inner = D3Config::lrup_inner();
        let variant = |shape: LeafShape| -> Result<LeafVariant, KeyError> {
            let circuit = LeafCircuit::build(&inner, &shape)?;
            let verifier = layer_verifier(layer, &circuit.circuit).map_err(KeyError::Layer)?;
            let key = ChildKey::leaf_from_shape(&shape, verifier);
            Ok(LeafVariant {
                shape,
                circuit: (retain == Retain::Circuits).then_some(circuit),
                key,
            })
        };
        let shard0 = variant(shard0_shape)?;
        let middle = middle_shape.map(variant).transpose()?;

        let mut builder = Builder {
            layer,
            retain,
            shard0: &shard0.key,
            middle: middle.as_ref().map(|m| &m.key),
            nodes: Vec::new(),
            by_class: HashMap::new(),
        };
        let k = header.num_shards;
        let root = if k == 1 {
            builder.make(true, 1, &[&shard0.key], NodeRole::Root)?
        } else {
            let split = split_point(k);
            let left = builder.class(true, split)?;
            let right = builder.class(false, k - split)?;
            builder.make(true, k, &[&left, &right], NodeRole::Root)?
        };
        let Builder {
            nodes, by_class, ..
        } = builder;
        Ok(Self {
            header: *header,
            formula,
            input_degree_bits,
            shard0,
            middle,
            nodes,
            by_class,
            root,
        })
    }

    pub const fn header(&self) -> &TowerHeader {
        &self.header
    }

    /// T_input's degree bits the tower was derived for (the formula's).
    pub const fn input_degree_bits(&self) -> usize {
        self.input_degree_bits
    }

    /// The formula mode the tower was derived in (shard 0's leaf variant).
    pub const fn formula(&self) -> FormulaMode {
        self.formula
    }

    /// Shard `i`'s leaf variant.
    pub fn leaf(&self, shard: usize) -> &LeafVariant {
        match (shard, &self.middle) {
            (0, _) | (_, None) => &self.shard0,
            (_, Some(m)) => m,
        }
    }

    /// The class of the inner subtree over shards `start..start + len` (not the root), if the
    /// tree has one: every subtree of the tree's RFC 6962 shape does.
    pub fn node(&self, start: usize, len: usize) -> Option<&NodeClass> {
        self.by_class
            .get(&(start == 0, len))
            .map(|&at| &self.nodes[at])
    }

    /// The inner node classes, bottom-up.
    pub fn nodes(&self) -> &[NodeClass] {
        &self.nodes
    }

    pub const fn root(&self) -> &NodeClass {
        &self.root
    }

    /// The root's verifying key.
    pub const fn root_key(&self) -> &ChildKey {
        &self.root.key
    }

    /// The outer wrap's verifying key (`--zk`), from the root key ([`WrapVerifier::recompute`]).
    pub fn wrap_verifier(&self, config: &OuterZkConfig) -> Result<WrapVerifier, WrapError> {
        WrapVerifier::recompute(&self.root.key, config)
    }
}

/// Builds node classes bottom-up, memoized on (holds shard 0, size): that pair determines a
/// subtree's shape and leaf variants (every left subtree is perfect; the RFC 6962 split depends
/// on the size alone), so it is the class [`crate::tree::Tree::kind`] names.
struct Builder<'a> {
    layer: &'a D3Config,
    retain: Retain,
    shard0: &'a ChildKey,
    middle: Option<&'a ChildKey>,
    nodes: Vec<NodeClass>,
    by_class: HashMap<(bool, usize), usize>,
}

impl Builder<'_> {
    /// The key of the subtree class (`first`, `len`), building it (and its children) if new.
    fn class(&mut self, first: bool, len: usize) -> Result<ChildKey, KeyError> {
        if len == 1 {
            return if first {
                Ok(self.shard0.clone())
            } else {
                self.middle
                    .cloned()
                    .ok_or_else(|| KeyError::Header("a middle shard without its variant".into()))
            };
        }
        if let Some(&at) = self.by_class.get(&(first, len)) {
            return Ok(self.nodes[at].key.clone());
        }
        let split = split_point(len);
        let left = self.class(first, split)?;
        let right = self.class(false, len - split)?;
        let class = self.make(first, len, &[&left, &right], NodeRole::Inner)?;
        let key = class.key.clone();
        self.by_class.insert((first, len), self.nodes.len());
        self.nodes.push(class);
        Ok(key)
    }

    fn make(
        &self,
        first: bool,
        len: usize,
        children: &[&ChildKey],
        role: NodeRole,
    ) -> Result<NodeClass, KeyError> {
        let circuit = NodeCircuit::build(children, role)?;
        let verifier = layer_verifier(self.layer, &circuit.circuit).map_err(KeyError::Layer)?;
        let key = circuit.key_from_verifier(verifier);
        Ok(NodeClass {
            first,
            len,
            circuit: (self.retain == Retain::Circuits).then_some(circuit),
            key,
        })
    }
}
