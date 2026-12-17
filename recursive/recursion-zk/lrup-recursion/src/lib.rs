//! lrup-recursion: one succinct proof that a sharded starkunsat certificate verifies.
//!
//! Modules:
//! - [`config`]: the inner config (lrup's `MyConfig`, wrapped in the [`config::D3Config`]
//!   newtype so `p3-recursion`'s traits can be implemented), the recursion-layer config and its
//!   FRI parameters, and the proof conversions;
//! - [`fixtures`]: loaders for the hole7 fixture certificates;
//! - [`statement`]: a monolithic certificate's AIRs and public values;
//! - [`mono`]: in-circuit verification of a monolithic batch proof, and proving a verifier
//!   circuit as a recursion layer;
//! - [`golden`]: golden transcript vectors recorded from the native verifier;
//! - [`shard`]: in-circuit verification of one shard proof in shard mode;
//! - [`leaf`]: the per-shard leaf circuit at a fixed shape, with its statement checks and public
//!   outputs;
//! - [`tree`]: the aggregation tree's RFC 6962 shape;
//! - [`node`]: the aggregation node and root circuits, their relations and the root's public
//!   values;
//! - [`keys`]: the proof-free key tower: every verifying key of a tree (and of the outer wrap)
//!   from `K`, the leaf variants' degree bits and the formula's T_input height;
//! - [`ledger`]: the per-layer soundness ledger;
//! - [`proof_file`]: the versioned, mode-tagged output proof file;
//! - [`verify`]: the native outer verifier: CNF → formula commitment, keys from the header,
//!   the proof against the root's or the wrap's key;
//! - [`outer_zk`]: the `--zk` output, one hiding proof wrapping the root proof: its config, the
//!   wrap circuit, its deterministic verifying key, and what `--zk` leaks;
//! - [`formula`]: the `--zk` statement ([`formula::ZkStatement`]: a salted hiding commitment to
//!   the formula, and `K`), the commitment hash (native and in circuit), the secret opening file
//!   and the check of a CNF against it;
//! - [`pipeline`]: the streaming end-to-end prover, refutation to output proof;
//! - [`budget`]: its per-worker memory budget and plan report;
//! - [`checkpoint`]: its checkpoints, to resume a long run.

pub mod budget;
pub mod checkpoint;
pub mod config;
pub mod fixtures;
pub mod formula;
pub mod golden;
pub mod keys;
pub mod leaf;
pub mod ledger;
pub mod mono;
pub mod node;
pub mod outer_zk;
pub mod pipeline;
pub mod proof_file;
pub mod shard;
pub mod statement;
pub mod tree;
pub mod verify;

/// What the pipeline outputs, shared by the pipeline, the
/// verifier and the CLI.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum OutputMode {
    /// The aggregation root's proof: succinct and sound, not hiding.
    #[default]
    Snark,
    /// The root proof wrapped in one final hiding proof (`--zk`).
    Zk,
}

impl OutputMode {
    /// The mode for the CLI's `--zk` flag.
    pub const fn from_zk_flag(zk: bool) -> Self {
        if zk { Self::Zk } else { Self::Snark }
    }

    pub const fn is_zk(self) -> bool {
        matches!(self, Self::Zk)
    }

    /// The formula mode this output mode proves in: SNARK proofs carry a public formula (the
    /// verifier recomputes shard 0's commitment from the CNF), `--zk` proofs a private one
    /// (shard 0's T_input proves its own well-formedness, and only a salted commitment to the
    /// formula is published).
    pub const fn formula_mode(self) -> FormulaMode {
        match self {
            Self::Snark => FormulaMode::Public,
            Self::Zk => FormulaMode::Private,
        }
    }
}

/// How shard 0's formula enters the statement. Only shard 0 (the one shard with T_input)
/// differs between the two; every other shard, node and the root circuit code are the same.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum FormulaMode {
    /// lrup's public T_input (`InputAir`, no local constraints, ids `input_id_start..`) and
    /// T_range: sound because the verifier recomputes shard 0's preprocessed commitment from the
    /// CNF. The SNARK mode.
    #[default]
    Public,
    /// lrup's private-formula T_input (`PrivateInputAir`: a skeleton constrained to be a
    /// well-formed CNF with ids `1..=n`, one public value `n`) and `PrivateRangeAir`. Nobody
    /// recomputes the commitment, so both tables constrain themselves. The `--zk` mode.
    Private,
}

impl FormulaMode {
    pub const fn is_private(self) -> bool {
        matches!(self, Self::Private)
    }
}
