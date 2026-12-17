//! The outer zero-knowledge wrap (`--zk` only).
//!
//! With `--zk` the output is one **hiding** batch-STARK proof of a circuit that verifies the
//! aggregation root's (non-hiding) proof and exports only [`ZkStatement`]: a salted commitment to
//! the root's formula root and `n` ([`crate::formula`]), and `K`. The root's own public values
//! ([`RootOutputs`]: formula root ‖ `n` ‖ `K`) stay inside the wrap. The leaves, nodes and root stay
//! non-hiding: they are private witness data of the wrap and must never leave the prover. In `--zk` mode the whole tree is proved in the private formula mode
//! ([`crate::FormulaMode::Private`]): shard 0's T_input proves its own well-formedness, so nobody
//! needs the formula to verify.
//!
//! # The config: [`OuterZkConfig`]
//!
//! The Plonky3-recursion fork's salted hiding config at D3 / W12 (`goldilocks_d3_w12_zk`): `HidingFriPcs` over salted Merkle trees (`MerkleTreeHidingMmcs`, 4 salt elements per
//! leaf) for both the input and the FRI commit-phase commitments, random codewords, trace,
//! quotient-chunk and randomization-polynomial masks, and the LogUp terminals masked by lrup's
//! vendored p3-batch-stark (`terminal_mask.rs`). Every salt and mask stream is seeded from the
//! operating system's generator ([`rand::rngs::SysRng`]) when the prover is prepared; there is no
//! seeded proving constructor. Parameters ([`OuterZkConfig::PRODUCTION`], the fork's
//! `GoldilocksD3W12ZkParams::outer_wrap()`): log blowup 3, 143 queries, 22-bit query PoW, folding
//! arity up to 8, final polynomial constant, 3 random codewords, cap height 0, no commit, batch,
//! lookup or out-of-domain grinding.
//!
//! **Rate after hiding: unchanged at 1/8** (checked in p3-fri 0.9.0-rc.2 `hiding_pcs.rs`). Every
//! private codeword is committed at the configured blowup over its *randomized* degree:
//! - a trace of height `N` is interleaved with `N` random rows (`commit`: `with_random_cols`, then
//!   reshaped to height `2N`), a polynomial of degree `< 2N`, extended to `2N · 8` points;
//! - each quotient chunk of height `h` gets `v_H · t` with `t` random of degree `< h`
//!   (`get_quotient_ldes`), degree `< 2h`, extended to `2h · 8` points;
//! - the randomization polynomial is random on the doubled trace domain, extended by 8;
//! - the 3 random codewords are extra columns of those same matrices.
//!
//! So every committed codeword has rate `rho = 2^-3`, and FRI's unique-decoding error per query is
//! `(1 + rho) / 2 = 9/16`, `0.830` bits: `143 · 0.830 + 22 = 140.70` proven bits, the 140-bit
//! target ([`crate::ledger`] checks it, and the doubled degrees enter its field terms
//! through the proof's `degree_bits`, which already include the doubling). The query count is the
//! smallest at blowup 8 and 22-bit PoW reaching 140 (142 gives 139.87).
//!
//! **The hiding budget covers every opening.** What the proof discloses about one committed
//! private matrix, per column:
//! - one row per FRI query (p3-fri `prover.rs` `open_inputs`: a single row of each input matrix
//!   per query index, whatever the folding arity), at most `q = 143` evaluations;
//! - the out-of-domain values at `p <= 2` points (`zeta`, and `zeta · g` for main, permutation and
//!   preprocessed traces; quotient chunks and the randomization polynomial at `zeta` only), each an
//!   extension element, so `D · p <= 6` base-field linear functionals.
//!
//! Each column carries `N` independent mask values (its height). p3-fri requires
//! `N >= 2 · (q + D · p) = 2 · (143 + 3 · 2) = 298` for every private matrix, at commitment,
//! at opening (with the actual point count) and at verification (a proof with a shorter matrix
//! is rejected). The wrap pads every table to [`OuterZkConfig::min_trace_height`] = 512 rows
//! ([`OuterZkConfig::table_packing`]), and the prover refuses a packing below it.
//!
//! The FRI commit-phase layers open, per query and layer, a coset of `2^arity <= 8` values of the
//! *batched* codeword, never of an input matrix. The batch includes each private matrix's 3 random
//! codewords (`>= D`, so the extension-field combination is uniform), which are uniformly random
//! of degree `< 2N`: the batched polynomial is uniform given the `q` values the input openings fix,
//! as long as `q` is below the tallest matrix's `2N` (`q = 143` against `2N = 2^17` for the wrap's
//! ALU, Poseidon2 and recompose tables). So the
//! arity multiplies what FRI reveals of a uniformly random polynomial, not what it reveals of the
//! witness, and adds nothing to the per-matrix budget.
//!
//! # The wrap circuit: [`WrapCircuit`]
//!
//! One child slot: the root's proof, verified on `p3-recursion`'s trusted path against the root's
//! fixed key ([`ChildKey`], as nodes verify their children, [`crate::node`]): the in-circuit
//! verifier is built from the root key's descriptor and allocation contract, and the root's
//! preprocessed commitment (which commits to the root circuit's whole program) is pinned as
//! circuit constants. Then, over the root's 8 verified statement targets:
//! - `K` (target 7) is checked against the key's constant (an ALU difference);
//! - the formula commitment is computed **in circuit** from the verified `formula_root` (targets
//!   0..6) and `n` (target 6) and a 4-element salt, the wrap's only private inputs beyond the root
//!   proof ([`crate::formula::formula_commitment_circuit`]: the binding digests' Poseidon2 sponge,
//!   domain-separated);
//! - the Statement exports exactly [`ZkStatement`]: the 6 digest targets, then the verified `K`
//!   target. `formula_root` and `n` are not exported.
//!
//! The salt is a value, not part of the shape: it is allocated after the root's verifier as four
//! private inputs, whatever the proof.
//!
//! **Shape independence.** The wrap circuit is a deterministic function of the root key alone: the
//! key's descriptor (config, table AIRs and heights, preprocessed commitment) and the *shape* of
//! its reference proof (opened widths, degree bits, FRI rounds, all fixed by the root circuit and
//! its config). No proof value enters the circuit's construction. Its tables, heights, packing,
//! non-primitive manifest and preprocessed commitment are then fixed at preparation
//! ([`WrapProver::new`]), and every wrap proof must match that relation exactly (the native
//! verifier compares `rows`, `table_packing`, `degree_bits` and the manifest with the retained
//! relation). So nothing about a wrap proof's shape depends on the witness (`id_end`s, binding
//! digests, `(alpha, beta)`, the shard proofs, which of the root's possible proofs is wrapped).
//! `tests/outer_zk.rs` checks it on two different K = 2 certificates of one formula with the same
//! shard shapes: the same wrap key, and wrap proofs of identical shape. (Measured: the K = 2 and
//! K = 5 wraps have the same table heights too, every table at 512 rows or 2^16; only their keys
//! differ.)
//!
//! # The verifying key: [`WrapVerifier`]
//!
//! A hiding config salts every commitment, the preprocessed one too, so preparing a circuit under
//! the proving config gives a new verifying key each time. The preprocessed data is the public
//! circuit description (committed with zero rows, never masked), so its salts need not be secret:
//! [`WrapProver::new`] commits it under the fork's `goldilocks_d3_w12_zk_public_preprocessing`
//! (fixed, public seeds), while every witness-dependent salt and mask comes from the
//! OS-seeded proving config. The wrap's key is then a deterministic function of the root key (and
//! so of `K` and the leaf shapes), recomputable by a verifier ([`WrapVerifier::recompute`]),
//! exactly as lrup's own `zk_config.rs` commits its preprocessing (`make_zk_commit_config`).
//!
//! # What `--zk` leaks
//!
//! The wrap proof's public values are exactly [`ZkStatement`]: the salted formula commitment and
//! `K` (shards). The formula, its root (shard 0's preprocessed commitment) and `n` (input clauses)
//! are **not** public: they enter only the commitment, whose 256-bit salt is drawn from the OS per
//! proof and kept in the secret opening file ([`crate::formula::FormulaOpening`]). Beyond the
//! statement:
//! - **the header**: `K`, the caps (each variant's line-table degree bits) and **T_input's degree
//!   bits**, the power-of-two bucket `(literals + 1).next_power_of_two()` (or the prover's
//!   `--input-cap`) of the formula's literal count. Not `n`, not the variable count.
//! - **the wrap's verifying key.** It is a function of the root key, which is a function of `K`
//!   (the tree's shape), of the leaf circuits' shapes (per-table heights of each shard variant,
//!   T_input's included) and of the recursion parameters: exactly what the header carries. The
//!   pipeline pads every shard to the run's caps (chosen by the planner from `--mem-budget`, or
//!   given), so every middle shard has one shape and shard 0 another, fixed by the caps and
//!   T_input's height. The key thus reveals `K`, the caps and T_input's size bucket: `K` is
//!   public by design (the refutation's size to shard granularity), and the caps are
//!   public alike: powers of two that reflect the budget and,
//!   coarsely, the refutation's largest line, hint chain and conflict (the planner's smallest
//!   admissible caps); the T_input bucket bounds the formula's size within a factor of two (use
//!   `--input-cap` to publish a coarser bucket);
//! - **the wrap proof's shape and size**: fixed by the key, so nothing beyond it. The encoded size
//!   varies by a few bytes from proof to proof (pruned Merkle paths, encodings of uniformly random
//!   values), independently of the witness;
//! - **proving time**: dominated by the wrap (fixed shape) and by the inner shard and tree proving,
//!   which grow with the refutation's size (already roughly revealed by `K`); the query grind's
//!   duration is random. Whoever observes the prover learns timing, not the proof;
//! - nothing else: `n`, the formula root, the `id_end`s (shard 0's `id_start = n + 1` included),
//!   per-shard shapes, binding digests, `(alpha, beta)`, terminal sums and every leaf, node and
//!   root proof stay inside the wrap's witness. The root circuit outputs only `RootOutputs` (the
//!   root's Statement; per-shard values never reach it), and the wrap exports only the salted
//!   hash of its formula root and `n`, and `K`. Every disclosed value of the wrap proof is masked
//!   or salted: commitment roots and Merkle siblings, out-of-domain values, random-codeword
//!   openings, query rows, FRI layers, the final polynomial and the LogUp terminals (fresh per
//!   proof; checked by `tests/outer_zk.rs`). The preprocessed commitment and its openings are the
//!   public key.
//!
//! **Secrets the prover holds:** the opening (`n` and the salt; whoever holds it can confirm a
//! guessed formula), the checkpoints, and every intermediate proof. None of them is written to the
//! proof file, printed or logged.
//!
//! The intermediate proofs are **not** hiding: they must never be output, logged or persisted
//! outside the prover's trust boundary (checkpoints are private).

use std::fmt;
use std::time::{Duration, Instant};

use p3_circuit::ops::NpoTypeId;
use p3_circuit::tables::Traces;
use p3_circuit::{Circuit, CircuitBuilder, StatementExport};
use p3_circuit_prover::batch_stark_prover::{
    StatementAirBuilder, StatementPreprocessor, StatementProver, poseidon2_air_builders_for_configs,
};
use p3_circuit_prover::common::{NpoAirBuilder, NpoPreprocessor};
use p3_circuit_prover::config::{
    GoldilocksD3W12ZkConfig, GoldilocksD3W12ZkError, GoldilocksD3W12ZkParams, goldilocks_d3_w12_zk,
    goldilocks_d3_w12_zk_public_preprocessing,
};
use p3_circuit_prover::{
    BatchStarkProof, BatchStarkProver, CircuitRelation, CircuitVerifier, ConstraintProfile,
    Poseidon2ProverD3, PreparedCircuitProver, RecomposeAirBuilder, RecomposeProver, TablePacking,
    TableProver,
};
use p3_field::PrimeCharacteristicRing;
use p3_recursion::{BatchOnly, PcsRecursionBackend};
use rand::rngs::SysRng;

use crate::config::{D, D3Config, DIGEST, EF, F, PERM, backend};
use crate::formula::{
    FormulaError, FormulaOpening, SALT_LEN, Salt, ZkStatement, formula_commitment,
    formula_commitment_circuit, fresh_salt,
};
use crate::leaf::{check_single_source, statement_values};
use crate::mono::TABLE_PACKING;
use crate::node::{ChildKey, NodeError, RootOutputs, Subtree, TrustedSlots, assert_equal};

/// The wrap's STARK config: the fork's salted hiding Goldilocks D3 / W12 config.
pub type ZkConfig = GoldilocksD3W12ZkConfig;
/// A wrap proof (the `--zk` output).
pub type WrapProof = BatchStarkProof<ZkConfig>;

/// The outer hiding config's parameters (module docs, "The config").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OuterZkConfig {
    params: GoldilocksD3W12ZkParams,
}

impl OuterZkConfig {
    /// The production parameters: rate 1/8, 143 queries, 22-bit query PoW, arity up to 8,
    /// 3 random codewords (140.70 proven bits; module docs).
    pub const PRODUCTION: Self = Self {
        params: GoldilocksD3W12ZkParams::outer_wrap(),
    };

    /// Parameters the hiding PCS accepts; [`Self::PRODUCTION`] unless a test needs cheaper ones
    /// (those are hiding, but not sound).
    pub fn new(params: GoldilocksD3W12ZkParams) -> Result<Self, WrapError> {
        params.validate()?;
        Ok(Self { params })
    }

    pub const fn params(&self) -> GoldilocksD3W12ZkParams {
        self.params
    }

    /// The per-matrix hiding budget, `2 · (queries + 3 · 2)` (298 at [`Self::PRODUCTION`]).
    pub fn hiding_budget(&self) -> usize {
        self.params
            .hiding_budget()
            .expect("validated parameters have a budget")
    }

    /// The smallest table height the wrap commits: the power of two at or above the budget (512).
    pub fn min_trace_height(&self) -> usize {
        self.params
            .min_trace_height()
            .expect("validated parameters have a budget")
    }

    /// The layer prover's packing ([`TABLE_PACKING`]) with every table padded to
    /// [`Self::min_trace_height`].
    pub fn table_packing(&self) -> Result<TablePacking, WrapError> {
        let packing = self
            .params
            .pad_table_packing(TablePacking::new(TABLE_PACKING.0, TABLE_PACKING.1))?;
        self.params.check_table_packing(&packing)?;
        Ok(packing)
    }

    /// A proving config whose three salt and mask streams are freshly seeded from the operating
    /// system's generator.
    pub fn proving_config(&self) -> Result<ZkConfig, WrapError> {
        Ok(goldilocks_d3_w12_zk(self.params, &mut SysRng)?)
    }
}

/// Why the wrap could not be built, run, proved or verified.
#[derive(Debug)]
pub enum WrapError {
    /// The key is not an aggregation root's.
    NotRoot,
    /// The root's statement is not [`RootOutputs`]' 8 elements.
    Statement,
    /// Drawing the commitment's salt failed.
    Salt(FormulaError),
    Config(GoldilocksD3W12ZkError),
    /// Building or running the in-circuit verifier of the root (the node machinery's error).
    Node(NodeError),
    /// The wrap's outputs differ from the expected [`ZkStatement`] (the salted commitment to the
    /// root's statement, and `K`).
    Outputs,
    /// The hiding prover's tables differ from the D3 recursion backend's.
    Tables(String),
    /// Preparing, proving or verifying the hiding proof (its message).
    Prove(String),
    Verify(String),
}

impl fmt::Display for WrapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotRoot => write!(f, "the wrapped key is not an aggregation root's"),
            Self::Statement => write!(f, "the root's statement is not formula root, n, K"),
            Self::Salt(e) => write!(f, "formula commitment salt: {e}"),
            Self::Config(e) => write!(f, "outer hiding config: {e}"),
            Self::Node(e) => write!(f, "root verifier: {e}"),
            Self::Outputs => write!(
                f,
                "the wrap's outputs differ from the commitment to the root's statement"
            ),
            Self::Tables(e) => write!(f, "hiding prover tables: {e}"),
            Self::Prove(e) => write!(f, "hiding proof: {e}"),
            Self::Verify(e) => write!(f, "wrap verification: {e}"),
        }
    }
}

impl std::error::Error for WrapError {}

impl From<GoldilocksD3W12ZkError> for WrapError {
    fn from(e: GoldilocksD3W12ZkError) -> Self {
        Self::Config(e)
    }
}

impl From<NodeError> for WrapError {
    fn from(e: NodeError) -> Self {
        Self::Node(e)
    }
}

impl From<p3_circuit::CircuitBuilderError> for WrapError {
    fn from(e: p3_circuit::CircuitBuilderError) -> Self {
        Self::Node(NodeError::Builder(e))
    }
}

/// The wrap circuit over one root key (module docs, "The wrap circuit").
pub struct WrapCircuit {
    pub circuit: Circuit<EF>,
    slots: TrustedSlots,
}

impl WrapCircuit {
    /// Build the wrap of the root circuit whose key is `root` ([`crate::node::NodeCircuit::key`]
    /// of a root). Depends on nothing but the key.
    pub fn build(root: &ChildKey) -> Result<Self, WrapError> {
        if !root.is_root() {
            return Err(WrapError::NotRoot);
        }
        let mut b = CircuitBuilder::<EF>::new();
        let (slots, statements) = TrustedSlots::build(&mut b, &[root])?;
        let [statement] = statements.as_slice() else {
            unreachable!("one slot");
        };
        if statement.len() != RootOutputs::LEN {
            return Err(WrapError::Statement);
        }
        // `K` is a constant of the root circuit already; stating it here keeps the wrap's own
        // statement tied to the key it was built for.
        let k = b.define_const(EF::from(F::from_usize(root.num_shards())));
        assert_equal(&mut b, statement[DIGEST + 1], k);
        // The formula commitment, from the verified root statement's targets (formula root,
        // `n`) and the salt: private inputs allocated after the root's verifier (module docs).
        let salt = b.alloc_private_inputs(SALT_LEN, "formula commitment salt");
        let commitment =
            formula_commitment_circuit(&mut b, &statement[..DIGEST], statement[DIGEST], &salt)?;
        let exports: Vec<StatementExport> = commitment
            .iter()
            .chain([&statement[DIGEST + 1]])
            .map(|&t| StatementExport::Base(t))
            .collect();
        debug_assert_eq!(exports.len(), ZkStatement::LEN);
        b.set_statement_exports::<F>(&exports)?;
        let circuit = b.build()?;
        check_single_source(&circuit).map_err(|w| WrapError::Node(NodeError::Aliased(w)))?;
        Ok(Self { circuit, slots })
    }

    /// The root key this wrap verifies against.
    pub fn root_key(&self) -> &ChildKey {
        self.slots.key(0)
    }

    /// Check `root` (it verifies natively against the root key and fits its allocation
    /// contract), then execute with the commitment salt `salt`.
    pub fn run(&self, root: &Subtree, salt: &Salt) -> Result<Traces<EF>, WrapError> {
        self.slots.check(&[root])?;
        self.run_with_authority(self.root_key().verifier(), root, salt)
    }

    /// Fill and execute with `root` packed and its FRI paths restored under `verifier`, and the
    /// salt, skipping every native check of [`Self::run`]: for negative tests of what the circuit
    /// rejects.
    #[doc(hidden)]
    pub fn run_with_authority(
        &self,
        verifier: &CircuitVerifier<D3Config>,
        root: &Subtree,
        salt: &Salt,
    ) -> Result<Traces<EF>, WrapError> {
        let salt: Vec<EF> = salt.iter().map(|&s| EF::from(s)).collect();
        Ok(self
            .slots
            .run_with_private(&self.circuit, &[(verifier, root)], &salt)?)
    }
}

/// The hiding prover's non-primitive tables at D3: the D3 recursion backend's (the shared W12
/// Poseidon2 table and `recompose/coeff`, plus the Statement table), instantiated for the hiding
/// config. The backend's own lists are generic over a `FriRecursionConfig`, which the hiding
/// config is not; the op types are checked against them.
struct ZkTables {
    preprocessors: Vec<Box<dyn NpoPreprocessor<F>>>,
    air_builders: Vec<Box<dyn NpoAirBuilder<ZkConfig, D>>>,
    provers: Vec<Box<dyn TableProver<ZkConfig>>>,
}

impl ZkTables {
    fn new(circuit: &Circuit<EF>) -> Result<Self, WrapError> {
        let backend = backend();
        let shared = PERM.for_shared_challenger_table();
        let mut provers: Vec<Box<dyn TableProver<ZkConfig>>> = vec![
            Box::new(Poseidon2ProverD3::new(shared, ConstraintProfile::Standard)),
            Box::new(RecomposeProver::<D>::new(1, true)),
        ];
        let mut air_builders: Vec<Box<dyn NpoAirBuilder<ZkConfig, D>>> =
            poseidon2_air_builders_for_configs::<ZkConfig, D>(vec![shared]);
        air_builders.push(Box::new(RecomposeAirBuilder::<D>::new(1, true)));
        // The preprocessors depend only on the base field.
        let mut preprocessors =
            PcsRecursionBackend::<D3Config, BatchOnly, D>::non_primitive_preprocessors(&backend);

        let ours: Vec<NpoTypeId> = provers.iter().map(|p| p.op_type()).collect();
        let theirs: Vec<NpoTypeId> =
            PcsRecursionBackend::<D3Config, BatchOnly, D>::non_primitive_provers(&backend, D)
                .iter()
                .map(|p| p.op_type())
                .collect();
        if ours != theirs {
            return Err(WrapError::Tables(format!(
                "{ours:?} against the backend's {theirs:?}"
            )));
        }
        if let Some(schema) = circuit.statement_schema()
            && schema.base_len() != 0
        {
            preprocessors.push(Box::new(StatementPreprocessor::new(schema.clone())));
            air_builders.push(Box::new(StatementAirBuilder::<D>::new(schema.clone())));
            provers.push(Box::new(StatementProver::<D>::new(schema.clone())));
        }
        Ok(Self {
            preprocessors,
            air_builders,
            provers,
        })
    }
}

/// Prepare `circuit` for hiding proofs under `config`: tables padded to the hiding budget, the
/// preprocessing committed under the fork's public-seed config (deterministic key), proofs under
/// a freshly OS-seeded config.
fn prepare(
    circuit: &Circuit<EF>,
    config: &OuterZkConfig,
) -> Result<PreparedCircuitProver<ZkConfig>, WrapError> {
    let tables = ZkTables::new(circuit)?;
    let mut prover =
        BatchStarkProver::new(config.proving_config()?).with_table_packing(config.table_packing()?);
    for table in tables.provers {
        prover.register_table_prover(table);
    }
    let preprocessing = goldilocks_d3_w12_zk_public_preprocessing(config.params)?;
    prover
        .prepare_circuit_with_public_preprocessing::<EF, D>(
            &preprocessing,
            circuit,
            &tables.preprocessors,
            &tables.air_builders,
            ConstraintProfile::Standard,
        )
        .map_err(|e| WrapError::Prove(format!("prepare: {e}")))
}

/// The wrap's verifying key: the hiding circuit's verifier (module docs, "The verifying key").
#[derive(Clone)]
pub struct WrapVerifier {
    verifier: CircuitVerifier<ZkConfig>,
}

impl fmt::Debug for WrapVerifier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WrapVerifier")
            .field("preprocessed_root", &self.preprocessed_root())
            .field("degree_bits", &self.relation().trace_degree_bits())
            .finish_non_exhaustive()
    }
}

impl WrapVerifier {
    /// Recompute the wrap's verifying key from the root key, as a verifier does: build the wrap
    /// circuit and commit its preprocessing (the same deterministic commitment the prover gets).
    pub fn recompute(root: &ChildKey, config: &OuterZkConfig) -> Result<Self, WrapError> {
        let circuit = WrapCircuit::build(root)?;
        Ok(Self {
            verifier: prepare(&circuit.circuit, config)?.verifier(),
        })
    }

    /// Verify `proof` against exactly `statement` (formula commitment, `K`).
    pub fn verify(&self, proof: &WrapProof, statement: &ZkStatement) -> Result<(), WrapError> {
        self.verify_values(proof, &statement.to_statement())
    }

    /// [`Self::verify`] against raw statement values.
    pub fn verify_values(&self, proof: &WrapProof, statement: &[F]) -> Result<(), WrapError> {
        self.verifier
            .verify(proof, statement)
            .map_err(|e| WrapError::Verify(e.to_string()))
    }

    /// The preprocessed commitment (cap height 0: one root) that pins the wrap circuit.
    pub fn preprocessed_root(&self) -> [F; DIGEST] {
        self.verifier
            .common_data()
            .preprocessed
            .as_ref()
            .expect("the wrap circuit has preprocessed tables")
            .commitment
            .roots()[0]
    }

    /// The relation (tables, heights, packing, non-primitive manifest) fixed at preparation.
    pub fn relation(&self) -> &CircuitRelation<F> {
        self.verifier.relation()
    }

    pub const fn inner(&self) -> &CircuitVerifier<ZkConfig> {
        &self.verifier
    }
}

impl PartialEq for WrapVerifier {
    /// Same preprocessed commitment and same relation: the same key.
    fn eq(&self, other: &Self) -> bool {
        self.preprocessed_root() == other.preprocessed_root() && self.relation() == other.relation()
    }
}

/// The wrap prover for one root key: the wrap circuit, prepared once (module docs).
pub struct WrapProver {
    circuit: WrapCircuit,
    prepared: PreparedCircuitProver<ZkConfig>,
    verifier: WrapVerifier,
    /// Building and preparing the circuit.
    pub prepare: Duration,
}

impl WrapProver {
    /// Build the wrap of `root` and prepare it under `config`.
    pub fn new(root: &ChildKey, config: &OuterZkConfig) -> Result<Self, WrapError> {
        let start = Instant::now();
        let circuit = WrapCircuit::build(root)?;
        let prepared = prepare(&circuit.circuit, config)?;
        let verifier = WrapVerifier {
            verifier: prepared.verifier(),
        };
        Ok(Self {
            circuit,
            prepared,
            verifier,
            prepare: start.elapsed(),
        })
    }

    pub const fn circuit(&self) -> &WrapCircuit {
        &self.circuit
    }

    pub const fn verifier(&self) -> &WrapVerifier {
        &self.verifier
    }

    /// Wrap `root` with a fresh salt from the OS generator ([`fresh_salt`]): run the wrap
    /// circuit, check that it outputs exactly the salted commitment to the root's statement and
    /// `K` (the native mirror, [`formula_commitment`]), prove under the hiding config and verify
    /// natively. The opening (`n` and the salt) is returned with the proof: **secret**.
    pub fn prove(&self, root: &Subtree) -> Result<ProvedWrap, WrapError> {
        let salt = fresh_salt().map_err(WrapError::Salt)?;
        self.prove_with_salt(root, salt)
    }

    /// [`Self::prove`] with a given salt. The commitment hides the formula only if the salt is
    /// uniformly random and used once: production calls [`Self::prove`].
    #[doc(hidden)]
    pub fn prove_with_salt(&self, root: &Subtree, salt: Salt) -> Result<ProvedWrap, WrapError> {
        let root_statement =
            RootOutputs::from_statement(&root.statement).ok_or(WrapError::Statement)?;
        let opening = FormulaOpening {
            n: root_statement.n,
            salt,
        };
        let statement = ZkStatement {
            formula_commitment: formula_commitment(
                &root_statement.formula_root,
                opening.n,
                &opening.salt,
            ),
            num_shards: root_statement.num_shards,
        };
        let start = Instant::now();
        let traces = self.circuit.run(root, &opening.salt)?;
        let run = start.elapsed();
        self.prove_traces(&traces, statement, opening, run)
    }

    /// Prove executed wrap traces whose outputs must be `statement`.
    #[doc(hidden)]
    pub fn prove_traces(
        &self,
        traces: &Traces<EF>,
        statement: ZkStatement,
        opening: FormulaOpening,
        run: Duration,
    ) -> Result<ProvedWrap, WrapError> {
        if statement_values(traces).as_deref() != Some(statement.to_statement().as_slice()) {
            return Err(WrapError::Outputs);
        }
        let start = Instant::now();
        let proof = self
            .prepared
            .prove(traces)
            .map_err(|e| WrapError::Prove(e.to_string()))?;
        let prove = start.elapsed();
        let start = Instant::now();
        self.verifier.verify(&proof, &statement)?;
        let verify = start.elapsed();
        Ok(ProvedWrap {
            proof,
            statement,
            opening,
            run,
            prove,
            verify,
        })
    }
}

/// A wrap proof with its statement and timings.
pub struct ProvedWrap {
    pub proof: WrapProof,
    /// The public statement: the salted formula commitment and `K`.
    pub statement: ZkStatement,
    /// The commitment's opening (`n`, salt): **secret** ([`crate::formula`]).
    pub opening: FormulaOpening,
    pub run: Duration,
    pub prove: Duration,
    pub verify: Duration,
}
