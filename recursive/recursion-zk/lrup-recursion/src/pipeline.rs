//! The streaming end-to-end prover: an lrup refutation in, one succinct proof out.
//!
//! # Flow ([`prove`])
//!
//! 1. **Plan** ([`crate::budget::plan`]): fixed per-table caps (from the budget, or given), so
//!    every middle shard has one shape, as the key tower requires.
//! 2. **Phase A** (lrup's `commit_shards`): commit every shard, draw `(α, β)`. Each shard's trace
//!    is generated from the refutation and dropped; only bindings are kept.
//! 3. **Key tower** ([`KeyTower::derive`] with [`Retain::Circuits`]): every leaf and node circuit
//!    and verifying key, from the tower header (`K`, the line tables' degree bits, read from
//!    Phase A's bindings) and T_input's height from the formula. The verifier derives
//!    the same keys from the same header, so prover and verifier agree by construction.
//! 4. **Per shard** `i` in order: prove the shard (Phase B), restore its FRI query paths, run its
//!    leaf circuit, drop the shard proof, prove the leaf, verify it natively against the tower's
//!    leaf key and check its statement against Phase A.
//! 5. **Binary-counter aggregation**: the leaf is pushed on a stack of pending `(start, len,
//!    subtree)`; while the top two have equal sizes (two perfect, aligned subtrees: an RFC 6962
//!    node) and do not make the whole tree, they are merged by their tower node circuit. After the
//!    last shard the stack (sizes strictly decreasing) is merged from the top, the last merge
//!    being the root (`K = 1`: a root over the one leaf). Every merge is a node of lrup's RFC 6962
//!    binding tree (`tree.rs`, `split_point`): the node circuits refuse any other split. At most
//!    `⌊log2 K⌋ + 1` subtree proofs are pending, plus the one being produced. Each node proof is
//!    verified natively against the tower's key of its class before its children are dropped.
//! 6. **Output**: the root proof ([`OutputMode::Snark`]), or with `--zk` the tower is dropped
//!    and the root proof wrapped in one hiding proof ([`WrapProver`]) under a fresh OS salt,
//!    verified natively against the tower's [`KeyTower::wrap_verifier`] and its exported
//!    commitment checked against the native mirror ([`crate::formula::formula_commitment`]).
//!
//! The native sharded certificate is never assembled or written.
//!
//! # `--zk`: the private formula mode
//!
//! With [`OutputMode::Zk`] the whole run is in the private formula mode
//! ([`crate::FormulaMode::Private`]) from Phase A on: shard 0 is committed and proved with lrup's
//! private T_input and T_range (`commit_shard_private`, `prove_shard_private`), its statement is
//! lrup's private one, the tower is derived with [`KeyTower::derive_in`], and T_input's height is
//! `lrup_shard::private_input_height` (or [`ProveOptions::input_cap`]). Shards `≥ 1` are proved
//! exactly as in the SNARK mode. The run refuses, before planning, a refutation whose input ids
//! do not start at 1, whose formula the private T_input cannot hold (an empty clause or a zero
//! literal; any nonzero `i32` literal is valid), or whose private T_input would exceed the
//! 2^31-row domain bound ([`crate::keys::MAX_INPUT_DEGREE_BITS`]). Its output carries [`ZkOutput`]: the ZK header (with
//! T_input's degree bits), the public [`ZkStatement`] and the secret [`FormulaOpening`]. The root's
//! statement (formula root, `n`) stays in [`PipelineOutput::statement`] for the prover's own
//! checks and is never printed: no stage report, plan or error message of a `--zk` run names
//! `n`, an id, the formula root or the salt.
//!
//! # Workers
//!
//! With [`ProveOptions::workers`] `W > 1`, in one process: each worker has its own Rayon pool
//! (an equal share of the threads). Phase A commits `W` shards at a time (lrup's
//! `commit_shard`, combined in shard order by `finish_commit`: the same setup as the sequential
//! `commit_shards`). Then each worker takes the next shard, proves it and its leaf (step 4),
//! and hands the leaf to this thread, which pushes the leaves in shard order, merges and
//! checkpoints exactly as with one worker. `W` slots bound what runs at once: a worker holds
//! one per shard, a merge holds one (ahead of the workers), and no worker runs more than `W`
//! shards ahead of the last pushed leaf, so the predicted total is
//! [`PlanReport::total_peak`] (at most `W` × the per-worker budget). The root and the wrap run
//! after the workers finish. The header and statement do not depend on `W` (no proof's bytes are
//! reproducible anyway: PoW grinding keeps the first witness any thread finds). On an error or
//! a stop, workers finish their current shard and exit.
//! Cross-process workers would need a serializable `ShardedSetup`.
//!
//! # Allocator
//!
//! The shard prover's traces and LDEs must be returned before the leaf proves. Binaries should
//! install mimalloc (re-exported as [`MiMalloc`]), as the fork's `native_*_recursion` examples do:
//!
//! ```ignore
//! #[global_allocator]
//! static GLOBAL: lrup_recursion::pipeline::MiMalloc = lrup_recursion::pipeline::MiMalloc;
//! ```
//!
//! # Checkpoints
//!
//! With [`ProveOptions::checkpoint`], Phase A and the pending stack are persisted after every
//! leaf ([`crate::checkpoint`]); a later call with the same directory and inputs resumes, and
//! refuses a checkpoint of other inputs. **Checkpoint files are private witnesses in `--zk` mode:
//! never share them.** They are deleted once the run succeeds.

use std::collections::BTreeMap;
use std::ops::ControlFlow;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError, mpsc};
use std::time::{Duration, Instant};

use lrup_air::conflict::ConflictAir;
use lrup_air::derived::DerivedAir;
use lrup_air::hint::HintAir;
use lrup_air::input::InputAir;
use lrup_air::range::{RANGE_BITS, RangeAir};
use lrup_backend_p3::binding_tree::BindingHasher;
use lrup_backend_p3::{
    LrupProofAir, PaddedInputAir, ShardCommitment, ShardLayout, ShardSpec, ShardedProveError,
    ShardedSetup, Val, commit_shard, commit_shard_private, commit_shards, commit_specs,
    finish_commit, finish_commit_private, private_shard_airs, private_shard_pvs, prove_shard,
    prove_shard_private, shard_specs, validate_proof_shape,
};
use lrup_core::{Proof, VerifierInput};
use lrup_trace::TraceSource;
use p3_field::PrimeCharacteristicRing;

use crate::budget::{self, BudgetError, PlanReport, Sizing, peak_rss, reset_peak_rss};
use crate::checkpoint::{
    CheckpointDir, CheckpointError, Digest32, PhaseA, State, SubtreeRecordRef, proof_digest,
    run_digest, tower_digest,
};
use crate::config::{D3Config, DIGEST, F, FriParams, inner_common, inner_proof};
use crate::formula::{FormulaOpening, ZkStatement, private_formula_root};
use crate::keys::{
    KeyError, KeyTower, LineDegreeBits, Retain, TowerHeader, ZkHeader, formula_input_degree_bits,
};
use crate::proof_file::ProofFile;
use crate::{FormulaMode, OutputMode};
use crate::leaf::{LeafWitness, statement_values};
use crate::mono::prove_layer_with_statement;
use crate::node::{ChildKey, NodeError, RootOutputs, Subtree, SubtreeOutputs};
use crate::outer_zk::{OuterZkConfig, WrapError, WrapProver};
use crate::shard::shard_query_paths;
use crate::statement::{ShardStatement, statement_bus_layout};

pub use lrup_shard::ShardCaps;
pub use mimalloc::MiMalloc;

/// What [`prove`] is asked to do.
#[derive(Clone, Debug)]
pub struct ProveOptions {
    /// SNARK (the root proof) or `--zk` (the hiding wrap).
    pub mode: OutputMode,
    /// The per-worker memory budget in bytes (`--mem-budget`); caps are searched under it unless
    /// [`Self::caps`] is given, and the plan is refused if it does not fit.
    pub mem_budget: Option<u64>,
    /// Explicit shard caps (each a power of two). At least one of these two must be given.
    pub caps: Option<ShardCaps>,
    /// Checkpoint directory (module docs). `None`: no checkpoints.
    pub checkpoint: Option<PathBuf>,
    /// Recursion-layer FRI parameters (default [`FriParams::recursion_from_env`]).
    pub layer: FriParams,
    /// The `--zk` wrap's config (default [`OuterZkConfig::PRODUCTION`]).
    pub outer: OuterZkConfig,
    /// Record each stage's peak RSS (VmHWM, reset before the stage; Linux) in [`StageReport`].
    /// Only with one worker: VmHWM is process-wide, so with several it is not recorded.
    pub measure_rss: bool,
    /// Parallel workers (`--workers`; default 1). Each commits shards in Phase A and
    /// proves shards and their leaves on its own Rayon pool (an equal share of the threads);
    /// merges take a worker's slot, so at most this many stages run at once. Memory: up to
    /// `workers` × the per-worker budget ([`PlanReport::total_peak`] is the tighter prediction).
    /// The header and statement do not depend on the count.
    pub workers: usize,
    /// `--zk` only: T_input's height (rows, a power of two at least the formula's private
    /// height), to publish a coarser size bucket than the formula's own (`--input-cap`). `None`:
    /// the formula's height (`lrup_shard::private_input_height`). Refused in SNARK mode.
    pub input_cap: Option<usize>,
}

impl ProveOptions {
    /// `mode` with a memory budget and the default parameters.
    pub fn with_budget(mode: OutputMode, mem_budget: u64) -> Self {
        Self {
            mode,
            mem_budget: Some(mem_budget),
            caps: None,
            checkpoint: None,
            layer: FriParams::recursion_from_env(),
            outer: OuterZkConfig::PRODUCTION,
            measure_rss: false,
            workers: 1,
            input_cap: None,
        }
    }

    /// `mode` with explicit caps and the default parameters.
    pub fn with_caps(mode: OutputMode, caps: ShardCaps) -> Self {
        Self {
            caps: Some(caps),
            mem_budget: None,
            ..Self::with_budget(mode, 0)
        }
    }

    fn sizing(&self) -> Sizing {
        Sizing {
            budget: self.mem_budget,
            caps: self.caps,
        }
    }
}

/// Hand freed pages back to the OS: `mi_collect(force)` on every Rayon worker and on this
/// thread. Under mimalloc, pages a worker frees stay in its heap until it allocates again, so
/// without this a stage starts with the previous stage's peak still resident (measured: ~1 GiB
/// after a node). The pipeline calls it before every stage; harmless under another allocator.
pub fn release_memory() {
    // SAFETY: `mi_collect` only walks the calling thread's mimalloc heap and the shared segment
    // cache; it frees nothing in use.
    rayon::broadcast(|_| unsafe { libmimalloc_sys::mi_collect(true) });
    unsafe { libmimalloc_sys::mi_collect(true) };
}

/// The proof [`prove`] outputs: which one is fixed by the mode. The same type the proof file
/// carries ([`crate::proof_file::OutputProof`]): `Snark` is the aggregation root's proof, verified
/// by [`crate::keys::KeyTower::root_key`]`.verifier()` against [`RootOutputs::to_statement`];
/// `Zk` is the hiding wrap, verified by [`KeyTower::wrap_verifier`].
pub use crate::proof_file::OutputProof;

/// What [`prove`] returns: everything the proof file carries, and with `--zk` the
/// secret opening.
pub struct PipelineOutput {
    /// [`OutputMode::Snark`] or [`OutputMode::Zk`], matching [`Self::proof`].
    pub mode: OutputMode,
    /// The tree header the verifier derives its keys from (`K`, each leaf variant's line degree
    /// bits). Untrusted on the verifier's side; T_input's height comes from the CNF (SNARK) or
    /// from [`ZkOutput::header`] (`--zk`).
    pub header: TowerHeader,
    /// The root's statement: formula root, `n`, `K`. The public values of a SNARK. **With
    /// `--zk` it is secret** (the formula root and `n` the wrap hides): never write or print it.
    pub statement: RootOutputs,
    pub proof: OutputProof,
    /// `--zk` only: the ZK file's header and statement, and the commitment's opening.
    pub zk: Option<ZkOutput>,
}

/// The `--zk` parts of [`PipelineOutput`].
#[derive(Clone, Debug)]
pub struct ZkOutput {
    /// The tree header and T_input's degree bits.
    pub header: ZkHeader,
    /// The public values: the salted formula commitment and `K`.
    pub statement: ZkStatement,
    /// `n` and the salt: **secret** ([`crate::formula`]); the CLI writes it to `<out>.fopen`
    /// with mode 0600.
    pub opening: FormulaOpening,
}

impl PipelineOutput {
    /// The proof file, and with `--zk` the opening to keep beside it (secret).
    pub fn into_parts(self) -> Result<(ProofFile, Option<FormulaOpening>), PipelineError> {
        match (self.proof, self.zk) {
            (OutputProof::Snark(proof), None) => Ok((
                ProofFile::Snark {
                    header: self.header,
                    statement: self.statement,
                    proof,
                },
                None,
            )),
            (OutputProof::Zk(proof), Some(zk)) => Ok((
                ProofFile::Zk {
                    header: zk.header,
                    statement: zk.statement,
                    proof,
                },
                Some(zk.opening),
            )),
            _ => Err(PipelineError::Mismatch(
                "the output's proof and its ZK parts disagree".into(),
            )),
        }
    }
}

/// A pipeline stage, for progress reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StageKind {
    /// The plan is made (`PlanReport` in [`prove_with_progress`]'s first report).
    Planned { num_shards: usize },
    /// Phase A committed every shard.
    PhaseA { num_shards: usize },
    /// Phase A and `next_shard` leaves were restored from a checkpoint.
    Resumed { next_shard: usize, pending: usize },
    /// The key tower is derived.
    Tower { classes: usize },
    /// Shard `index`'s inner proof (Phase B).
    Shard { index: usize },
    /// Shard `index`'s leaf is proved, verified, and (with checkpoints) persisted.
    Leaf { index: usize },
    /// An inner node over shards `start..start + len`.
    Node { start: usize, len: usize },
    /// The root.
    Root,
    /// The `--zk` wrap.
    Wrap,
}

/// One finished stage.
#[derive(Clone, Copy, Debug)]
pub struct StageReport {
    pub stage: StageKind,
    pub elapsed: Duration,
    /// With [`ProveOptions::measure_rss`]: RSS before the stage, and the peak during it (bytes).
    pub rss_before: Option<u64>,
    pub peak_rss: Option<u64>,
}

/// Why the pipeline stopped.
#[derive(Debug)]
pub enum PipelineError {
    /// The refutation breaks lrup's preprocessing contract (`validate_proof_shape`).
    Proof(String),
    /// `--zk`: the formula cannot be proved in the private formula mode (its message), or an
    /// option is not valid for the mode.
    PrivateFormula(String),
    Plan(BudgetError),
    Shard(ShardedProveError),
    Keys(KeyError),
    Leaf {
        shard: usize,
        error: String,
    },
    Node(NodeError),
    Wrap(WrapError),
    Checkpoint(CheckpointError),
    /// A produced or loaded value contradicts what it must equal (a bug, or a bad checkpoint).
    Mismatch(String),
    /// The progress callback asked to stop; with checkpoints, `next_shard` leaves are persisted.
    Interrupted {
        next_shard: usize,
    },
}

impl std::fmt::Display for PipelineError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Proof(e) => write!(f, "refutation: {e}"),
            Self::PrivateFormula(e) => write!(f, "--zk (private formula): {e}"),
            Self::Plan(e) => write!(f, "plan: {e}"),
            Self::Shard(e) => write!(f, "shard prover: {e}"),
            Self::Keys(e) => write!(f, "key tower: {e}"),
            Self::Leaf { shard, error } => write!(f, "leaf {shard}: {error}"),
            Self::Node(e) => write!(f, "node: {e}"),
            Self::Wrap(e) => write!(f, "wrap: {e}"),
            Self::Checkpoint(e) => write!(f, "checkpoint: {e}"),
            Self::Mismatch(e) => write!(f, "{e}"),
            Self::Interrupted { next_shard } => {
                write!(f, "interrupted after {next_shard} leaves")
            }
        }
    }
}

impl std::error::Error for PipelineError {}

impl From<BudgetError> for PipelineError {
    fn from(e: BudgetError) -> Self {
        Self::Plan(e)
    }
}
impl From<ShardedProveError> for PipelineError {
    fn from(e: ShardedProveError) -> Self {
        Self::Shard(e)
    }
}
impl From<KeyError> for PipelineError {
    fn from(e: KeyError) -> Self {
        Self::Keys(e)
    }
}
impl From<NodeError> for PipelineError {
    fn from(e: NodeError) -> Self {
        Self::Node(e)
    }
}
impl From<WrapError> for PipelineError {
    fn from(e: WrapError) -> Self {
        Self::Wrap(e)
    }
}
impl From<CheckpointError> for PipelineError {
    fn from(e: CheckpointError) -> Self {
        Self::Checkpoint(e)
    }
}

/// Prove `proof` under `opts` (module docs), logging each stage to stderr.
pub fn prove(proof: &Proof, opts: &ProveOptions) -> Result<PipelineOutput, PipelineError> {
    let on_plan = &mut |plan: &PlanReport| {
        eprintln!("{plan}");
        if opts.workers > 1 {
            eprintln!("{}", workers_line(plan, opts.workers));
        }
    };
    prove_with_progress(proof, opts, on_plan, &mut |r| {
        eprintln!("  {:?} in {:.2?}", r.stage, r.elapsed);
        ControlFlow::Continue(())
    })
}

/// The plan's line for `workers` parallel workers: [`PlanReport::total_peak`].
pub fn workers_line(plan: &PlanReport, workers: usize) -> String {
    format!(
        "{workers} workers ({} threads each) | predicted total peak {} (at most {workers} x the per-worker peak {})",
        (rayon::current_num_threads() / workers).max(1),
        lrup_shard::fmt_bytes(plan.total_peak(workers)),
        lrup_shard::fmt_bytes(plan.per_worker_peak),
    )
}

/// [`prove`] with callbacks: `on_plan` once with the plan, `on_stage` after every stage. Returning
/// [`ControlFlow::Break`] stops the run with [`PipelineError::Interrupted`] (after the stage's
/// checkpoint, if any).
pub fn prove_with_progress(
    proof: &Proof,
    opts: &ProveOptions,
    on_plan: &mut dyn FnMut(&PlanReport),
    on_stage: &mut dyn FnMut(&StageReport) -> ControlFlow<()>,
) -> Result<PipelineOutput, PipelineError> {
    catch_unwind(AssertUnwindSafe(|| validate_proof_shape(proof)))
        .map_err(|e| PipelineError::Proof(panic_message(&*e)))?;
    // The formula in the run's mode; `--zk` refuses a formula the private T_input cannot hold
    // before anything is planned.
    let formula = Formula::of(proof, opts.mode.formula_mode(), opts.input_cap)?;
    release_memory();
    let plan = budget::plan_for(
        proof,
        &opts.sizing(),
        opts.mode,
        opts.input_cap.map(|c| c as u64),
        budget::current_rss(),
    )?;
    on_plan(&plan);
    let mut run = Run::new(proof, opts, &plan, on_stage, formula)?;
    run.report(
        StageKind::Planned {
            num_shards: plan.num_shards(),
        },
        Instant::now(),
        None,
    )?;
    run.execute()
}

/// The refutation's formula as the verifier sees it, and each shard's statement, in the run's
/// formula mode.
struct Formula {
    input: VerifierInput,
    input_id_start: usize,
    mode: FormulaMode,
    /// Private mode: T_input's height (rows, a power of two): `private_input_height`, or the cap.
    input_height: Option<usize>,
}

impl Formula {
    /// The formula of `proof` in `mode`. Private mode: input ids must start at 1 and the formula
    /// must fit the private T_input at its height (`input_cap`, if given, must be a power of two
    /// at least the formula's own height). A cap is refused in the public mode.
    fn of(
        proof: &Proof,
        mode: FormulaMode,
        input_cap: Option<usize>,
    ) -> Result<Self, PipelineError> {
        let clauses: Vec<Vec<i32>> = proof.inputs.iter().map(|c| c.lits.clone()).collect();
        let input_id_start = proof.inputs[0].id as usize;
        let input_height = match mode {
            FormulaMode::Public => {
                if input_cap.is_some() {
                    return Err(PipelineError::PrivateFormula(
                        "a T_input cap applies to --zk proofs only".into(),
                    ));
                }
                None
            }
            FormulaMode::Private => {
                if input_id_start != 1 {
                    return Err(PipelineError::PrivateFormula(format!(
                        "input clause ids must start at 1 (the private T_input numbers the \
                         clauses 1..=n); the first id is {input_id_start}"
                    )));
                }
                let bits = crate::keys::private_input_degree_bits(&clauses, input_cap)
                    .map_err(|e| PipelineError::PrivateFormula(e.to_string()))?;
                crate::keys::check_input_degree_bits(bits)
                    .map_err(|e| PipelineError::PrivateFormula(e.to_string()))?;
                Some(1usize << bits)
            }
        };
        let input = VerifierInput {
            id_start: (input_id_start + clauses.len()) as u32,
            id_end: proof.lrup_lines.last().expect("validated").id,
            clauses,
        };
        Ok(Self {
            input,
            input_id_start,
            mode,
            input_height,
        })
    }

    /// T_input's degree bits: the formula's minimum height (public; what the verifier recomputes
    /// from the CNF) or the private T_input's height (what the ZK header carries).
    fn input_degree_bits(&self) -> usize {
        match self.input_height {
            Some(h) => h.trailing_zeros() as usize,
            None => formula_input_degree_bits(&self.input),
        }
    }

    /// Shard `spec`'s statement, as `crate::statement::shard_statements` builds it (that function
    /// needs a whole certificate; the parity is tested in `tests/pipeline.rs`). In the private
    /// mode shard 0's is lrup's private statement (`private_shard_airs`, `private_shard_pvs`);
    /// every other shard's is the same in both modes.
    fn shard_statement(&self, spec: ShardSpec) -> ShardStatement {
        if spec.with_input
            && let Some(height) = self.input_height
        {
            let airs = private_shard_airs(&self.input.clauses, height, &spec)
                .expect("the private formula was validated when the run started");
            let public_values = private_shard_pvs(self.input.clauses.len(), &spec);
            return ShardStatement {
                spec,
                airs,
                public_values,
            };
        }
        let clauses: &[Vec<i32>] = if spec.with_input {
            &self.input.clauses
        } else {
            &[]
        };
        let mut airs = vec![
            LrupProofAir::Input(PaddedInputAir::new(InputAir {
                id_start: self.input_id_start,
                clauses: clauses.to_vec(),
            })),
            LrupProofAir::Derived(DerivedAir),
            LrupProofAir::Hint(HintAir),
            LrupProofAir::Conflict(ConflictAir),
            LrupProofAir::Range(RangeAir),
        ];
        let derived = vec![
            Val::from_u32(spec.id_start),
            Val::from_u32(spec.id_end),
            Val::from_bool(spec.is_final),
        ];
        let other = vec![Val::from_u32(spec.id_start), Val::from_u32(spec.id_end)];
        let mut public_values = vec![vec![], derived, other.clone(), other, vec![]];
        if !spec.with_input {
            airs.remove(0);
            public_values.remove(0);
        }
        ShardStatement {
            spec,
            airs,
            public_values,
        }
    }

    /// Phase A for shard `index` in this formula mode.
    fn commit_shard(
        &self,
        layout: &ShardLayout,
        index: usize,
        trace: &lrup_trace::Trace,
        input_cap: Option<usize>,
    ) -> Result<ShardCommitment, ShardedProveError> {
        match self.mode {
            FormulaMode::Public => {
                commit_shard(&self.input.clauses, self.input_id_start, layout, index, trace)
            }
            FormulaMode::Private => {
                commit_shard_private(&self.input.clauses, input_cap, layout, index, trace)
            }
        }
    }

    /// The end of Phase A in this formula mode.
    fn finish_commit(
        &self,
        layout: &ShardLayout,
        commitments: Vec<ShardCommitment>,
    ) -> Result<ShardedSetup, ShardedProveError> {
        match self.mode {
            FormulaMode::Public => {
                finish_commit(&self.input.clauses, self.input_id_start, layout, commitments)
            }
            FormulaMode::Private => finish_commit_private(&self.input.clauses, layout, commitments),
        }
    }

    /// Phase B for shard `index` in this formula mode.
    fn prove_shard(
        &self,
        setup: &ShardedSetup,
        index: usize,
        trace: &lrup_trace::Trace,
    ) -> Result<lrup_backend_p3::ShardCertificate, ShardedProveError> {
        match self.mode {
            FormulaMode::Public => prove_shard(
                &self.input.clauses,
                self.input_id_start,
                setup,
                index,
                trace,
            ),
            FormulaMode::Private => prove_shard_private(&self.input.clauses, setup, index, trace),
        }
    }
}

/// [`Formula::shard_statement`], for the parity test.
#[doc(hidden)]
pub fn shard_statement_for(proof: &Proof, spec: ShardSpec) -> ShardStatement {
    Formula::of(proof, FormulaMode::Public, None)
        .expect("the public mode accepts every refutation")
        .shard_statement(spec)
}

/// [`Formula::shard_statement`] in the private formula mode (T_input at the formula's own
/// height), for the parity test against lrup's `private_shard_airs` / `private_shard_pvs`.
#[doc(hidden)]
pub fn private_shard_statement_for(
    proof: &Proof,
    spec: ShardSpec,
) -> Result<ShardStatement, PipelineError> {
    Ok(Formula::of(proof, FormulaMode::Private, None)?.shard_statement(spec))
}

/// One pending subtree.
struct Pending {
    start: usize,
    len: usize,
    subtree: Subtree,
}

/// The binary counter's streaming merge rule: two pending subtrees (the left at `start`) merge as
/// soon as they have equal sizes, unless they make the whole tree (the root waits for the end).
const fn merges_now(start: usize, left: usize, right: usize, k: usize) -> bool {
    left == right && !(start == 0 && left + right == k)
}

/// The binary counter's stack shape after `next` leaves of a `k`-shard tree (module docs): what
/// [`Run::push`] holds, recomputed to validate a resumed manifest.
pub fn pending_shape(next: usize, k: usize) -> Vec<(usize, usize)> {
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for i in 0..next {
        stack.push((i, 1));
        while let [.., (ls, ll), (_, rl)] = stack[..]
            && merges_now(ls, ll, rl, k)
        {
            stack.pop();
            stack.pop();
            stack.push((ls, ll + rl));
        }
    }
    stack
}

/// Release the allocator's free pages and, with `measure`, reset the peak (module docs): a
/// stage's start.
fn stage_start(measure: bool) -> (Instant, Option<u64>) {
    release_memory();
    if measure {
        reset_peak_rss();
        (Instant::now(), Some(budget::current_rss()))
    } else {
        (Instant::now(), None)
    }
}

/// The report of a stage begun at `start`, its peak read now.
fn stage_finish(stage: StageKind, start: Instant, rss_before: Option<u64>) -> StageReport {
    StageReport {
        stage,
        elapsed: start.elapsed(),
        rss_before,
        peak_rss: rss_before.map(|_| peak_rss()),
    }
}

/// Phase A's progress line for shard `i` of `n`. The private mode names no id (shard 0's
/// `id_start` is `n + 1`, a secret of `--zk`).
fn log_commit(mode: FormulaMode, i: usize, n: usize, spec: &ShardSpec, elapsed: Duration) {
    match mode {
        FormulaMode::Public => println!(
            "  commit shard {}/{n} ({}..={}) in {elapsed:.3?}",
            i + 1,
            spec.id_start,
            spec.id_end,
        ),
        FormulaMode::Private => println!("  commit shard {}/{n} in {elapsed:.3?}", i + 1),
    }
}

/// A panic payload's message.
fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    payload
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| payload.downcast_ref::<&str>().map(|s| (*s).to_owned()))
        .unwrap_or_else(|| "a panic".into())
}

struct Run<'a> {
    proof: &'a Proof,
    opts: &'a ProveOptions,
    plan: &'a PlanReport,
    on_stage: &'a mut dyn FnMut(&StageReport) -> ControlFlow<()>,
    formula: Arc<Formula>,
    layer: D3Config,
    inner: D3Config,
    checkpoint: Option<CheckpointDir>,
    run: Digest32,
    /// Per-stage RSS: [`ProveOptions::measure_rss`] with one worker (VmHWM is process-wide).
    measure: bool,
    /// One Rayon pool per worker when [`ProveOptions::workers`] > 1; empty otherwise.
    pools: Vec<rayon::ThreadPool>,
    /// Leaves inside the pending stack (and the checkpoint), for [`PipelineError::Interrupted`].
    leaves_done: usize,
}

/// Everything after Phase A and the tower: read-only while the leaves are proved, so the
/// workers share it.
struct Tree {
    setup: ShardedSetup,
    tower: KeyTower,
    tower_id: Digest32,
    hasher: BindingHasher,
    formula_root: [F; DIGEST],
}

/// The binary counter (module docs): the pending stack and the next leaf to push.
struct Counter {
    stack: Vec<Pending>,
    next_shard: usize,
}

impl Tree {
    /// The tower key of the subtree `(start, len)` (a leaf variant's, or its node class's).
    fn key(&self, start: usize, len: usize) -> Result<&ChildKey, PipelineError> {
        if len == 1 {
            return Ok(&self.tower.leaf(start).key);
        }
        self.tower
            .node(start, len)
            .map(|c| &c.key)
            .ok_or_else(|| PipelineError::Mismatch(format!("no tower class for ({start}, {len})")))
    }

    /// The statement of subtree `(start, len)` against Phase A: its binding digests' RFC 6962
    /// root, `(α, β)`, the first and last ids, the flags and the leftmost leaf's preprocessed
    /// root. The terminal sum is bound by the proofs alone (zero at the root).
    fn check_outputs(&self, start: usize, len: usize, statement: &[F]) -> Result<(), String> {
        let o = SubtreeOutputs::from_statement(statement).ok_or("a malformed statement")?;
        let k = self.setup.num_shards();
        let end = start + len;
        if len == 0 || end > k {
            return Err(format!("({start}, {len}) is outside {k} shards"));
        }
        let first = self.setup.specs[start];
        let last = self.setup.specs[end - 1];
        let digest = self
            .hasher
            .root(&self.setup.binding_digests[start..end])
            .expect("a nonempty range");
        let preprocessed = if start == 0 {
            self.formula_root
        } else {
            self.tower
                .leaf(start)
                .circuit
                .as_ref()
                .and_then(|c| c.fixed_preprocessed())
                .map(|c| c.roots()[0])
                .ok_or("the middle leaf has no fixed preprocessed commitment")?
        };
        let checks = [
            ("binding digest", o.binding_digest == digest),
            ("alpha", o.alpha == self.setup.alpha()),
            ("beta", o.beta == self.setup.beta()),
            ("id_start", o.id_start == first.id_start),
            ("id_end", o.id_end == last.id_end),
            ("is_final", o.is_final == (end == k)),
            ("with_input", o.with_input == (start == 0)),
            ("preprocessed root", o.preprocessed_root == preprocessed),
        ];
        match checks.iter().find(|(_, ok)| !ok) {
            Some((name, _)) => Err(format!("its {name} is not Phase A's")),
            None => Ok(()),
        }
    }
}

/// One shard's Phase B and leaf, as a worker returns them: the leaf subtree (verified against
/// its tower key, statement checked against Phase A) and both stages' reports.
struct LeafDone {
    index: usize,
    subtree: Subtree,
    shard: StageReport,
    leaf: StageReport,
}

/// What proving one leaf needs; shared by the workers.
struct LeafProver<'a> {
    formula: Arc<Formula>,
    inner: D3Config,
    layer: D3Config,
    tree: &'a Tree,
    source: &'a TraceSource<'a>,
    measure: bool,
}

impl LeafProver<'_> {
    /// Shard `i`: Phase B, its leaf circuit, the leaf proof. The shard proof is dropped before
    /// the leaf proof runs.
    fn prove(&self, i: usize) -> Result<LeafDone, PipelineError> {
        let leaf_err = |error: String| PipelineError::Leaf { shard: i, error };
        let tree = self.tree;
        let spec = tree.setup.specs[i];

        // Phase B.
        let (t, rss) = stage_start(self.measure);
        let trace = self
            .source
            .shard(spec.id_start..=spec.id_end, spec.with_input);
        let cert = self.formula.prove_shard(&tree.setup, i, &trace)?;
        drop(trace);
        let shard = stage_finish(StageKind::Shard { index: i }, t, rss);

        // The leaf.
        let (t, rss) = stage_start(self.measure);
        let st = self.formula.shard_statement(spec);
        let common = inner_common(st.common(&cert.batch_proof.degree_bits));
        let proof = inner_proof(cert.batch_proof);
        let paths = shard_query_paths(
            &self.inner,
            &st.airs,
            &st.public_values,
            &proof,
            &common,
            &tree.setup.shared,
        )
        .map_err(leaf_err)?;
        let variant = tree.tower.leaf(i);
        let circuit = variant
            .circuit
            .as_ref()
            .ok_or_else(|| leaf_err("the tower retained no circuit".into()))?;
        let commitment = &common
            .preprocessed
            .as_ref()
            .ok_or_else(|| leaf_err("no preprocessed commitment".into()))?
            .commitment;
        let traces = circuit
            .run(&LeafWitness {
                proof: &proof,
                spec,
                shared: (tree.setup.alpha(), tree.setup.beta()),
                preprocessed_commitment: commitment,
                query_paths: &paths,
            })
            .map_err(|e| leaf_err(e.to_string()))?;
        drop((paths, proof, common, st));
        let statement =
            statement_values(&traces).ok_or_else(|| leaf_err("no statement outputs".into()))?;
        tree.check_outputs(i, 1, &statement).map_err(leaf_err)?;
        let layer = prove_layer_with_statement(&self.layer, &circuit.circuit, &traces, &statement)
            .map_err(leaf_err)?;
        drop(traces);
        variant
            .key
            .verifier()
            .verify(&layer.proof, &statement)
            .map_err(|e| leaf_err(format!("the leaf proof fails its tower key: {e:?}")))?;
        let subtree = Subtree {
            proof: Arc::new(layer.proof),
            statement,
        };
        // Its peak read now, before any merge resets it.
        let leaf = stage_finish(StageKind::Leaf { index: i }, t, rss);
        Ok(LeafDone {
            index: i,
            subtree,
            shard,
            leaf,
        })
    }
}

/// The leaf phase's scheduler with several workers.
///
/// `workers` slots bound what runs at once: a worker holds one through a shard's Phase B and
/// leaf, the main thread one through each merge, so at most `workers` stages' working sets
/// coexist (the plan's `PlanReport::total_peak`). A worker takes shard `i` only while
/// `i < accepted + workers`, so at most `workers` finished leaves wait out of order; and only
/// while the main thread is not waiting for a slot, so merges are never starved.
struct Slots {
    state: Mutex<SlotState>,
    changed: Condvar,
    workers: usize,
    num_shards: usize,
}

struct SlotState {
    free: usize,
    main_waiting: bool,
    next_job: usize,
    accepted: usize,
    stop: bool,
}

impl Slots {
    fn new(workers: usize, num_shards: usize, first: usize) -> Self {
        Self {
            state: Mutex::new(SlotState {
                free: workers,
                main_waiting: false,
                next_job: first,
                accepted: first,
                stop: false,
            }),
            changed: Condvar::new(),
            workers,
            num_shards,
        }
    }

    fn lock(&self) -> MutexGuard<'_, SlotState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn wait<'g>(&self, guard: MutexGuard<'g, SlotState>) -> MutexGuard<'g, SlotState> {
        self.changed
            .wait(guard)
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// A worker's next shard, holding a slot; `None` once there is none or the run stops.
    fn take_job(&self) -> Option<usize> {
        let mut s = self.lock();
        loop {
            if s.stop || s.next_job >= self.num_shards {
                return None;
            }
            if s.free > 0 && !s.main_waiting && s.next_job < s.accepted + self.workers {
                s.free -= 1;
                s.next_job += 1;
                return Some(s.next_job - 1);
            }
            s = self.wait(s);
        }
    }

    /// The main thread's slot for a merge, ahead of any worker.
    fn acquire_main(&self) -> SlotGuard<'_> {
        let mut s = self.lock();
        s.main_waiting = true;
        while s.free == 0 {
            s = self.wait(s);
        }
        s.free -= 1;
        s.main_waiting = false;
        SlotGuard(self)
    }

    fn release(&self) {
        self.lock().free += 1;
        self.changed.notify_all();
    }

    fn set_accepted(&self, accepted: usize) {
        self.lock().accepted = accepted;
        self.changed.notify_all();
    }

    fn stop(&self) {
        self.lock().stop = true;
        self.changed.notify_all();
    }
}

/// A held slot, released on drop.
struct SlotGuard<'s>(&'s Slots);

impl Drop for SlotGuard<'_> {
    fn drop(&mut self) {
        self.0.release();
    }
}

impl<'a> Run<'a> {
    fn new(
        proof: &'a Proof,
        opts: &'a ProveOptions,
        plan: &'a PlanReport,
        on_stage: &'a mut dyn FnMut(&StageReport) -> ControlFlow<()>,
        formula: Formula,
    ) -> Result<Self, PipelineError> {
        let layer = D3Config::recursion_layer(opts.layer)
            .map_err(|e| PipelineError::Mismatch(format!("recursion config: {e}")))?;
        if opts.workers == 0 {
            return Err(PipelineError::Mismatch("zero workers".into()));
        }
        let pools = if opts.workers > 1 {
            let threads = (rayon::current_num_threads() / opts.workers).max(1);
            (0..opts.workers)
                .map(|w| {
                    rayon::ThreadPoolBuilder::new()
                        .num_threads(threads)
                        .thread_name(move |t| format!("lrup-worker-{w}-{t}"))
                        .build()
                        .map_err(|e| PipelineError::Mismatch(format!("worker pool: {e}")))
                })
                .collect::<Result<_, _>>()?
        } else {
            Vec::new()
        };
        let checkpoint = opts
            .checkpoint
            .as_deref()
            .map(CheckpointDir::open)
            .transpose()?;
        let run = run_digest(
            &proof_digest(proof),
            opts.mode,
            opts.input_cap,
            &opts.layer,
            &opts.outer,
            &plan.caps,
            &plan.id_ends(),
        );
        Ok(Self {
            proof,
            opts,
            plan,
            on_stage,
            formula: Arc::new(formula),
            layer,
            inner: D3Config::lrup_inner(),
            checkpoint,
            run,
            measure: opts.measure_rss && opts.workers == 1,
            pools,
            leaves_done: 0,
        })
    }

    fn start(&self) -> (Instant, Option<u64>) {
        stage_start(self.measure)
    }

    fn report(
        &mut self,
        stage: StageKind,
        start: Instant,
        rss_before: Option<u64>,
    ) -> Result<(), PipelineError> {
        self.emit(&stage_finish(stage, start, rss_before))
    }

    fn emit(&mut self, report: &StageReport) -> Result<(), PipelineError> {
        match (self.on_stage)(report) {
            ControlFlow::Continue(()) => Ok(()),
            ControlFlow::Break(()) => Err(PipelineError::Interrupted {
                next_shard: self.leaves_done,
            }),
        }
    }

    fn execute(mut self) -> Result<PipelineOutput, PipelineError> {
        let (tree, mut counter) = self.phase_a_and_tower()?;
        let k = tree.setup.num_shards();
        let source = TraceSource::new(self.proof);
        if self.pools.is_empty() {
            for i in counter.next_shard..k {
                let done = self.leaf_prover(&tree, &source).prove(i)?;
                self.accept(&tree, &mut counter, done, None)?;
            }
        } else {
            self.leaves_parallel(&tree, &mut counter, &source)?;
        }
        drop(source);
        // The remaining stack (sizes strictly decreasing), merged from the top; the last merge
        // is the root. `K = 1`: a root over the one leaf.
        let root = if k == 1 {
            let only = counter.stack.pop().expect("one leaf");
            self.make_root(&tree, &[&only.subtree])?
        } else {
            loop {
                let right = counter.stack.pop().expect("two pending");
                let left = counter.stack.pop().expect("two pending");
                match self.merge(&tree, left, right)? {
                    Merged::Root(root) => break root,
                    Merged::Inner(p) => counter.stack.push(p),
                }
            }
        };
        let statement = RootOutputs::from_statement(&root.statement)
            .ok_or_else(|| PipelineError::Mismatch("the root statement is malformed".into()))?;
        let expected = RootOutputs {
            formula_root: tree.formula_root,
            n: u32::try_from(self.formula.input.clauses.len())
                .map_err(|_| PipelineError::Mismatch("too many clauses".into()))?,
            num_shards: u32::try_from(k).map_err(|_| PipelineError::Mismatch("K".into()))?,
        };
        if statement != expected {
            // `--zk`: the formula root and `n` are secret; name no value.
            return Err(PipelineError::Mismatch(if self.opts.mode.is_zk() {
                "the root's statement is not the formula's".into()
            } else {
                format!("the root outputs {statement:?}, the formula says {expected:?}")
            }));
        }
        let header = *tree.tower.header();
        let input_degree_bits = tree.tower.input_degree_bits();
        let (proof, zk) = match self.opts.mode {
            OutputMode::Snark => {
                let proof = Arc::try_unwrap(root.proof).map_err(|_| {
                    PipelineError::Mismatch("the root proof is still shared".into())
                })?;
                (OutputProof::Snark(proof), None)
            }
            OutputMode::Zk => {
                // The wrap's key from the tower (as the verifier recomputes it), then drop the
                // tower's circuits: the wrap is the largest stage.
                let wrap_verifier = tree.tower.wrap_verifier(&self.opts.outer)?;
                let root_key: ChildKey = tree.tower.root_key().clone();
                let Tree { tower, setup, .. } = tree;
                drop(tower);
                drop(setup);
                let (t, rss) = self.start();
                let prover = WrapProver::new(&root_key, &self.opts.outer)?;
                if prover.verifier() != &wrap_verifier {
                    return Err(PipelineError::Mismatch(
                        "the wrap prover's key is not the tower's".into(),
                    ));
                }
                // A fresh OS salt; the wrap checks its outputs against the native commitment.
                let wrapped = prover.prove(&root)?;
                drop(prover);
                // The prover's own checks: the proof verifies against the tower's wrap key with
                // exactly the public statement, which is the native mirror of the commitment to
                // the root's (formula root, `n`) under the opening, and `K`.
                wrap_verifier.verify(&wrapped.proof, &wrapped.statement)?;
                let opening = wrapped.opening;
                let zk_statement = ZkStatement {
                    formula_commitment: opening.commitment(&statement.formula_root),
                    num_shards: statement.num_shards,
                };
                if opening.n != statement.n || wrapped.statement != zk_statement {
                    return Err(PipelineError::Mismatch(
                        "the wrap's statement is not the commitment to the root's".into(),
                    ));
                }
                self.report(StageKind::Wrap, t, rss)?;
                let zk = ZkOutput {
                    header: ZkHeader {
                        tower: header,
                        input_degree_bits,
                    },
                    statement: zk_statement,
                    opening,
                };
                (OutputProof::Zk(wrapped.proof), Some(zk))
            }
        };
        if let Some(dir) = &self.checkpoint {
            dir.clear()?;
        }
        Ok(PipelineOutput {
            mode: self.opts.mode,
            header,
            statement,
            proof,
            zk,
        })
    }

    fn leaf_prover<'t>(&self, tree: &'t Tree, source: &'t TraceSource<'t>) -> LeafProver<'t> {
        LeafProver {
            formula: Arc::clone(&self.formula),
            inner: self.inner.clone(),
            layer: self.layer.clone(),
            tree,
            source,
            measure: self.measure,
        }
    }

    /// Take leaf `done` (the next in shard order): report its shard, push it (merging), persist
    /// the stack, report the leaf. A stop requested at the shard report drops the leaf, as it
    /// would have before the leaf ran.
    fn accept(
        &mut self,
        tree: &Tree,
        counter: &mut Counter,
        done: LeafDone,
        slots: Option<&Slots>,
    ) -> Result<(), PipelineError> {
        debug_assert_eq!(done.index, counter.next_shard);
        self.emit(&done.shard)?;
        self.push(tree, counter, done.subtree, slots)?;
        counter.next_shard += 1;
        self.save_progress(tree, counter)?;
        self.leaves_done = counter.next_shard;
        self.emit(&done.leaf)
    }

    /// The leaves with several workers ([`Slots`]): each worker, on its own Rayon
    /// pool, proves shards (Phase B and leaf) in shard order as slots allow; this thread takes
    /// them back in order, merges and checkpoints. On an error or a stop the workers finish
    /// their current shard and exit.
    fn leaves_parallel(
        &mut self,
        tree: &Tree,
        counter: &mut Counter,
        source: &TraceSource<'_>,
    ) -> Result<(), PipelineError> {
        let k = tree.setup.num_shards();
        let slots = Slots::new(self.pools.len(), k, counter.next_shard);
        let pools = std::mem::take(&mut self.pools);
        let prover = self.leaf_prover(tree, source);
        let result = std::thread::scope(|scope| {
            let (tx, rx) = mpsc::channel::<(usize, Result<LeafDone, PipelineError>)>();
            let (prover, slots_ref) = (&prover, &slots);
            for pool in &pools {
                let tx = tx.clone();
                scope.spawn(move || {
                    while let Some(i) = slots_ref.take_job() {
                        let done = pool.install(|| {
                            catch_unwind(AssertUnwindSafe(|| prover.prove(i))).unwrap_or_else(|p| {
                                Err(PipelineError::Leaf {
                                    shard: i,
                                    error: format!("panicked: {}", panic_message(&*p)),
                                })
                            })
                        });
                        slots_ref.release();
                        if tx.send((i, done)).is_err() {
                            break;
                        }
                    }
                });
            }
            drop(tx);
            let mut ready = BTreeMap::new();
            let result = (|| {
                while counter.next_shard < k {
                    let (i, done) = rx.recv().map_err(|_| {
                        PipelineError::Mismatch("the workers stopped before the last leaf".into())
                    })?;
                    ready.insert(i, done?);
                    while let Some(done) = ready.remove(&counter.next_shard) {
                        self.accept(tree, counter, done, Some(slots_ref))?;
                        slots_ref.set_accepted(counter.next_shard);
                    }
                }
                Ok(())
            })();
            slots_ref.stop();
            result
        });
        self.pools = pools;
        result
    }

    // -----------------------------------------------------------------------------------------
    // Phase A, the tower, resume

    /// Phase A on the worker pools: each worker commits shards (in index order, as they come),
    /// then the bindings are combined in shard order. The same setup as `commit_shards`.
    fn phase_a_parallel(&self, layout: &ShardLayout) -> Result<ShardedSetup, PipelineError> {
        let (clauses, input_id_start) = (&self.formula.input.clauses, self.formula.input_id_start);
        let formula = &*self.formula;
        let input_cap = self.opts.input_cap;
        let specs = commit_specs(clauses, input_id_start, layout)?;
        let n = specs.len();
        let source = TraceSource::new(self.proof);
        let next = AtomicUsize::new(0);
        let failed = AtomicBool::new(false);
        let done: Mutex<Vec<Option<Result<ShardCommitment, ShardedProveError>>>> =
            Mutex::new((0..n).map(|_| None).collect());
        std::thread::scope(|scope| {
            for pool in &self.pools {
                let (specs, source, next, failed, done) = (&specs, &source, &next, &failed, &done);
                scope.spawn(move || {
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= n || failed.load(Ordering::Relaxed) {
                            break;
                        }
                        let spec = specs[i];
                        let t = Instant::now();
                        let r = pool.install(|| {
                            release_memory();
                            let trace = source.shard(spec.id_start..=spec.id_end, spec.with_input);
                            formula.commit_shard(layout, i, &trace, input_cap)
                        });
                        if r.is_err() {
                            failed.store(true, Ordering::Relaxed);
                        } else {
                            log_commit(formula.mode, i, n, &spec, t.elapsed());
                        }
                        done.lock().unwrap_or_else(PoisonError::into_inner)[i] = Some(r);
                    }
                });
            }
        });
        let mut commitments = Vec::with_capacity(n);
        for (i, r) in done
            .into_inner()
            .unwrap_or_else(PoisonError::into_inner)
            .into_iter()
            .enumerate()
        {
            match r {
                Some(r) => commitments.push(r?),
                // Skipped after another shard failed; that error comes first.
                None if failed.load(Ordering::Relaxed) => continue,
                None => {
                    return Err(PipelineError::Mismatch(format!(
                        "phase A: shard {i} was never committed"
                    )));
                }
            }
        }
        Ok(formula.finish_commit(layout, commitments)?)
    }

    /// Phase A on this thread, shard by shard, in the run's formula mode (the public mode is
    /// lrup's `commit_shards`).
    fn phase_a_sequential(&self, layout: &ShardLayout) -> Result<ShardedSetup, PipelineError> {
        let formula = &*self.formula;
        let source = TraceSource::new(self.proof);
        if formula.mode == FormulaMode::Public {
            return Ok(commit_shards(
                &formula.input.clauses,
                formula.input_id_start,
                layout,
                |spec| source.shard(spec.id_start..=spec.id_end, spec.with_input),
            )?);
        }
        // Private mode: lrup's `commit_shards_private` logs each shard's ids (shard 0's
        // `id_start` is `n + 1`), so the shards are committed here instead.
        let specs = commit_specs(&formula.input.clauses, formula.input_id_start, layout)?;
        let n = specs.len();
        let mut commitments = Vec::with_capacity(n);
        for (i, spec) in specs.iter().enumerate() {
            let t = Instant::now();
            let trace = source.shard(spec.id_start..=spec.id_end, spec.with_input);
            commitments.push(formula.commit_shard(layout, i, &trace, self.opts.input_cap)?);
            log_commit(formula.mode, i, n, spec, t.elapsed());
        }
        Ok(formula.finish_commit(layout, commitments)?)
    }

    fn phase_a_and_tower(&mut self) -> Result<(Tree, Counter), PipelineError> {
        let caps = self.plan.caps;
        let layout = ShardLayout::from_cap_plan(&self.plan.plan);
        let specs = shard_specs(self.formula.input.id_start, &layout.id_ends)
            .map_err(|e| PipelineError::Shard(e.into()))?;
        let bus_layout = statement_bus_layout(&self.formula.input)
            .map_err(|e| PipelineError::Mismatch(format!("bus layout: {e:?}")))?;

        let restored = match &self.checkpoint {
            Some(dir) => dir.load_phase_a(&self.run)?,
            None => None,
        };
        let resumed = restored.is_some();
        let (t, rss) = self.start();
        let setup = match restored {
            Some(record) => record.into_setup(specs, &caps, bus_layout, |spec| {
                self.formula.shard_statement(*spec).public_values
            })?,
            None => {
                let setup = if self.pools.is_empty() {
                    self.phase_a_sequential(&layout)?
                } else {
                    self.phase_a_parallel(&layout)?
                };
                if setup.specs != specs || setup.shared.layout != bus_layout {
                    return Err(PipelineError::Mismatch(
                        "Phase A's specs or bus layout differ from the formula's".into(),
                    ));
                }
                if let Some(dir) = &self.checkpoint {
                    dir.save_phase_a(&PhaseA::of(self.run, &caps, &setup))?;
                }
                setup
            }
        };
        let k = setup.num_shards();
        if !resumed {
            self.report(StageKind::PhaseA { num_shards: k }, t, rss)?;
        }

        // The header from the bindings' degree bits (non-hiding: log2 of each padded height).
        let input_degree_bits = self.formula.input_degree_bits();
        let line = |bits: &[usize], i: usize| -> Result<LineDegreeBits, PipelineError> {
            let expected =
                [caps.derived, caps.hint, caps.conflict].map(|c| c.trailing_zeros() as usize);
            match *bits {
                [d, h, c, range] if [d, h, c] == expected && range == RANGE_BITS => {
                    Ok(LineDegreeBits {
                        derived: d,
                        hint: h,
                        conflict: c,
                    })
                }
                _ => Err(PipelineError::Mismatch(format!(
                    "shard {i}'s degree bits {bits:?} are not the caps' {expected:?} + T_range"
                ))),
            }
        };
        let b0 = &setup.bindings[0].degree_bits;
        if b0.first() != Some(&input_degree_bits) {
            return Err(PipelineError::Mismatch(format!(
                "shard 0's T_input has degree bits {:?}, the formula's are {input_degree_bits}",
                b0.first()
            )));
        }
        let shard0 = line(&b0[1..], 0)?;
        let middle = (1..k)
            .map(|i| line(&setup.bindings[i].degree_bits, i))
            .collect::<Result<Vec<_>, _>>()?;
        if middle.windows(2).any(|w| w[0] != w[1]) {
            return Err(PipelineError::Mismatch(
                "middle shards differ in shape".into(),
            ));
        }
        let header = TowerHeader {
            num_shards: k,
            shard0,
            middle: middle.first().copied(),
        };

        // The formula root, from the formula alone, and Phase A's agreement with it. Private
        // mode: lrup's `private_formula_commitment`, what `check_formula` recomputes.
        let formula_root = match self.formula.mode {
            FormulaMode::Public => {
                let st0 = self.formula.shard_statement(setup.specs[0]);
                let common = st0.common(b0);
                common
                    .preprocessed
                    .as_ref()
                    .expect("shard 0 has preprocessed columns")
                    .commitment
                    .roots()[0]
            }
            FormulaMode::Private => {
                private_formula_root(&self.formula.input.clauses, input_degree_bits, [
                    shard0.derived,
                    shard0.hint,
                    shard0.conflict,
                ])
                .map_err(|e| PipelineError::PrivateFormula(e.to_string()))?
            }
        };
        if setup.bindings[0]
            .preprocessed_commitment
            .as_ref()
            .map(|c| c.roots()[0])
            != Some(formula_root)
        {
            return Err(PipelineError::Mismatch(
                "Phase A's shard-0 preprocessed commitment is not the formula's".into(),
            ));
        }

        let (t, rss) = self.start();
        let tower = KeyTower::derive_in(
            self.formula.mode,
            &header,
            input_degree_bits,
            &self.layer,
            Retain::Circuits,
        )?;
        let classes = tower.nodes().len() + 1;
        self.report(StageKind::Tower { classes }, t, rss)?;
        let tower_id = tower_digest(&self.run, &header, input_degree_bits, &setup.bindings_root);

        let tree = Tree {
            setup,
            tower,
            tower_id,
            hasher: BindingHasher::new(),
            formula_root,
        };
        let mut counter = Counter {
            stack: Vec::new(),
            next_shard: 0,
        };
        if resumed {
            self.resume(&tree, &mut counter)?;
        }
        Ok((tree, counter))
    }

    /// Restore the pending stack (module docs of [`crate::checkpoint`]).
    fn resume(&mut self, tree: &Tree, counter: &mut Counter) -> Result<(), PipelineError> {
        let (t, rss) = self.start();
        let dir = self
            .checkpoint
            .as_ref()
            .expect("resuming from a checkpoint");
        let Some(state) = dir.load_state(&tree.tower_id)? else {
            return Ok(());
        };
        let k = tree.setup.num_shards();
        if state.next_shard > k || state.stack != pending_shape(state.next_shard, k) {
            return Err(CheckpointError::Invalid(format!(
                "a stack {:?} after {} of {k} leaves",
                state.stack, state.next_shard
            ))
            .into());
        }
        let mut stack = Vec::with_capacity(state.stack.len());
        for &(start, len) in &state.stack {
            let record = dir.load_subtree(&tree.tower_id, start, len)?;
            let subtree = Subtree {
                proof: Arc::new(record.proof),
                statement: record.statement,
            };
            let key = tree.key(start, len)?;
            key.verifier()
                .verify(&subtree.proof, &subtree.statement)
                .map_err(|e| {
                    CheckpointError::Invalid(format!(
                        "subtree ({start}, {len}) does not verify against its tower key: {e:?}"
                    ))
                })?;
            tree.check_outputs(start, len, &subtree.statement)
                .map_err(|e| CheckpointError::Invalid(format!("subtree ({start}, {len}): {e}")))?;
            stack.push(Pending {
                start,
                len,
                subtree,
            });
        }
        counter.stack = stack;
        counter.next_shard = state.next_shard;
        self.leaves_done = state.next_shard;
        let pending = counter.stack.len();
        self.report(
            StageKind::Resumed {
                next_shard: state.next_shard,
                pending,
            },
            t,
            rss,
        )
    }

    // -----------------------------------------------------------------------------------------
    // Nodes

    /// Push leaf `counter.next_shard` and merge while the top two are equal-sized and not the
    /// whole tree; with `slots`, each merge holds a slot.
    fn push(
        &mut self,
        tree: &Tree,
        counter: &mut Counter,
        leaf: Subtree,
        slots: Option<&Slots>,
    ) -> Result<(), PipelineError> {
        let k = tree.setup.num_shards();
        counter.stack.push(Pending {
            start: counter.next_shard,
            len: 1,
            subtree: leaf,
        });
        while let [.., l, r] = &counter.stack[..]
            && merges_now(l.start, l.len, r.len, k)
        {
            let right = counter.stack.pop().expect("two pending");
            let left = counter.stack.pop().expect("two pending");
            let slot = slots.map(Slots::acquire_main);
            let merged = self.merge(tree, left, right)?;
            drop(slot);
            match merged {
                Merged::Inner(p) => counter.stack.push(p),
                Merged::Root(_) => unreachable!("the whole tree is merged after the last leaf"),
            }
        }
        Ok(())
    }

    fn merge(
        &mut self,
        tree: &Tree,
        left: Pending,
        right: Pending,
    ) -> Result<Merged, PipelineError> {
        let k = tree.setup.num_shards();
        let (start, len) = (left.start, left.len + right.len);
        if right.start != start + left.len
            || lrup_backend_p3::binding_tree::split_point(len) != left.len
        {
            return Err(PipelineError::Mismatch(format!(
                "({start}, {}) + ({}, {}) is not an RFC 6962 node",
                left.len, right.start, right.len
            )));
        }
        if start == 0 && len == k {
            return Ok(Merged::Root(
                self.make_root(tree, &[&left.subtree, &right.subtree])?,
            ));
        }
        let (t, rss) = self.start();
        let class = tree.tower.node(start, len).ok_or_else(|| {
            PipelineError::Mismatch(format!("no tower class for ({start}, {len})"))
        })?;
        let circuit = class
            .circuit
            .as_ref()
            .ok_or_else(|| PipelineError::Mismatch("the tower retained no circuit".into()))?;
        let proved = circuit.prove(&self.layer, &[&left.subtree, &right.subtree])?;
        class
            .key
            .verifier()
            .verify(&proved.subtree.proof, &proved.subtree.statement)
            .map_err(|e| {
                PipelineError::Mismatch(format!("node ({start}, {len}) fails its tower key: {e:?}"))
            })?;
        tree.check_outputs(start, len, &proved.subtree.statement)
            .map_err(|e| PipelineError::Mismatch(format!("node ({start}, {len}): {e}")))?;
        drop((left, right));
        self.report(StageKind::Node { start, len }, t, rss)?;
        Ok(Merged::Inner(Pending {
            start,
            len,
            subtree: proved.subtree,
        }))
    }

    fn make_root(&mut self, tree: &Tree, children: &[&Subtree]) -> Result<Subtree, PipelineError> {
        let (t, rss) = self.start();
        let root = tree.tower.root();
        let circuit = root
            .circuit
            .as_ref()
            .ok_or_else(|| PipelineError::Mismatch("the tower retained no root circuit".into()))?;
        let proved = circuit.prove(&self.layer, children)?;
        root.key
            .verifier()
            .verify(&proved.subtree.proof, &proved.subtree.statement)
            .map_err(|e| PipelineError::Mismatch(format!("the root fails its tower key: {e:?}")))?;
        self.report(StageKind::Root, t, rss)?;
        Ok(proved.subtree)
    }

    // -----------------------------------------------------------------------------------------
    // Checkpoints

    /// Persist the stack after a leaf: new subtree files, then the manifest, then remove the
    /// files of merged entries.
    fn save_progress(&self, tree: &Tree, counter: &Counter) -> Result<(), PipelineError> {
        let Some(dir) = &self.checkpoint else {
            return Ok(());
        };
        let before = dir.load_state(&tree.tower_id).ok().flatten();
        let old: Vec<(usize, usize)> = before.map(|s| s.stack).unwrap_or_default();
        let now: Vec<(usize, usize)> = counter.stack.iter().map(|p| (p.start, p.len)).collect();
        for p in &counter.stack {
            if !old.contains(&(p.start, p.len)) {
                dir.save_subtree_ref(&SubtreeRecordRef {
                    tower: &tree.tower_id,
                    start: p.start,
                    len: p.len,
                    statement: &p.subtree.statement,
                    proof: &p.subtree.proof,
                })?;
            }
        }
        dir.save_state(&State {
            tower: tree.tower_id,
            next_shard: counter.next_shard,
            stack: now.clone(),
        })?;
        for (start, len) in old {
            if !now.contains(&(start, len)) {
                dir.remove_subtree(start, len)?;
            }
        }
        Ok(())
    }
}

enum Merged {
    Inner(Pending),
    Root(Subtree),
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Duration;

    use super::{Formula, PipelineError, Slots};
    use crate::FormulaMode;
    use crate::budget::{self, BudgetError, Sizing};
    use crate::{OutputMode, pipeline::ShardCaps};
    use lrup_backend_p3::{LrupProofAir, ShardSpec};
    use p3_field::PrimeCharacteristicRing;

    /// lrup's private-formula test refutation: 8 clauses of 3 literals (24 T_input rows).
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

    /// TINY with every id (and hint) one higher: input ids start at 2.
    const TINY_FROM_2: &str = "\
p cnf 4 8
2 1 2 -3 0
3 -1 -2 3 0
4 2 3 -4 0
5 -2 -3 4 0
6 -1 -3 -4 0
7 1 3 4 0
8 -1 2 4 0
9 1 -2 -4 0
10 1 2 0 2 7 4 0
11 1 3 0 10 9 7 0
12 1 0 11 10 5 9 0
13 2 0 12 8 6 4 0
14 0 12 13 3 5 6 0
";

    fn private_err(r: Result<Formula, PipelineError>) -> String {
        match r {
            Err(PipelineError::PrivateFormula(e)) => e,
            Err(e) => panic!("refused for another reason: {e}"),
            Ok(_) => panic!("accepted"),
        }
    }

    /// `--zk`'s formula checks, before any planning or proving: input ids from 1, no zero
    /// literal (any nonzero literal, a variable index far above 2^20 included, is accepted), a
    /// valid T_input cap within the 2^31 domain bound (and none in SNARK mode); the
    /// private T_input height `(24 + 1).next_power_of_two() = 32`; shard 0's statement is lrup's
    /// private one (T_input with `[n]`, `PrivateRangeAir`), every other shard's the public one.
    #[test]
    fn private_formula_checks_and_statement() {
        let tiny = lrup_core::parse_lrup(TINY);
        let f = Formula::of(&tiny, FormulaMode::Private, None).unwrap();
        assert_eq!((f.input_height, f.input_degree_bits()), (Some(32), 5));
        let capped = Formula::of(&tiny, FormulaMode::Private, Some(128)).unwrap();
        assert_eq!(capped.input_degree_bits(), 7);
        assert!(private_err(Formula::of(&tiny, FormulaMode::Private, Some(16))).contains("below"));
        assert!(
            private_err(Formula::of(&tiny, FormulaMode::Private, Some(48)))
                .contains("not a power of two")
        );
        assert!(
            private_err(Formula::of(&tiny, FormulaMode::Public, Some(64))).contains("--zk")
        );
        // The verifier's bound on the (untrusted) T_input height is the prover's too: the
        // domain bound 2^31, not a formula-size cap (2^26, a formula of ~54M literals, passes).
        let max = crate::keys::MAX_INPUT_DEGREE_BITS;
        assert_eq!(max, 31);
        assert!(Formula::of(&tiny, FormulaMode::Private, Some(1 << 26)).is_ok());
        assert!(Formula::of(&tiny, FormulaMode::Private, Some(1 << max)).is_ok());
        assert!(
            private_err(Formula::of(&tiny, FormulaMode::Private, Some(1 << (max + 1))))
                .contains("above")
        );
        let public = Formula::of(&tiny, FormulaMode::Public, None).unwrap();
        assert_eq!(public.input_height, None);

        let shifted = lrup_core::parse_lrup(TINY_FROM_2);
        assert!(Formula::of(&shifted, FormulaMode::Public, None).is_ok());
        assert!(
            private_err(Formula::of(&shifted, FormulaMode::Private, None))
                .contains("must start at 1")
        );
        let mut zero = tiny.clone();
        zero.inputs[2].lits[1] = 0;
        assert!(
            private_err(Formula::of(&zero, FormulaMode::Private, None))
                .contains("input clause 3 has a zero literal")
        );
        for lit in [(1 << 20) + 1, -3_000_001, i32::MAX, -i32::MAX] {
            let mut wide = tiny.clone();
            wide.inputs[2].lits[1] = lit;
            assert!(
                Formula::of(&wide, FormulaMode::Private, None).is_ok(),
                "literal {lit}"
            );
        }

        let shard0 = ShardSpec {
            id_start: 9,
            id_end: 11,
            is_final: false,
            with_input: true,
        };
        let st = f.shard_statement(shard0);
        assert!(matches!(st.airs[0], LrupProofAir::PrivateInput(_)));
        assert!(matches!(st.airs[4], LrupProofAir::PrivateRange(_)));
        assert_eq!(st.public_values[0], vec![crate::config::F::from_usize(8)]);
        assert_eq!(st.public_values[1..], public.shard_statement(shard0).public_values[1..]);
        let middle = ShardSpec {
            id_start: 12,
            id_end: 13,
            is_final: true,
            with_input: false,
        };
        let (a, b) = (f.shard_statement(middle), public.shard_statement(middle));
        assert_eq!(a.airs.len(), 4);
        assert!(matches!(a.airs[3], LrupProofAir::Range(_)));
        assert_eq!(a.public_values, b.public_values);
    }

    /// The planner in `--zk` mode reports (and models) shard 0 at the private T_input height, or
    /// at the cap; a cap is refused in SNARK mode or when it does not hold the formula.
    #[test]
    fn plan_uses_the_private_input_height() {
        let tiny = lrup_core::parse_lrup(TINY);
        let sizing = Sizing {
            budget: None,
            caps: Some(ShardCaps::from_log2(4, 4, 4)),
        };
        let snark = budget::plan_for(&tiny, &sizing, OutputMode::Snark, None, 0).unwrap();
        let zk = budget::plan_for(&tiny, &sizing, OutputMode::Zk, None, 0).unwrap();
        let zk_cap = budget::plan_for(&tiny, &sizing, OutputMode::Zk, Some(1 << 9), 0).unwrap();
        assert_eq!(snark.plan.padded_input_rows(), 32);
        assert_eq!(zk.plan.padded_input_rows(), 32);
        assert_eq!(zk_cap.plan.padded_input_rows(), 1 << 9);
        assert_eq!(snark.id_ends(), zk.id_ends(), "the formula mode does not move the cuts");
        let shard0 = |p: &budget::PlanReport| {
            p.stages
                .iter()
                .find(|s| s.stage == budget::Stage::Shard0)
                .unwrap()
                .working
        };
        assert!(shard0(&zk) > shard0(&snark), "the private T_input is wider");
        assert!(shard0(&zk_cap) > shard0(&zk));
        assert!(matches!(
            budget::plan_for(&tiny, &sizing, OutputMode::Snark, Some(1 << 9), 0),
            Err(BudgetError::InputCap(_))
        ));
        assert!(matches!(
            budget::plan_for(&tiny, &sizing, OutputMode::Zk, Some(16), 0),
            Err(BudgetError::InputCap(_))
        ));
    }

    /// The scheduler with simulated jobs: never more than `W` stages at once (merges
    /// included), shards taken in order and never more than `W` ahead of the accepted ones,
    /// every shard exactly once, and a stop ends the workers.
    #[test]
    fn slots_bound_concurrency_and_lookahead() {
        for (workers, k, first) in [(1, 6, 0), (2, 9, 0), (3, 17, 0), (4, 11, 5), (3, 2, 0)] {
            let slots = Slots::new(workers, k, first);
            let running = AtomicUsize::new(0);
            let most = AtomicUsize::new(0);
            let enter = || {
                let now = running.fetch_add(1, Ordering::SeqCst) + 1;
                most.fetch_max(now, Ordering::SeqCst);
            };
            let leave = || running.fetch_sub(1, Ordering::SeqCst);
            let accepted_at_take = std::sync::Mutex::new(Vec::new());
            std::thread::scope(|scope| {
                let (tx, rx) = std::sync::mpsc::channel();
                for w in 0..workers {
                    let tx = tx.clone();
                    let (slots, accepted_at_take) = (&slots, &accepted_at_take);
                    scope.spawn(move || {
                        while let Some(i) = slots.take_job() {
                            accepted_at_take
                                .lock()
                                .unwrap()
                                .push((i, slots.lock().accepted));
                            enter();
                            // Uneven job lengths, so leaves finish out of order.
                            std::thread::sleep(Duration::from_millis(((i * 7 + w) % 5) as u64));
                            leave();
                            slots.release();
                            tx.send(i).unwrap();
                        }
                    });
                }
                drop(tx);
                let mut ready = std::collections::BTreeSet::new();
                let mut next = first;
                while next < k {
                    ready.insert(rx.recv().unwrap());
                    while ready.remove(&next) {
                        if next % 2 == 1 {
                            // A merge holds a slot.
                            let slot = slots.acquire_main();
                            enter();
                            std::thread::sleep(Duration::from_millis(2));
                            leave();
                            drop(slot);
                        }
                        next += 1;
                        slots.set_accepted(next);
                    }
                }
                slots.stop();
                assert!(rx.recv().is_err(), "the workers exit after the last shard");
            });
            assert!(most.load(Ordering::SeqCst) <= workers, "W {workers}");
            let mut taken = accepted_at_take.into_inner().unwrap();
            assert!(
                taken.iter().all(|&(i, acc)| i < acc + workers),
                "W {workers}"
            );
            taken.sort_unstable();
            let shards: Vec<usize> = taken.iter().map(|&(i, _)| i).collect();
            assert_eq!(shards, (first..k).collect::<Vec<_>>());
            assert_eq!(slots.lock().free, workers);
        }

        // A stop releases workers waiting for the window.
        let slots = Slots::new(2, 10, 0);
        std::thread::scope(|scope| {
            let a = slots.take_job();
            let b = slots.take_job();
            assert_eq!((a, b), (Some(0), Some(1)));
            slots.release();
            slots.release();
            let waiter = scope.spawn(|| slots.take_job());
            std::thread::sleep(Duration::from_millis(20));
            slots.stop();
            assert_eq!(waiter.join().unwrap(), None);
        });
    }
}
