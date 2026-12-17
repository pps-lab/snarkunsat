//! The per-worker memory budget of the streaming prover.
//!
//! # Model
//!
//! One worker runs, one after another: Phase A (commit every shard), the key tower, then per shard
//! the shard prover (Phase B) and its leaf, the aggregation nodes as the binary counter merges,
//! the root and, with `--zk`, the wrap ([`crate::pipeline`]). Its peak is the largest
//! **stage working set** plus what is **held** alongside it:
//!
//! | stage | working set | held alongside |
//! |---|---|---|
//! | shard prover (shard 0, middle) | lrup's [`CostModel`] (`capped_shard_bytes`, its headroom included) | resident + tower circuits + pending stack |
//! | tower derivation | [`StageModel::tower_build`] | resident |
//! | leaf | [`StageModel::leaf`] × [`leaf_scale`] | resident + tower + pending + one inner proof |
//! | node / root | [`StageModel::node`] | resident + tower + pending (both children included) |
//! | wrap (`--zk`) | [`StageModel::wrap`] | resident + the root proof (the tower is dropped first) |
//!
//! *Resident* is what the process holds before proving (the parsed refutation, chiefly: the
//! caller measures it, [`current_rss`]). The pending stack holds at most `⌊log2 K⌋ + 1` subtree
//! proofs, plus the one being produced. The tower retains two leaf circuits and one node circuit
//! per subtree class ([`tower_classes`], `O(log K)`).
//!
//! The leaf, node and wrap constants are measured working sets (VmHWM minus the RSS before the
//! stage, `tests/pipeline.rs`, mimalloc) at the hole7 fixture shapes under the recursion
//! parameters 2/175/22 (`FriParams::RECURSION_PROVISIONAL`) and 32 threads. How they scale:
//! - **leaf**: its Poseidon2 table is set by the Merkle paths of the inner proof, whose depth is
//!   the tallest inner LDE (T_range's 2^20 rows plus the inner blowup at the fixtures). The
//!   shard-0 leaf fills 98.6% of its 2^16-row table there, so any taller inner table moves it to
//!   the next power of two: [`leaf_scale`] doubles the working set per power of two of
//!   (table rows ∝ depth), a step model, conservative between steps;
//! - **node**: verifies two recursion-layer proofs whose shape is fixed by the layer parameters
//!   and the child circuits; it does not grow with `K` or the shard shape until a leaf table
//!   doubles (then its verifier gains about one Merkle level, a few percent). Constant here;
//! - **wrap**: a function of the root key's shape alone (tables padded to 512, fixed heights);
//!   constant.
//!
//! Recheck all three at a production shape. Every stage constant carries
//! [`StageModel::headroom`] on top.
//!
//! **`--zk`** proves shard 0 with the private formula: its shard prover is predicted with lrup's
//! `private_cost_model` (T_input 14 base columns wide instead of 11) at the private T_input
//! height (`lrup_shard::private_input_height`, or the run's T_input cap), which is also the
//! T_input height the plan reports. The recursion stage constants were measured on the public
//! formula; the private shard-0 leaf verifies a slightly wider T_input (7 preprocessed columns,
//! more constraints, one COPY interaction) and is assumed to fit the same leaf constant (not
//! measured).
//!
//! # Planning
//!
//! [`plan`] cuts the refutation with fixed per-table caps (`lrup_shard::plan_caps`), which the key
//! tower needs (one middle shape). Given only a budget it searches the caps: every combination of
//! power-of-two caps whose shard-0 prediction fits what the budget leaves after the held bytes,
//! fewest shards first (ties: the smaller shard peak). It refuses a budget below the leaf, node or
//! (with `--zk`) wrap minimum with [`BudgetError::BelowStageMinimum`], naming the minimum, even
//! when the shard prover alone would fit.

use std::fmt;

use lrup_air::range::RANGE_BITS;
use lrup_backend_p3::binding_tree::split_point;
use lrup_backend_p3::{PrivateInputError, cost_model, private_cost_model};
use lrup_core::Proof;
use lrup_shard::{
    CapPlan, CapPlanError, CostModel, LineRows, ShardCaps, fmt_bytes, input_rows, line_rows,
    plan_caps_rows,
};

use crate::OutputMode;
use crate::config::FriParams;

const MIB: u64 = 1 << 20;
const GIB: u64 = 1 << 30;

/// The measured stage constants (module docs). Bytes.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct StageModel {
    /// One leaf's working set (run, prepare, prove, native verify) at the fixture shape.
    pub leaf: u64,
    /// The tallest inner LDE (log2 rows) at which [`Self::leaf`] was measured.
    pub leaf_depth: usize,
    /// Poseidon2 table rows the largest fixture leaf (shard 0) fills at [`Self::leaf_depth`]:
    /// 98.6% of its 2^16 rows (K5 at 2/175).
    pub leaf_rows: u64,
    /// One node's (or the root's) working set.
    pub node: u64,
    /// The `--zk` wrap's working set (preparing the wrap circuit included).
    pub wrap: u64,
    /// Deriving the key tower, above what it retains.
    pub tower_build: u64,
    /// Retained per leaf-variant circuit.
    pub leaf_circuit: u64,
    /// Retained per node-class circuit (the root's included).
    pub node_circuit: u64,
    /// One pending subtree proof with its statement.
    pub subtree_proof: u64,
    /// One shard proof with its query paths and common data, held while its leaf runs.
    pub inner_proof: u64,
    /// Safety fraction on every stage constant.
    pub headroom: f64,
}

impl StageModel {
    /// Measured (`tests/pipeline.rs`, `k5_snark_end_to_end` and `k3_zk_end_to_end`
    /// with `measure_rss`: VmHWM minus the RSS before the stage; mimalloc with
    /// [`crate::pipeline::release_memory`] before every stage; 32 threads; recursion 2/175/22;
    /// hole7 at caps 2^14/2^17/2^13 (K = 5) and 2^15/2^18/2^14 (K = 3)). Measured → constant:
    /// leaf 2.00-2.12 GiB → 2.2; node and root 3.01-3.12 GiB → 3.2; wrap 6.93 GiB → 7.8 (the
    /// single-threaded wrap runs peaked at 8.1-8.4 GiB in all); tower derivation 1.0 GiB above
    /// what it retains, 124-136 MiB retained per circuit → 140 MiB; a pending layer proof
    /// ~1.6 MB → 4 MiB; a shard proof with its paths ~11 MiB → 32 MiB. Without the release, a
    /// stage started with up to 1 GiB of the previous stage's pages still resident.
    /// See the module docs for how each scales.
    pub const MEASURED: Self = Self {
        leaf: 2_200 * MIB,
        leaf_depth: RANGE_BITS + FriParams::LRUP_INNER.log_blowup,
        leaf_rows: 64_620,
        node: 3_200 * MIB,
        wrap: 7_800 * MIB,
        tower_build: GIB,
        leaf_circuit: 140 * MIB,
        node_circuit: 140 * MIB,
        subtree_proof: 4 * MIB,
        inner_proof: 32 * MIB,
        headroom: 0.10,
    };

    fn with_headroom(&self, bytes: u64) -> u64 {
        (bytes as f64 * (1.0 + self.headroom)).ceil() as u64
    }
}

/// The leaf's working-set multiplier when the tallest inner LDE is `2^depth` rows (module docs):
/// the Poseidon2 table's rows grow linearly with the Merkle depth, and the table (which dominates)
/// takes the next power of two of them. `1` at or below the measured depth.
pub fn leaf_scale(model: &StageModel, depth: usize) -> u64 {
    if depth <= model.leaf_depth {
        return 1;
    }
    let rows = (model.leaf_rows * depth as u64).div_ceil(model.leaf_depth as u64);
    (rows.next_power_of_two() / model.leaf_rows.next_power_of_two()).max(1)
}

/// The number of node circuits a `K`-shard tower retains: its inner subtree classes (memoized on
/// (holds shard 0, size), as [`crate::keys::KeyTower`] builds them) plus the root.
pub fn tower_classes(num_shards: usize) -> usize {
    fn walk(first: bool, len: usize, seen: &mut Vec<(bool, usize)>) {
        if len == 1 || seen.contains(&(first, len)) {
            return;
        }
        seen.push((first, len));
        let split = split_point(len);
        walk(first, split, seen);
        walk(false, len - split, seen);
    }
    let mut seen = Vec::new();
    if num_shards > 1 {
        let split = split_point(num_shards);
        walk(true, split, &mut seen);
        walk(false, num_shards - split, &mut seen);
    }
    seen.len() + 1
}

/// The most subtree proofs the binary counter holds at once for `K` shards: `⌊log2 K⌋ + 1`
/// pending, plus the one a merge is producing.
pub fn max_pending(num_shards: usize) -> usize {
    (usize::BITS - num_shards.max(1).leading_zeros()) as usize + 1
}

/// One stage of a worker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    PhaseA,
    Tower,
    Shard0,
    ShardMiddle,
    Leaf,
    Node,
    Wrap,
}

impl fmt::Display for Stage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::PhaseA => "phase A (commit)",
            Self::Tower => "key tower",
            Self::Shard0 => "shard prover (shard 0)",
            Self::ShardMiddle => "shard prover (middle)",
            Self::Leaf => "leaf",
            Self::Node => "node / root",
            Self::Wrap => "wrap (--zk)",
        })
    }
}

/// One stage's predicted peak: its working set and what is held alongside.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StagePeak {
    pub stage: Stage,
    pub working: u64,
    pub held: u64,
}

impl StagePeak {
    pub const fn total(&self) -> u64 {
        self.working + self.held
    }
}

/// What a worker holds beside a stage's working set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Held {
    /// The process before proving (the parsed refutation).
    pub resident: u64,
    /// The tower's retained circuits.
    pub tower: u64,
    /// The pending stack at its largest.
    pub pending: u64,
    /// One shard proof while its leaf runs.
    pub inner_proof: u64,
    /// The root proof, held through the wrap.
    pub root_proof: u64,
    /// One subtree proof (a leaf's, waiting out of order with several workers).
    pub subtree_proof: u64,
}

/// How shards are sized.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sizing {
    /// The per-worker memory budget, in bytes.
    pub budget: Option<u64>,
    /// Explicit caps; without them the caps are searched under `budget`.
    pub caps: Option<ShardCaps>,
}

/// A plan: the shards, and every stage's predicted peak (the CLI's `--plan`).
#[derive(Clone, Debug)]
pub struct PlanReport {
    pub mode: OutputMode,
    pub budget: Option<u64>,
    pub caps: ShardCaps,
    pub plan: CapPlan,
    pub held: Held,
    /// Every stage the run goes through, in order.
    pub stages: Vec<StagePeak>,
    /// The largest stage total: the per-worker peak.
    pub per_worker_peak: u64,
    /// The leaf, node and (with `--zk`) wrap stages' largest peak under this plan: no budget
    /// below it fits these caps.
    pub stage_minimum: (Stage, u64),
    /// The leaf's step multiplier ([`leaf_scale`]).
    pub leaf_scale: u64,
}

impl PlanReport {
    pub fn num_shards(&self) -> usize {
        self.plan.shards.len()
    }

    /// `ShardLayout::from_cap_plan`'s shard ends.
    pub fn id_ends(&self) -> Vec<u32> {
        self.plan.id_ends()
    }

    /// The predicted peak of the whole process with `workers` parallel workers
    /// (`pipeline::ProveOptions::workers`): the resident process, the tower and the pending stack
    /// are held once, plus up to `workers - 1` finished leaves waiting out of order; each
    /// running stage adds its own working set (and a leaf its inner proof), with at most
    /// `workers` running at once. Phase A runs `workers` commits before the tower exists; the
    /// tower derivation and the wrap run alone. Equals [`Self::per_worker_peak`] for one
    /// worker, and never exceeds `workers` times it.
    pub fn total_peak(&self, workers: usize) -> u64 {
        let w = workers.max(1) as u64;
        let h = &self.held;
        let shared = h.resident + h.tower + h.pending + (w - 1) * h.subtree_proof;
        self.stages
            .iter()
            .map(|s| match s.stage {
                Stage::PhaseA => h.resident + w * s.working,
                Stage::Tower | Stage::Wrap => s.total(),
                Stage::Leaf => shared + w * (s.working + h.inner_proof),
                Stage::Shard0 | Stage::ShardMiddle | Stage::Node => shared + w * s.working,
            })
            .max()
            .expect("a plan has stages")
    }

    pub fn peak_stage(&self) -> StagePeak {
        *self
            .stages
            .iter()
            .max_by_key(|s| s.total())
            .expect("a plan has stages")
    }
}

impl fmt::Display for PlanReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let log = |c: u64| c.trailing_zeros();
        writeln!(
            f,
            "mode {:?} | {} shard(s) | caps T_derived 2^{} T_hint 2^{} T_conflict 2^{} | T_input 2^{}",
            self.mode,
            self.num_shards(),
            log(self.caps.derived),
            log(self.caps.hint),
            log(self.caps.conflict),
            log(self.plan.padded_input_rows()),
        )?;
        writeln!(
            f,
            "budget {} | predicted per-worker peak {} ({}) | stage minimum {} ({})",
            self.budget.map_or_else(|| "none".into(), fmt_bytes),
            fmt_bytes(self.per_worker_peak),
            self.peak_stage().stage,
            fmt_bytes(self.stage_minimum.1),
            self.stage_minimum.0,
        )?;
        writeln!(
            f,
            "held: resident {} | tower circuits {} | pending stack {} | inner proof {}",
            fmt_bytes(self.held.resident),
            fmt_bytes(self.held.tower),
            fmt_bytes(self.held.pending),
            fmt_bytes(self.held.inner_proof),
        )?;
        writeln!(
            f,
            "{:<24} {:>12} {:>12} {:>12}",
            "stage", "working", "held", "peak"
        )?;
        for s in &self.stages {
            writeln!(
                f,
                "{:<24} {:>12} {:>12} {:>12}",
                s.stage.to_string(),
                fmt_bytes(s.working),
                fmt_bytes(s.held),
                fmt_bytes(s.total()),
            )?;
        }
        Ok(())
    }
}

/// Why no plan fits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BudgetError {
    /// Neither a budget nor caps was given.
    NoSizing,
    /// The budget is below a recursion stage's peak (the leaf, a node or the wrap), whatever
    /// the shard caps: `minimum` is that stage's peak at its smallest (one shard, the smallest
    /// leaf), a lower bound on every plan's budget.
    BelowStageMinimum {
        budget: u64,
        stage: Stage,
        minimum: u64,
    },
    /// No caps fit the shard prover under the budget: `minimum` is the smallest budget with
    /// which the smallest feasible caps fit.
    ShardOverBudget { budget: u64, minimum: u64 },
    /// The chosen caps' plan peaks above the budget (explicit caps, or a held part grown with
    /// `K`): `minimum` is the plan's per-worker peak.
    PlanOverBudget {
        budget: u64,
        stage: Stage,
        minimum: u64,
    },
    /// The caps admit no plan.
    Caps(CapPlanError),
    /// `--zk`: the T_input cap is refused (not a power of two at least the formula's height), or
    /// was given without `--zk`.
    InputCap(String),
}

impl fmt::Display for BudgetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoSizing => write!(f, "give a memory budget or shard caps"),
            Self::BelowStageMinimum {
                budget,
                stage,
                minimum,
            } => write!(
                f,
                "memory budget {} is below the {stage} stage's peak; the minimum is {}",
                fmt_bytes(*budget),
                fmt_bytes(*minimum)
            ),
            Self::ShardOverBudget { budget, minimum } => write!(
                f,
                "memory budget {} is too small for this proof's shard prover; the minimum is {}",
                fmt_bytes(*budget),
                fmt_bytes(*minimum)
            ),
            Self::PlanOverBudget {
                budget,
                stage,
                minimum,
            } => write!(
                f,
                "memory budget {} is below this plan's {stage} peak; the minimum is {}",
                fmt_bytes(*budget),
                fmt_bytes(*minimum)
            ),
            Self::Caps(e) => write!(f, "shard caps: {e}"),
            Self::InputCap(e) => write!(f, "T_input cap: {e}"),
        }
    }
}

impl std::error::Error for BudgetError {}

/// The process's resident set (VmRSS), or 0 off Linux: the `resident` a caller passes to
/// [`plan`] after parsing the refutation.
pub fn current_rss() -> u64 {
    proc_status_kib("VmRSS:") * 1024
}

/// The process's peak resident set since the last [`reset_peak_rss`] (VmHWM), or 0 off Linux.
pub fn peak_rss() -> u64 {
    proc_status_kib("VmHWM:") * 1024
}

/// Reset VmHWM to the current RSS (Linux `clear_refs` 5; best effort).
pub fn reset_peak_rss() {
    let _ = std::fs::write("/proc/self/clear_refs", "5");
}

fn proc_status_kib(field: &str) -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            let line = s.lines().find(|l| l.starts_with(field))?.to_owned();
            line.split_whitespace().nth(1)?.parse::<u64>().ok()
        })
        .unwrap_or(0)
}

/// The rows each table's cap must hold at least (its largest planning unit: single lines, the
/// terminal glued to its predecessor, as `lrup_shard` plans), and the rows of each in total.
fn unit_bounds(lines: &[LineRows]) -> (LineRows, LineRows) {
    let n = lines.len();
    let mut max = LineRows::default();
    let mut total = LineRows::default();
    let mut unit = LineRows::default();
    for (i, r) in lines.iter().enumerate() {
        total.derived += r.derived;
        total.hint += r.hint;
        total.conflict += r.conflict;
        unit.derived += r.derived;
        unit.hint += r.hint;
        unit.conflict += r.conflict;
        // The last two lines form one unit.
        if n >= 2 && i == n - 2 {
            continue;
        }
        max.derived = max.derived.max(unit.derived);
        max.hint = max.hint.max(unit.hint);
        max.conflict = max.conflict.max(unit.conflict);
        unit = LineRows::default();
    }
    (max, total)
}

fn log2_ceil(rows: u64) -> u32 {
    rows.max(1).next_power_of_two().trailing_zeros()
}

/// The stage peaks of a `num_shards`-shard plan under `caps` (module docs).
fn stage_peaks(
    model: &StageModel,
    shard_model: &CostModel,
    caps: &ShardCaps,
    input_rows: u64,
    num_shards: usize,
    resident: u64,
    mode: OutputMode,
) -> (Vec<StagePeak>, Held, u64) {
    let depth = [
        log2_ceil(caps.derived),
        log2_ceil(caps.hint),
        log2_ceil(caps.conflict),
        log2_ceil(input_rows),
        RANGE_BITS as u32,
    ]
    .into_iter()
    .max()
    .unwrap() as usize
        + FriParams::LRUP_INNER.log_blowup;
    let scale = leaf_scale(model, depth);
    let held = Held {
        resident,
        tower: 2 * model.leaf_circuit + tower_classes(num_shards) as u64 * model.node_circuit,
        pending: max_pending(num_shards) as u64 * model.subtree_proof,
        inner_proof: model.inner_proof,
        root_proof: model.subtree_proof,
        subtree_proof: model.subtree_proof,
    };
    let proving = held.resident + held.tower + held.pending;
    let mut stages = vec![
        StagePeak {
            stage: Stage::PhaseA,
            working: shard_model.capped_shard_bytes(caps, Some(input_rows)),
            held: held.resident,
        },
        StagePeak {
            stage: Stage::Tower,
            working: model.with_headroom(model.tower_build) + held.tower,
            held: held.resident,
        },
        StagePeak {
            stage: Stage::Shard0,
            working: shard_model.capped_shard_bytes(caps, Some(input_rows)),
            held: proving,
        },
    ];
    if num_shards > 1 {
        stages.push(StagePeak {
            stage: Stage::ShardMiddle,
            working: shard_model.capped_shard_bytes(caps, None),
            held: proving,
        });
    }
    stages.push(StagePeak {
        stage: Stage::Leaf,
        working: model.with_headroom(model.leaf * scale),
        held: proving + held.inner_proof,
    });
    stages.push(StagePeak {
        stage: Stage::Node,
        working: model.with_headroom(model.node),
        held: proving,
    });
    if mode.is_zk() {
        stages.push(StagePeak {
            stage: Stage::Wrap,
            working: model.with_headroom(model.wrap),
            held: held.resident + held.root_proof,
        });
    }
    (stages, held, scale)
}

/// Plan the run of `proof` in `mode` under `sizing`, for a process already holding `resident`
/// bytes ([`current_rss`] after parsing), with the measured stage model.
pub fn plan(
    proof: &Proof,
    sizing: &Sizing,
    mode: OutputMode,
    resident: u64,
) -> Result<PlanReport, BudgetError> {
    plan_with(proof, sizing, mode, resident, &StageModel::MEASURED)
}

/// [`plan`] with `--zk`'s optional T_input cap (rows; module docs). A cap is refused in the
/// SNARK mode.
pub fn plan_for(
    proof: &Proof,
    sizing: &Sizing,
    mode: OutputMode,
    input_cap: Option<u64>,
    resident: u64,
) -> Result<PlanReport, BudgetError> {
    let lines = line_rows(proof);
    let input = input_rows(proof);
    let first_id = proof.lrup_lines.first().map_or(0, |l| l.id);
    plan_rows_capped(
        &lines,
        first_id,
        input,
        input_cap,
        sizing,
        mode,
        resident,
        &StageModel::MEASURED,
    )
}

/// [`plan`] under a given stage model.
pub fn plan_with(
    proof: &Proof,
    sizing: &Sizing,
    mode: OutputMode,
    resident: u64,
    model: &StageModel,
) -> Result<PlanReport, BudgetError> {
    let lines = line_rows(proof);
    let input = input_rows(proof);
    let first_id = proof.lrup_lines.first().map_or(0, |l| l.id);
    plan_rows(&lines, first_id, input, sizing, mode, resident, model)
}

/// [`plan_with`] over precomputed per-line rows (`lrup_shard::line_rows`). `input_rows` is
/// T_input's literal count; in `--zk` mode shard 0 is planned at the private T_input height.
pub fn plan_rows(
    lines: &[LineRows],
    first_id: u32,
    input_rows: u64,
    sizing: &Sizing,
    mode: OutputMode,
    resident: u64,
    model: &StageModel,
) -> Result<PlanReport, BudgetError> {
    plan_rows_capped(
        lines, first_id, input_rows, None, sizing, mode, resident, model,
    )
}

/// [`plan_rows`] with `--zk`'s optional T_input cap (rows).
#[allow(clippy::too_many_arguments)]
pub fn plan_rows_capped(
    lines: &[LineRows],
    first_id: u32,
    input_rows: u64,
    input_cap: Option<u64>,
    sizing: &Sizing,
    mode: OutputMode,
    resident: u64,
    model: &StageModel,
) -> Result<PlanReport, BudgetError> {
    // The formula mode's shard-0 model and T_input rows (module docs). The private height is a
    // power of two, which the cost model's padding and the plan's report keep.
    let (shard_model, input_rows) = if mode.formula_mode().is_private() {
        let height = lrup_shard::private_input_height(input_rows, input_cap)
            .map_err(|e: PrivateInputError| BudgetError::InputCap(e.to_string()))?;
        (private_cost_model(), height)
    } else {
        if input_cap.is_some() {
            return Err(BudgetError::InputCap(
                "a T_input cap applies to --zk proofs only".into(),
            ));
        }
        (cost_model(), input_rows)
    };
    if lines.is_empty() {
        return Err(BudgetError::Caps(CapPlanError::NoLines));
    }
    // The recursion stages' floor, whatever the caps (the leaf at its smallest scale, one shard).
    let floor_caps = ShardCaps::from_log2(0, 0, 0);
    let (floor, _, _) = stage_peaks(
        model,
        &shard_model,
        &floor_caps,
        input_rows,
        1,
        resident,
        mode,
    );
    let stage_minimum = floor
        .iter()
        .filter(|s| matches!(s.stage, Stage::Leaf | Stage::Node | Stage::Wrap))
        .map(|s| (s.stage, s.total()))
        .max_by_key(|s| s.1)
        .expect("leaf and node stages");
    if let Some(budget) = sizing.budget
        && budget < stage_minimum.1
    {
        return Err(BudgetError::BelowStageMinimum {
            budget,
            stage: stage_minimum.0,
            minimum: stage_minimum.1,
        });
    }

    let (caps, cap_plan) = match (sizing.caps, sizing.budget) {
        (Some(caps), _) => {
            let p =
                plan_caps_rows(lines, first_id, input_rows, &caps).map_err(BudgetError::Caps)?;
            (caps, p)
        }
        (None, Some(budget)) => search_caps(
            lines,
            first_id,
            input_rows,
            budget,
            resident,
            model,
            &shard_model,
            mode,
        )?,
        (None, None) => return Err(BudgetError::NoSizing),
    };
    let k = cap_plan.shards.len();
    let (stages, held, scale) =
        stage_peaks(model, &shard_model, &caps, input_rows, k, resident, mode);
    let peak = stages.iter().max_by_key(|s| s.total()).copied().unwrap();
    // The leaf's scale depends on the caps: the minimum of this plan's recursion stages.
    let stage_minimum = stages
        .iter()
        .filter(|s| matches!(s.stage, Stage::Leaf | Stage::Node | Stage::Wrap))
        .map(|s| (s.stage, s.total()))
        .max_by_key(|s| s.1)
        .unwrap_or(stage_minimum);
    if let Some(budget) = sizing.budget
        && budget < peak.total()
    {
        return Err(BudgetError::PlanOverBudget {
            budget,
            stage: peak.stage,
            minimum: peak.total(),
        });
    }
    Ok(PlanReport {
        mode,
        budget: sizing.budget,
        caps,
        plan: cap_plan,
        held,
        stages,
        per_worker_peak: peak.total(),
        stage_minimum,
        leaf_scale: scale,
    })
}

/// The caps for `budget` (module docs): fewest shards, then the smallest shard-0 peak.
#[allow(clippy::too_many_arguments)]
fn search_caps(
    lines: &[LineRows],
    first_id: u32,
    input_rows: u64,
    budget: u64,
    resident: u64,
    model: &StageModel,
    shard_model: &CostModel,
    mode: OutputMode,
) -> Result<(ShardCaps, CapPlan), BudgetError> {
    let (unit_max, total) = unit_bounds(lines);
    let lo = [
        log2_ceil(unit_max.derived),
        log2_ceil(unit_max.hint),
        log2_ceil(unit_max.conflict),
    ];
    let hi = [
        log2_ceil(total.derived).max(lo[0]),
        log2_ceil(total.hint).max(lo[1]),
        log2_ceil(total.conflict).max(lo[2]),
    ];
    // Whether every stage of a `k`-shard plan under `caps` fits (the held part grows with `k`
    // through the tower and the pending stack).
    let fits = |caps: &ShardCaps, k: usize| {
        let (stages, _, _) = stage_peaks(model, shard_model, caps, input_rows, k, resident, mode);
        stages.iter().all(|s| s.total() <= budget)
    };
    // Every pair of (derived, hint) caps with the largest conflict cap whose one-shard plan fits
    // (the held part only grows with K); a cheap lower bound on the shard count orders them, and
    // each is then checked at its real K.
    let mut candidates: Vec<(usize, u64, ShardCaps)> = Vec::new();
    for d in lo[0]..=hi[0] {
        for h in lo[1]..=hi[1] {
            let Some(c) = (lo[2]..=hi[2])
                .rev()
                .find(|&c| fits(&ShardCaps::from_log2(d, h, c), 1))
            else {
                continue;
            };
            let caps = ShardCaps::from_log2(d, h, c);
            let k_lower = [
                total.derived.div_ceil(caps.derived),
                total.hint.div_ceil(caps.hint),
                total.conflict.div_ceil(caps.conflict),
                1,
            ]
            .into_iter()
            .max()
            .unwrap() as usize;
            let bytes = shard_model.capped_shard_bytes(&caps, Some(input_rows));
            candidates.push((k_lower, bytes, caps));
        }
    }
    candidates.sort_by_key(|&(k, bytes, _)| (k, bytes));
    let mut best: Option<(usize, u64, ShardCaps, CapPlan)> = None;
    for (k_lower, bytes, caps) in candidates {
        if best.as_ref().is_some_and(|b| k_lower > b.0) {
            break;
        }
        let Ok(p) = plan_caps_rows(lines, first_id, input_rows, &caps) else {
            continue;
        };
        let k = p.shards.len();
        if fits(&caps, k) && best.as_ref().is_none_or(|b| (k, bytes) < (b.0, b.1)) {
            best = Some((k, bytes, caps, p));
        }
    }
    match best {
        Some((_, _, caps, p)) => Ok((caps, p)),
        None => {
            // The smallest feasible caps' real plan names the minimum.
            let smallest = ShardCaps::from_log2(lo[0], lo[1], lo[2]);
            let k = plan_caps_rows(lines, first_id, input_rows, &smallest)
                .map_err(BudgetError::Caps)?
                .shards
                .len();
            let (stages, _, _) =
                stage_peaks(model, shard_model, &smallest, input_rows, k, resident, mode);
            let minimum = stages.iter().map(StagePeak::total).max().unwrap();
            Err(BudgetError::ShardOverBudget {
                budget,
                minimum: minimum.max(budget + 1),
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tower_classes_match_the_tree() {
        // K = 5: N(L0,LM), N(LM,LM), N(N,N) and the root.
        assert_eq!(tower_classes(1), 1);
        assert_eq!(tower_classes(2), 1);
        assert_eq!(tower_classes(5), 4);
        assert!(tower_classes(1000) <= 2 * 10 + 2);
    }

    #[test]
    fn leaf_scale_steps() {
        let m = StageModel::MEASURED;
        assert_eq!(leaf_scale(&m, m.leaf_depth), 1);
        assert_eq!(leaf_scale(&m, m.leaf_depth - 3), 1);
        // One more Merkle level overflows the shard-0 leaf's 2^16-row table.
        assert_eq!(leaf_scale(&m, m.leaf_depth + 1), 2);
        assert_eq!(leaf_scale(&m, 2 * m.leaf_depth), 2);
    }

    #[test]
    fn pending_bound() {
        assert_eq!(max_pending(1), 2);
        assert_eq!(max_pending(5), 4);
        assert_eq!(max_pending(8), 5);
    }
}
