//! Shard planner (spec §9).
//!
//! Splits a refutation into contiguous line ranges. Two modes:
//!
//! - [`plan`]: shards whose predicted prover peak fits a memory budget.
//! - [`plan_caps`]: shards cut to fixed per-table row caps ([`ShardCaps`]),
//!   so every shard pads to one canonical shape (what a recursion leaf
//!   circuit baked to a single shape needs).
//!
//! The planners are pure: they see per-line row counts (and a cost model),
//! never traces, so a plan can drive a streaming prover that never holds the
//! whole refutation.
//!
//! Shard layout assumed by the cost model: every shard proves its own
//! T_derived / T_hint / T_conflict slice plus a shard-local T_range
//! ([`RANGE_ROWS`] = 2^RANGE_BITS rows); T_input (the formula) lives in shard 0
//! only.

use std::fmt;
use std::ops::Range;

use lrup_core::Proof;

/// Rows one derived line (or a run of lines) contributes to each
/// line-indexed table.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LineRows {
    pub derived: u64,
    pub hint: u64,
    pub conflict: u64,
}

impl LineRows {
    fn add(self, o: Self) -> Self {
        Self {
            derived: self.derived + o.derived,
            hint: self.hint + o.hint,
            conflict: self.conflict + o.conflict,
        }
    }
}

/// Per-line row counts, exactly as `lrup_trace::generate` lays them out:
/// T_derived gets the line's clause literals, T_hint a full copy of every
/// non-final hint, T_conflict a full copy of the final hint.
///
/// Assumes the id layout `validate_proof_shape` enforces: input ids
/// consecutive, derived ids continuing directly after them.
pub fn line_rows(proof: &Proof) -> Vec<LineRows> {
    line_rows_iter(proof).collect()
}

/// [`line_rows`] as a lazy iterator: O(1) memory beyond the parsed proof
/// (clause widths are read from the proof by id), so a planner can stream
/// over a refutation of any length.
///
/// # Panics
///
/// While iterating, on a line without hints or a hint citing an id outside
/// the proof (same as [`line_rows`]).
pub fn line_rows_iter(proof: &Proof) -> impl ExactSizeIterator<Item = LineRows> + '_ {
    let base = proof
        .inputs
        .first()
        .map(|c| c.id)
        .or_else(|| proof.lrup_lines.first().map(|l| l.id))
        .unwrap_or(0);
    let n_inputs = proof.inputs.len();
    let w = move |id: u32| -> u64 {
        let i = (id - base) as usize;
        if i < n_inputs {
            proof.inputs[i].lits.len() as u64
        } else {
            proof.lrup_lines[i - n_inputs].clause_lits.len() as u64
        }
    };

    proof.lrup_lines.iter().map(move |l| {
        let (&conflict, units) = l.hints.split_last().expect("every line ends in a conflict hint");
        LineRows {
            derived: l.clause_lits.len() as u64,
            hint: units.iter().map(|&h| w(h)).sum(),
            conflict: w(conflict),
        }
    })
}

/// The planning units over `n` derived lines: single lines, except that the
/// terminal line is glued to its predecessor so no shard holds only ⊥ (that
/// shard's T_derived would be empty, violating `is_real[0] = 1`, §3).
fn planning_units(n: usize) -> impl Iterator<Item = Range<usize>> {
    let singles = n.saturating_sub(2);
    let last = if n >= 2 { n - 2..n } else { 0..n };
    (0..singles).map(|i| i..i + 1).chain((n > 0).then_some(last))
}

/// T_input rows: one per literal of the formula.
pub fn input_rows(proof: &Proof) -> u64 {
    proof.inputs.iter().map(|c| c.lits.len() as u64).sum()
}

pub use lrup_air::input_private::PrivateInputError;

/// T_input's committed height in private-formula mode
/// (`lrup_air::input_private`): `(input_rows + 1).next_power_of_two()`, the
/// last row reserved as padding, raised to `input_cap` if given (a power of
/// two at least that height, else an error). The public mode pads to
/// `input_rows.next_power_of_two()` instead.
///
/// The cost model's T_input width for this mode is
/// `lrup_backend_p3::private_cost_model()`'s; pass this height (a power of
/// two, which the model's padding keeps) where a [`CostModel`] or plan takes
/// T_input's rows.
pub fn private_input_height(
    input_rows: u64,
    input_cap: Option<u64>,
) -> Result<u64, PrivateInputError> {
    lrup_air::input_private::private_input_height(
        input_rows as usize,
        input_cap.map(|c| c as usize),
    )
    .map(|h| h as u64)
}

/// Committed base-field columns per row of each table: preprocessed + main +
/// LogUp aux (extension columns counted at their base-field width).
#[derive(Clone, Copy, Debug)]
pub struct TableWidths {
    pub input: u64,
    pub derived: u64,
    pub hint: u64,
    pub conflict: u64,
    pub range: u64,
}

/// T_range's height in every shard: 2^[`lrup_air::range::RANGE_BITS`].
pub const RANGE_ROWS: u64 = lrup_air::range::RANGE_ROWS as u64;

/// Predicted prover peak as a linear function of committed area.
///
/// `bytes_per_cell` folds in everything the prover holds per committed cell
/// (trace rows, LDE, Merkle trees, LogUp columns, quotient, FRI) of the
/// line-indexed tables and T_input; it is config-specific and calibrated
/// against measured peaks. T_range has its own rate, `range_bytes_per_cell`:
/// it is one column wide but [`RANGE_ROWS`] tall in every shard, so while it
/// is the tallest table it sets the height of every commitment's Merkle tree
/// and costs far more per cell than the wide tables do. Its cells times that
/// rate are a fixed floor per shard. `headroom` is a safety fraction on top
/// of the prediction.
#[derive(Clone, Copy, Debug)]
pub struct CostModel {
    pub widths: TableWidths,
    pub bytes_per_cell: f64,
    pub range_bytes_per_cell: f64,
    pub headroom: f64,
}

impl CostModel {
    /// Committed cells of one shard. Heights pad to the next power of two,
    /// matching `matrix.rs` (an empty table still commits one row).
    pub fn shard_cells(&self, rows: LineRows, input_rows: Option<u64>) -> u64 {
        let pad = |r: u64| r.next_power_of_two();
        let w = &self.widths;
        let mut cells = pad(rows.derived) * w.derived
            + pad(rows.hint) * w.hint
            + pad(rows.conflict) * w.conflict
            + RANGE_ROWS * w.range;
        if let Some(n) = input_rows {
            cells += pad(n) * w.input;
        }
        cells
    }

    /// Predicted peak bytes of one shard, headroom included.
    pub fn shard_bytes(&self, rows: LineRows, input_rows: Option<u64>) -> u64 {
        self.bytes(self.shard_cells(rows, input_rows))
    }

    /// Committed cells of one shard of a [`plan_caps`] plan: every
    /// line-indexed table padded to exactly its cap (whatever its real
    /// rows), T_range at [`RANGE_ROWS`], and T_input (shard 0) to its power
    /// of two.
    pub fn capped_shard_cells(&self, caps: &ShardCaps, input_rows: Option<u64>) -> u64 {
        self.shard_cells(
            LineRows { derived: caps.derived, hint: caps.hint, conflict: caps.conflict },
            input_rows,
        )
    }

    /// Predicted peak bytes of one shard of a [`plan_caps`] plan, headroom
    /// included. The same for every shard but shard 0 (`Some(input_rows)`).
    pub fn capped_shard_bytes(&self, caps: &ShardCaps, input_rows: Option<u64>) -> u64 {
        self.bytes(self.capped_shard_cells(caps, input_rows))
    }

    /// Predicted bytes of a shard of `cells` committed cells (T_range's
    /// included, as [`Self::shard_cells`] counts them), headroom included.
    fn bytes(&self, cells: u64) -> u64 {
        let range = RANGE_ROWS * self.widths.range;
        let other = cells - range;
        let raw = other as f64 * self.bytes_per_cell + range as f64 * self.range_bytes_per_cell;
        (raw * (1.0 + self.headroom)).ceil() as u64
    }
}

#[derive(Clone, Debug)]
pub struct Shard {
    /// Indices into the proof's derived lines.
    pub lines: Range<usize>,
    pub rows: LineRows,
    /// True for shard 0 only: it also proves T_input.
    pub has_input: bool,
    pub predicted_bytes: u64,
}

#[derive(Clone, Debug)]
pub struct Plan {
    pub shards: Vec<Shard>,
}

impl Plan {
    pub fn peak_bytes(&self) -> u64 {
        self.shards.iter().map(|s| s.predicted_bytes).max().unwrap_or(0)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PlanError {
    /// No plan fits; `min_budget` is the smallest budget that does.
    OverBudget { budget: u64, min_budget: u64 },
}

impl fmt::Display for PlanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OverBudget { budget, min_budget } => write!(
                f,
                "memory budget {} is too small for this proof; the minimum is {}",
                fmt_bytes(*budget),
                fmt_bytes(*min_budget)
            ),
        }
    }
}

impl std::error::Error for PlanError {}

/// Split `lines` into contiguous shards, each predicted to fit `budget`.
///
/// Greedy: extend the current shard while it still fits, else start a new
/// one. Lines are atomic (D6/H9/C7 put shard boundaries on line ends), and
/// the terminal line is glued to its predecessor so no shard holds only ⊥ —
/// that shard's T_derived would be empty, violating `is_real[0] = 1` (§3).
///
/// Since cost is monotone in rows and every new shard starts from a single
/// planning unit, a plan exists iff every unit fits on its own (the first
/// together with T_input); the error reports exactly that floor.
pub fn plan(
    lines: &[LineRows],
    input_rows: u64,
    model: &CostModel,
    budget: u64,
) -> Result<Plan, PlanError> {
    assert!(!lines.is_empty(), "proof has no derived lines");

    let n = lines.len();
    let units: Vec<Range<usize>> = planning_units(n).collect();
    let unit_rows: Vec<LineRows> = units
        .iter()
        .map(|u| lines[u.clone()].iter().fold(LineRows::default(), |a, &b| a.add(b)))
        .collect();
    let cost = |rows: LineRows, first: bool| model.shard_bytes(rows, first.then_some(input_rows));

    let min_budget = unit_rows
        .iter()
        .enumerate()
        .map(|(i, &r)| cost(r, i == 0))
        .max()
        .unwrap();
    if min_budget > budget {
        return Err(PlanError::OverBudget { budget, min_budget });
    }

    let mut shards: Vec<Shard> = Vec::new();
    let close = |lines: Range<usize>, rows: LineRows, shards: &mut Vec<Shard>| {
        let has_input = shards.is_empty();
        shards.push(Shard {
            lines,
            rows,
            has_input,
            predicted_bytes: cost(rows, has_input),
        });
    };

    let (mut start, mut rows) = (0, LineRows::default());
    for (u, &r) in units.iter().zip(&unit_rows) {
        let grown = rows.add(r);
        if u.start > start && cost(grown, shards.is_empty()) > budget {
            close(start..u.start, rows, &mut shards);
            (start, rows) = (u.start, r);
        } else {
            rows = grown;
        }
    }
    close(start..n, rows, &mut shards);

    Ok(Plan { shards })
}

/// A line-indexed table, as named in planner errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Table {
    Derived,
    Hint,
    Conflict,
}

impl fmt::Display for Table {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Derived => "T_derived",
            Self::Hint => "T_hint",
            Self::Conflict => "T_conflict",
        })
    }
}

/// Fixed row caps for the line-indexed tables of every shard.
///
/// Each cap is a power of two and is the exact padded height of that table
/// in every shard, so all shards share one shape (shard 0 additionally
/// carries T_input, which is not capped here). T_range is always
/// [`RANGE_ROWS`] and needs no cap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShardCaps {
    pub derived: u64,
    pub hint: u64,
    pub conflict: u64,
}

impl ShardCaps {
    /// Caps from row counts, each of which must be a nonzero power of two.
    pub fn new(derived: u64, hint: u64, conflict: u64) -> Result<Self, CapPlanError> {
        let caps = Self { derived, hint, conflict };
        caps.validate()?;
        Ok(caps)
    }

    /// Caps `2^log_derived`, `2^log_hint`, `2^log_conflict`.
    ///
    /// # Panics
    ///
    /// When an exponent is 64 or more.
    pub fn from_log2(log_derived: u32, log_hint: u32, log_conflict: u32) -> Self {
        let p = |l: u32| 1u64.checked_shl(l).expect("cap exponent must be < 64");
        Self { derived: p(log_derived), hint: p(log_hint), conflict: p(log_conflict) }
    }

    /// Every cap is a nonzero power of two.
    pub fn validate(&self) -> Result<(), CapPlanError> {
        for (table, cap) in self.tables() {
            if !cap.is_power_of_two() {
                return Err(CapPlanError::CapNotPowerOfTwo { table, cap });
            }
        }
        Ok(())
    }

    /// The first table whose rows exceed its cap, if any.
    pub fn exceeded(&self, rows: LineRows) -> Option<(Table, u64, u64)> {
        let rows = [rows.derived, rows.hint, rows.conflict];
        self.tables()
            .into_iter()
            .zip(rows)
            .find(|&((_, cap), r)| r > cap)
            .map(|((table, cap), r)| (table, r, cap))
    }

    /// Whether `rows` fit every cap.
    pub fn fits(&self, rows: LineRows) -> bool {
        self.exceeded(rows).is_none()
    }

    fn tables(&self) -> [(Table, u64); 3] {
        [
            (Table::Derived, self.derived),
            (Table::Hint, self.hint),
            (Table::Conflict, self.conflict),
        ]
    }
}

/// One shard of a [`plan_caps`] plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapShard {
    /// Indices into the proof's derived lines.
    pub lines: Range<usize>,
    /// First derived id this shard proves.
    pub id_start: u32,
    /// Last derived id this shard proves (the backend's per-shard `id_end`).
    pub id_end: u32,
    /// Unpadded rows of each line-indexed table: exactly the heights
    /// `lrup_trace::TraceSource::shard(id_start..=id_end, has_input)`
    /// generates. Each is padded to its cap.
    pub rows: LineRows,
    /// True for shard 0 only: it also proves T_input.
    pub has_input: bool,
    /// Unpadded T_input rows: the formula's literal count in shard 0, else 0.
    pub input_rows: u64,
    /// True for the last shard only: it ends at the terminal ⊥ (D7).
    pub is_final: bool,
}

/// A [`plan_caps`] plan: contiguous shards covering every derived line, each
/// within `caps`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapPlan {
    pub caps: ShardCaps,
    /// Unpadded T_input rows (shard 0 only). Not capped; padded to its next
    /// power of two.
    pub input_rows: u64,
    pub shards: Vec<CapShard>,
}

impl CapPlan {
    /// Each shard's last derived id, in order: what the sharded prover takes.
    pub fn id_ends(&self) -> Vec<u32> {
        self.shards.iter().map(|s| s.id_end).collect()
    }

    /// T_input's padded height in shard 0.
    pub fn padded_input_rows(&self) -> u64 {
        self.input_rows.next_power_of_two()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CapPlanError {
    /// A cap is zero or not a power of two.
    CapNotPowerOfTwo { table: Table, cap: u64 },
    /// The proof has no derived lines.
    NoLines,
    /// One planning unit (a line, or the glued final two lines) alone needs
    /// more rows in `table` than its cap, so no plan exists under these caps.
    UnitOverCap {
        /// Indices into the proof's derived lines.
        lines: Range<usize>,
        first_id: u32,
        last_id: u32,
        table: Table,
        rows: u64,
        cap: u64,
    },
}

impl fmt::Display for CapPlanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CapNotPowerOfTwo { table, cap } => {
                write!(f, "{table} cap {cap} is not a nonzero power of two")
            }
            Self::NoLines => write!(f, "proof has no derived lines"),
            Self::UnitOverCap { first_id, last_id, table, rows, cap, .. } => {
                let ids = if first_id == last_id {
                    format!("line {first_id}")
                } else {
                    format!("lines {first_id}..={last_id} (atomic)")
                };
                write!(f, "{ids} need {rows} {table} rows, over the cap of {cap}")
            }
        }
    }
}

impl std::error::Error for CapPlanError {}

/// Split `proof` into contiguous shards whose line-indexed tables fit `caps`.
///
/// Greedy: grow the current shard until adding the next planning unit would
/// exceed any table's cap, then start a new one. Units are the budget
/// planner's: lines are atomic (D6/H9/C7 put shard boundaries on line ends,
/// so neither a line nor any of its copies straddles shards), and the
/// terminal line is glued to its predecessor.
///
/// Streams over the parsed proof ([`line_rows_iter`]): memory is
/// O(number of shards), and no trace is built. T_input (shard 0) is not
/// capped; its height is reported in [`CapPlan::input_rows`].
///
/// Requires the id layout `validate_proof_shape` enforces (input ids
/// consecutive, derived ids continuing directly after them).
///
/// # Errors
///
/// [`CapPlanError::UnitOverCap`] when some unit alone exceeds a cap (fewer
/// shards cannot help), [`CapPlanError::CapNotPowerOfTwo`], or
/// [`CapPlanError::NoLines`].
pub fn plan_caps(proof: &Proof, caps: &ShardCaps) -> Result<CapPlan, CapPlanError> {
    let lines = &proof.lrup_lines;
    plan_caps_with(lines.len(), line_rows_iter(proof), input_rows(proof), caps, |i| lines[i].id)
}

/// [`plan_caps`] over precomputed per-line rows ([`line_rows`]), with derived
/// ids `first_id, first_id + 1, …`.
pub fn plan_caps_rows(
    lines: &[LineRows],
    first_id: u32,
    input_rows: u64,
    caps: &ShardCaps,
) -> Result<CapPlan, CapPlanError> {
    plan_caps_with(lines.len(), lines.iter().copied(), input_rows, caps, |i| {
        first_id + i as u32
    })
}

fn plan_caps_with(
    n: usize,
    mut lines: impl Iterator<Item = LineRows>,
    input_rows: u64,
    caps: &ShardCaps,
    id: impl Fn(usize) -> u32,
) -> Result<CapPlan, CapPlanError> {
    caps.validate()?;
    if n == 0 {
        return Err(CapPlanError::NoLines);
    }

    let mut shards: Vec<CapShard> = Vec::new();
    let close = |lines: Range<usize>, rows: LineRows, shards: &mut Vec<CapShard>| {
        let has_input = shards.is_empty();
        shards.push(CapShard {
            id_start: id(lines.start),
            id_end: id(lines.end - 1),
            is_final: lines.end == n,
            lines,
            rows,
            has_input,
            input_rows: if has_input { input_rows } else { 0 },
        });
    };

    let (mut start, mut rows) = (0, LineRows::default());
    for u in planning_units(n) {
        let r = lines
            .by_ref()
            .take(u.len())
            .fold(LineRows::default(), LineRows::add);
        if let Some((table, unit_rows, cap)) = caps.exceeded(r) {
            return Err(CapPlanError::UnitOverCap {
                first_id: id(u.start),
                last_id: id(u.end - 1),
                lines: u,
                table,
                rows: unit_rows,
                cap,
            });
        }
        let grown = rows.add(r);
        if u.start > start && !caps.fits(grown) {
            close(start..u.start, rows, &mut shards);
            (start, rows) = (u.start, r);
        } else {
            rows = grown;
        }
    }
    close(start..n, rows, &mut shards);

    Ok(CapPlan { caps: *caps, input_rows, shards })
}

/// Parse a byte size: a plain number, or one with a binary suffix
/// `K`/`M`/`G`/`T` (optionally followed by `B` or `iB`, any case).
/// `8G` = 8 GiB.
pub fn parse_bytes(s: &str) -> Option<u64> {
    let s = s.trim();
    let digits = s.find(|c: char| !(c.is_ascii_digit() || c == '.')).unwrap_or(s.len());
    let (num, unit) = s.split_at(digits);
    let num: f64 = num.parse().ok()?;
    let shift = match unit.trim().to_ascii_uppercase().as_str() {
        "" | "B" => 0,
        "K" | "KB" | "KIB" => 10,
        "M" | "MB" | "MIB" => 20,
        "G" | "GB" | "GIB" => 30,
        "T" | "TB" | "TIB" => 40,
        _ => return None,
    };
    Some((num * (1u64 << shift) as f64) as u64)
}

/// Human-readable binary size, e.g. `5.31 GiB`.
pub fn fmt_bytes(b: u64) -> String {
    const UNITS: [&str; 5] = ["B", "KiB", "MiB", "GiB", "TiB"];
    let mut v = b as f64;
    let mut i = 0;
    while v >= 1024.0 && i + 1 < UNITS.len() {
        v /= 1024.0;
        i += 1;
    }
    if i == 0 { format!("{b} B") } else { format!("{v:.2} {}", UNITS[i]) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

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

    /// Base-equivalent widths under the degree-3 (cubic trinomial) Goldilocks
    /// challenge field: prep + main + (lookups + 1) × 3 per table. The live
    /// values come from `lrup_backend_p3::cost_model`, which reads them off
    /// the AIRs; these only need to be realistic.
    fn model() -> CostModel {
        CostModel {
            widths: TableWidths { input: 11, derived: 16, hint: 23, conflict: 20, range: 8 },
            bytes_per_cell: 59.0,
            range_bytes_per_cell: 160.0,
            headroom: 0.1,
        }
    }

    /// The planner's row counts must agree with the trace generator line by
    /// line, or shard predictions drift from what the prover commits.
    #[test]
    fn line_rows_match_trace() {
        let proof = lrup_core::parse_lrup(TINY);
        let trace = lrup_trace::generate(&proof);

        let mut by_line: BTreeMap<u32, LineRows> = BTreeMap::new();
        for r in &trace.derived_rows {
            by_line.entry(r.id).or_default().derived += 1;
        }
        for r in &trace.hint_rows {
            by_line.entry(r.line).or_default().hint += 1;
        }
        for r in &trace.conflict_rows {
            by_line.entry(r.line).or_default().conflict += 1;
        }

        let planned = line_rows(&proof);
        for (line, rows) in proof.lrup_lines.iter().zip(&planned) {
            assert_eq!(by_line[&line.id], *rows, "line {}", line.id);
        }
        assert_eq!(input_rows(&proof), trace.input_rows.len() as u64);
    }

    /// Synthetic refutation with uneven lines, so table ratios vary along it.
    fn synthetic(n: usize) -> Vec<LineRows> {
        let mut v: Vec<LineRows> = (0..n as u64)
            .map(|i| LineRows { derived: 1 + i % 7, hint: 20 + (i * 37) % 300, conflict: 2 + i % 5 })
            .collect();
        v.last_mut().unwrap().derived = 0; // terminal ⊥
        v
    }

    fn check_invariants(lines: &[LineRows], p: &Plan, budget: u64) {
        let mut next = 0;
        for (i, s) in p.shards.iter().enumerate() {
            assert_eq!(s.lines.start, next, "shards must be contiguous");
            assert!(s.lines.end > s.lines.start, "empty shard");
            assert!(s.predicted_bytes <= budget, "shard {i} over budget");
            assert_eq!(s.has_input, i == 0, "T_input belongs to shard 0 only");
            next = s.lines.end;
        }
        assert_eq!(next, lines.len(), "shards must cover every line");
        let last = &p.shards.last().unwrap().lines;
        assert!(lines.len() < 2 || last.len() >= 2, "terminal line alone in a shard");
    }

    #[test]
    fn large_budget_is_one_shard() {
        let lines = synthetic(500);
        let p = plan(&lines, 1000, &model(), u64::MAX).unwrap();
        assert_eq!(p.shards.len(), 1);
        check_invariants(&lines, &p, u64::MAX);
    }

    #[test]
    fn invariants_hold_across_budgets() {
        let lines = synthetic(3000);
        let m = model();
        let Err(PlanError::OverBudget { min_budget, .. }) = plan(&lines, 1000, &m, 0) else {
            panic!("zero budget must fail");
        };
        let mut budget = min_budget;
        let mut prev_shards = usize::MAX;
        while budget < 64 * min_budget {
            let p = plan(&lines, 1000, &m, budget).unwrap();
            check_invariants(&lines, &p, budget);
            assert!(p.shards.len() <= prev_shards, "more budget must not mean more shards");
            prev_shards = p.shards.len();
            budget += budget / 7;
        }
        assert_eq!(prev_shards, 1);
    }

    #[test]
    fn min_budget_is_exact() {
        let lines = synthetic(1000);
        let m = model();
        let Err(PlanError::OverBudget { min_budget, .. }) = plan(&lines, 50_000, &m, 1) else {
            panic!("tiny budget must fail");
        };
        assert!(plan(&lines, 50_000, &m, min_budget).is_ok());
        assert!(plan(&lines, 50_000, &m, min_budget - 1).is_err());
    }

    #[test]
    fn terminal_glued_when_it_would_spill() {
        // Two big lines then a tiny terminal: at a budget that fits only one
        // big line per shard, ⊥ must ride with its predecessor.
        let big = LineRows { derived: 4, hint: 1 << 12, conflict: 4 };
        let term = LineRows { derived: 0, hint: 8, conflict: 2 };
        let lines = [big, big, term];
        let m = model();
        let budget = m.shard_bytes(big.add(term), None).max(m.shard_bytes(big, Some(8)));
        let p = plan(&lines, 8, &m, budget).unwrap();
        check_invariants(&lines, &p, budget);
        assert_eq!(p.shards.len(), 2);
        assert_eq!(p.shards[1].lines, 1..3);
    }

    #[test]
    fn parse_and_format_bytes() {
        assert_eq!(parse_bytes("8G"), Some(8 << 30));
        assert_eq!(parse_bytes("8GiB"), Some(8 << 30));
        assert_eq!(parse_bytes("512m"), Some(512 << 20));
        assert_eq!(parse_bytes("1.5G"), Some(3 << 29));
        assert_eq!(parse_bytes("4096"), Some(4096));
        assert_eq!(parse_bytes("8X"), None);
        assert_eq!(parse_bytes(""), None);
        assert_eq!(fmt_bytes(8 << 30), "8.00 GiB");
        assert_eq!(fmt_bytes(512), "512 B");
    }

    // ---- cap-driven planner ----

    use lrup_core::{InputClause, LRUPLine, ProofHeader};

    /// Deterministic LCG, so tests need no RNG dependency.
    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self) -> usize {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (self.0 >> 33) as usize
        }
        fn shuffle<T>(&mut self, v: &mut [T]) {
            for i in (1..v.len()).rev() {
                v.swap(i, self.next() % (i + 1));
            }
        }
    }

    /// Clause over vars `1..=k` with sign pattern `m`.
    fn pattern(k: u32, m: u32) -> Vec<i32> {
        (1..=k).map(|v| if (m >> (v - 1)) & 1 == 1 { v as i32 } else { -(v as i32) }).collect()
    }

    /// RUP hints for `target` against `clauses` (ids `1..`), by unit
    /// propagation from ¬target, scanning clauses from a rotating offset so
    /// hint chains (and so row counts) vary from line to line.
    fn rup_hints(clauses: &[Vec<i32>], target: &[i32], rot: usize) -> Vec<u32> {
        let mut val: BTreeMap<u32, bool> = target.iter().map(|&l| (l.unsigned_abs(), l < 0)).collect();
        let mut hints = Vec::new();
        loop {
            let lit = |val: &BTreeMap<u32, bool>, l: i32| val.get(&l.unsigned_abs()).map(|&b| b == (l > 0));
            let m = clauses.len();
            let mut unit = None;
            for j in 0..m {
                let i = (j + rot) % m;
                let c = &clauses[i];
                if c.iter().any(|&l| lit(&val, l) == Some(true)) {
                    continue;
                }
                let mut free = c.iter().filter(|&&l| lit(&val, l).is_none());
                match (free.next(), free.next()) {
                    (None, _) => {
                        hints.push(i as u32 + 1);
                        return hints;
                    }
                    (Some(&l), None) => {
                        unit = Some((i, l));
                        break;
                    }
                    _ => {}
                }
            }
            let (i, l) = unit.expect("target is not RUP");
            hints.push(i as u32 + 1);
            val.insert(l.unsigned_abs(), l > 0);
        }
    }

    /// A valid LRUP refutation of the full CNF over `n` vars (all 2^n sign
    /// patterns): derive every pattern over vars 1..=k for k = n-1 down to 0
    /// (⊥), each level in shuffled order, hints found by unit propagation.
    /// 2^n inputs, 2^n - 1 derived lines, every line with >= 2 hints.
    fn full_cnf_proof(n: u32, seed: u64) -> Proof {
        let mut rng = Lcg(seed);
        let mut clauses: Vec<Vec<i32>> = (0..1u32 << n).map(|m| pattern(n, m)).collect();
        let inputs = clauses
            .iter()
            .enumerate()
            .map(|(i, c)| InputClause { id: i as u32 + 1, lits: c.clone() })
            .collect();
        let mut lrup_lines = Vec::new();
        for k in (0..n).rev() {
            let mut level: Vec<Vec<i32>> = (0..1u32 << k).map(|m| pattern(k, m)).collect();
            rng.shuffle(&mut level);
            for c in level {
                let hints = rup_hints(&clauses, &c, rng.next());
                assert!(hints.len() >= 2);
                lrup_lines.push(LRUPLine { id: clauses.len() as u32 + 1, clause_lits: c.clone(), hints });
                clauses.push(c);
            }
        }
        Proof {
            header: ProofHeader { num_vars: n, num_input_clauses: 1 << n },
            inputs,
            lrup_lines,
        }
    }

    fn sum_rows(lines: &[LineRows]) -> LineRows {
        lines.iter().fold(LineRows::default(), |a, &b| a.add(b))
    }

    /// The structural guarantees of a cap plan.
    fn check_cap_invariants(lines: &[LineRows], first_id: u32, input: u64, p: &CapPlan) {
        let n = lines.len();
        assert_eq!(p.input_rows, input);
        let mut next = 0;
        for (i, s) in p.shards.iter().enumerate() {
            assert_eq!(s.lines.start, next, "shards must be contiguous");
            assert!(s.lines.end > s.lines.start, "empty shard");
            assert_eq!(s.id_start, first_id + s.lines.start as u32);
            assert_eq!(s.id_end, first_id + s.lines.end as u32 - 1);
            assert_eq!(s.rows, sum_rows(&lines[s.lines.clone()]));
            assert!(p.caps.fits(s.rows), "shard {i} over a cap: {:?} vs {:?}", s.rows, p.caps);
            assert_eq!(s.has_input, i == 0, "T_input belongs to shard 0 only");
            assert_eq!(s.input_rows, if i == 0 { input } else { 0 });
            assert_eq!(s.is_final, i + 1 == p.shards.len());
            if i + 1 < p.shards.len() {
                // Greedy: the next unit would not have fit.
                let next_unit_end = if s.lines.end + 2 == n { n } else { s.lines.end + 1 };
                let grown = sum_rows(&lines[s.lines.start..next_unit_end]);
                assert!(!p.caps.fits(grown), "shard {i} closed early");
            }
            next = s.lines.end;
        }
        assert_eq!(next, n, "shards must cover every line");
        assert!(n < 2 || p.shards.last().unwrap().lines.len() >= 2, "terminal line alone in a shard");
        assert_eq!(p.id_ends(), p.shards.iter().map(|s| s.id_end).collect::<Vec<_>>());
    }

    /// The planner's unpadded per-table rows for every shard equal the
    /// heights of the traces the prover actually generates for that shard,
    /// both streamed (`TraceSource::shard`) and cut from the whole trace.
    fn check_against_traces(proof: &Proof, p: &CapPlan) {
        let source = lrup_trace::TraceSource::new(proof);
        let full = lrup_trace::generate(proof);
        for (i, s) in p.shards.iter().enumerate() {
            let t = source.shard(s.id_start..=s.id_end, s.has_input);
            let heights = |t: &lrup_trace::Trace| {
                (
                    LineRows {
                        derived: t.derived_rows.len() as u64,
                        hint: t.hint_rows.len() as u64,
                        conflict: t.conflict_rows.len() as u64,
                    },
                    t.input_rows.len() as u64,
                    t.range_mults.len() as u64,
                )
            };
            let expect = (s.rows, s.input_rows, RANGE_ROWS);
            assert_eq!(heights(&t), expect, "shard {i} (streamed)");
            let cut = lrup_trace::slice(&full, s.id_start..=s.id_end, s.has_input);
            assert_eq!(heights(&cut), expect, "shard {i} (sliced)");
            for r in [s.rows.derived, s.rows.hint, s.rows.conflict] {
                assert!(r >= 1, "shard {i} has an empty table (is_real[0] = 1 would fail)");
            }
        }
    }

    /// Caps that force roughly `k` shards on `lines`, never below the largest
    /// unit (so the plan exists).
    fn caps_for(lines: &[LineRows], k: u64) -> ShardCaps {
        let n = lines.len();
        let units: Vec<LineRows> = planning_units(n).map(|u| sum_rows(&lines[u])).collect();
        let total = sum_rows(lines);
        let cap = |f: fn(&LineRows) -> u64| {
            let unit_max = units.iter().map(f).max().unwrap();
            unit_max.max(f(&total).div_ceil(k)).next_power_of_two()
        };
        ShardCaps::new(cap(|r| r.derived), cap(|r| r.hint), cap(|r| r.conflict)).unwrap()
    }

    /// Plan `proof` across a sweep of cap sizes and check every plan against
    /// the invariants and the generated traces. Returns the shard counts seen.
    fn sweep(proof: &Proof) -> Vec<usize> {
        let lines = line_rows(proof);
        let first_id = proof.lrup_lines[0].id;
        let input = input_rows(proof);
        let mut seen = Vec::new();
        for k in [1, 2, 3, 5, 7, 9, 16, 33, 64, 1 << 20] {
            let caps = caps_for(&lines, k);
            let p = plan_caps(proof, &caps).unwrap();
            check_cap_invariants(&lines, first_id, input, &p);
            assert_eq!(plan_caps_rows(&lines, first_id, input, &caps).unwrap(), p);
            check_against_traces(proof, &p);
            seen.push(p.shards.len());
        }
        // Tightest caps: every planning unit at its own minimum.
        let units: Vec<LineRows> = planning_units(lines.len()).map(|u| sum_rows(&lines[u])).collect();
        let tight = |f: fn(&LineRows) -> u64| units.iter().map(f).max().unwrap().next_power_of_two();
        let caps = ShardCaps::new(tight(|r| r.derived), tight(|r| r.hint), tight(|r| r.conflict)).unwrap();
        let p = plan_caps(proof, &caps).unwrap();
        check_cap_invariants(&lines, first_id, input, &p);
        check_against_traces(proof, &p);
        seen.push(p.shards.len());
        seen
    }

    #[test]
    fn cap_plan_tiny_matches_traces() {
        let proof = lrup_core::parse_lrup(TINY);
        let seen = sweep(&proof);
        assert!(seen.contains(&1));
        assert!(seen.iter().any(|&k| k >= 2));
    }

    #[test]
    fn cap_plan_synthetic_matches_traces() {
        let mut seen = Vec::new();
        for (n, seed) in [(5, 1), (6, 7), (7, 42)] {
            let proof = full_cnf_proof(n, seed);
            seen.extend(sweep(&proof));
        }
        assert!(seen.iter().any(|&k| k >= 5), "no plan with K >= 5: {seen:?}");
        assert!(seen.iter().any(|&k| k >= 5 && k % 2 == 1), "no odd K >= 5: {seen:?}");
        assert!(seen.iter().any(|&k| k >= 5 && k % 2 == 0), "no even K >= 5: {seen:?}");
    }

    /// Real refutations (e.g. hole6/hole7), when `LRUP_FIXTURES` names a
    /// directory of `*.lrup` files; skipped otherwise (the repo ships none).
    /// Files over 4 MB are skipped to keep the test quick.
    #[test]
    fn cap_plan_fixtures_match_traces() {
        let Ok(dir) = std::env::var("LRUP_FIXTURES") else {
            eprintln!("LRUP_FIXTURES unset; skipping real-fixture cap-plan test");
            return;
        };
        let mut files: Vec<_> = std::fs::read_dir(&dir)
            .expect("LRUP_FIXTURES is not a readable directory")
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|e| e == "lrup"))
            .filter(|p| std::fs::metadata(p).unwrap().len() <= 4 << 20)
            .collect();
        files.sort();
        assert!(!files.is_empty(), "no small *.lrup files in {dir}");
        for f in files {
            let proof = lrup_core::parse_lrup(&std::fs::read_to_string(&f).unwrap());
            let seen = sweep(&proof);
            eprintln!("{}: {} lines, shard counts {seen:?}", f.display(), proof.lrup_lines.len());
        }
    }

    /// Smallest number of shards any contiguous, unit-respecting split of
    /// `lines` within `caps` can have (brute-force DP).
    fn min_shards(lines: &[LineRows], caps: &ShardCaps) -> usize {
        let bounds: Vec<usize> = std::iter::once(0).chain(planning_units(lines.len()).map(|u| u.end)).collect();
        let mut best = vec![usize::MAX; bounds.len()];
        best[0] = 0;
        for j in 1..bounds.len() {
            for i in 0..j {
                if best[i] != usize::MAX && caps.fits(sum_rows(&lines[bounds[i]..bounds[j]])) {
                    best[j] = best[j].min(best[i] + 1);
                }
            }
        }
        best[bounds.len() - 1]
    }

    /// The greedy cut is optimal (fitting is monotone under interval
    /// inclusion), so K is the minimum the caps allow and never grows with
    /// larger caps.
    #[test]
    fn cap_plan_is_minimal_and_monotone() {
        let lines = synthetic(300);
        let mut prev = usize::MAX;
        for lh in 10..=17 {
            for (ld, lc) in [(6, 6), (8, 7), (12, 12)] {
                let caps = ShardCaps::from_log2(ld + lh / 3, lh, lc + lh / 3);
                match plan_caps_rows(&lines, 100, 64, &caps) {
                    Ok(p) => {
                        check_cap_invariants(&lines, 100, 64, &p);
                        assert_eq!(p.shards.len(), min_shards(&lines, &caps), "caps {caps:?}");
                    }
                    Err(CapPlanError::UnitOverCap { .. }) => {}
                    Err(e) => panic!("{e}"),
                }
            }
            let caps = ShardCaps::from_log2(20, lh, 20);
            let p = plan_caps_rows(&lines, 100, 64, &caps).unwrap();
            assert!(p.shards.len() <= prev, "larger caps must not mean more shards");
            prev = p.shards.len();
        }
        assert_eq!(prev, 1);
    }

    /// A long refutation streamed into many shards of one shape.
    #[test]
    fn cap_plan_many_shards() {
        let lines = synthetic(200_000);
        let caps = ShardCaps::from_log2(12, 16, 12);
        let p = plan_caps_rows(&lines, 1 << 20, 12345, &caps).unwrap();
        check_cap_invariants(&lines, 1 << 20, 12345, &p);
        assert!(p.shards.len() > 100, "{}", p.shards.len());
        assert_eq!(p.padded_input_rows(), 1 << 14);
    }

    #[test]
    fn cap_plan_errors() {
        let lines = synthetic(50);
        // A cap that is not a power of two, or zero.
        assert_eq!(
            ShardCaps::new(16, 100, 16),
            Err(CapPlanError::CapNotPowerOfTwo { table: Table::Hint, cap: 100 })
        );
        let zero = ShardCaps { derived: 0, hint: 1 << 20, conflict: 1 << 20 };
        assert!(matches!(
            plan_caps_rows(&lines, 1, 1, &zero),
            Err(CapPlanError::CapNotPowerOfTwo { table: Table::Derived, cap: 0 })
        ));
        // No lines.
        assert_eq!(
            plan_caps_rows(&[], 1, 1, &ShardCaps::from_log2(4, 4, 4)),
            Err(CapPlanError::NoLines)
        );
        // One line alone over the hint cap: an error naming it, not a panic.
        let mut lines = synthetic(50);
        lines[20].hint = 1000;
        let Err(e) = plan_caps_rows(&lines, 10, 1, &ShardCaps::from_log2(8, 9, 8)) else {
            panic!("over-cap line must fail");
        };
        assert_eq!(
            e,
            CapPlanError::UnitOverCap {
                lines: 20..21,
                first_id: 30,
                last_id: 30,
                table: Table::Hint,
                rows: 1000,
                cap: 512
            }
        );
        assert_eq!(e.to_string(), "line 30 need 1000 T_hint rows, over the cap of 512");
        // The glued final pair is judged as one unit.
        let pair = [
            LineRows { derived: 2, hint: 8, conflict: 2 },
            LineRows { derived: 2, hint: 8, conflict: 3 },
            LineRows { derived: 0, hint: 8, conflict: 3 },
        ];
        let Err(CapPlanError::UnitOverCap { lines, table, rows, .. }) =
            plan_caps_rows(&pair, 1, 1, &ShardCaps::new(4, 16, 4).unwrap())
        else {
            panic!("glued pair over the conflict cap must fail");
        };
        assert_eq!((lines, table, rows), (1..3, Table::Conflict, 6));
        // Same caps on the real proof via `plan_caps`.
        let proof = lrup_core::parse_lrup(TINY);
        assert!(matches!(
            plan_caps(&proof, &ShardCaps::from_log2(0, 0, 0)),
            Err(CapPlanError::UnitOverCap { lines, .. }) if lines == (0..1)
        ));
    }

    #[test]
    fn cap_plan_glues_terminal() {
        // No two big lines share a shard; the terminal's predecessor must
        // still carry ⊥ with it (filling the hint cap exactly).
        let big = LineRows { derived: 4, hint: (1 << 10) - 8, conflict: 4 };
        let term = LineRows { derived: 0, hint: 8, conflict: 2 };
        let lines = [big, big, big, term];
        let caps = ShardCaps::new(8, 1 << 10, 8).unwrap();
        let p = plan_caps_rows(&lines, 5, 3, &caps).unwrap();
        check_cap_invariants(&lines, 5, 3, &p);
        let ranges: Vec<_> = p.shards.iter().map(|s| s.lines.clone()).collect();
        assert_eq!(ranges, [0..1, 1..2, 2..4]);
        assert_eq!(p.id_ends(), [5, 6, 8]);
        // A single-line refutation is one shard.
        let p = plan_caps_rows(&[term], 9, 3, &caps).unwrap();
        assert_eq!(p.shards.len(), 1);
        assert!(p.shards[0].is_final && p.shards[0].has_input);
    }

    #[test]
    fn line_rows_iter_matches_line_rows() {
        let proof = full_cnf_proof(5, 3);
        assert_eq!(line_rows_iter(&proof).len(), proof.lrup_lines.len());
        assert_eq!(line_rows_iter(&proof).collect::<Vec<_>>(), line_rows(&proof));
    }

    #[test]
    fn capped_cost_pads_to_caps() {
        let m = model();
        let caps = ShardCaps::from_log2(10, 12, 9);
        let w = m.widths;
        let mid = (1 << 10) * w.derived + (1 << 12) * w.hint + (1 << 9) * w.conflict + RANGE_ROWS * w.range;
        assert_eq!(m.capped_shard_cells(&caps, None), mid);
        assert_eq!(m.capped_shard_cells(&caps, Some(300)), mid + 512 * w.input);
        // Padded to the caps, a shard costs at least what its real rows do.
        let rows = LineRows { derived: 700, hint: 3000, conflict: 200 };
        assert!(m.capped_shard_bytes(&caps, None) >= m.shard_bytes(rows, None));
    }
}
