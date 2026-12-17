//! Shard planner (spec §9).
//!
//! Splits a refutation into contiguous line ranges whose predicted prover
//! peak fits a memory budget. The planner is pure: it sees per-line row
//! counts and a cost model, never traces, so the same plan can later drive a
//! streaming prover that never holds the whole refutation.
//!
//! Shard layout assumed by the cost model: every shard proves its own
//! T_derived / T_hint / T_conflict slice plus a shard-local T_range
//! ([`RANGE_ROWS`] = 2^RANGE_BITS rows); T_input (the formula) lives in shard 0
//! only.
//!
//! Two planners:
//! - [`plan`] (non-ZK): greedy cut points sized to a memory budget, each shard
//!   at its own heights.
//! - [`plan_zk`] / [`ZkLayout`] (sharded ZK): every
//!   shard padded to the same caps, so a certificate reveals only the shard
//!   count and the caps. The cut points are private, so the planner
//!   cuts by row weight ([`ZkLayout::by_weight`]): each shard is filled until
//!   one of its tables reaches its cap. [`ZkLayout::new`] cuts every `M`
//!   lines instead.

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
    let base = proof.inputs.first().map_or(0, |c| c.id);
    let mut width = Vec::with_capacity(proof.inputs.len() + proof.lrup_lines.len());
    width.extend(proof.inputs.iter().map(|c| c.lits.len() as u64));
    width.extend(proof.lrup_lines.iter().map(|l| l.clause_lits.len() as u64));
    let w = |id: u32| width[(id - base) as usize];

    proof
        .lrup_lines
        .iter()
        .map(|l| {
            let (&conflict, units) = l.hints.split_last().expect("every line ends in a conflict hint");
            LineRows {
                derived: l.clause_lits.len() as u64,
                hint: units.iter().map(|&h| w(h)).sum(),
                conflict: w(conflict),
            }
        })
        .collect()
}

/// T_input rows: one per literal of the formula.
pub fn input_rows(proof: &Proof) -> u64 {
    proof.inputs.iter().map(|c| c.lits.len() as u64).sum()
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

/// Committed height of a line-indexed table (T_derived, T_hint, T_conflict)
/// with `rows` real rows: the next power of two that leaves at least one pad
/// row, `(rows + 1).next_power_of_two()`.
///
/// The reserved pad row is the zk-optimized-lrup delta:
/// these AIRs end with the degree-2 `when_last_row: is_real = 0` instead of
/// spec-v4.1's degree-3 last-row variants of D6/D7, H9 and C7/C8, so a table
/// whose real rows fill a power of two exactly would be unprovable. The one
/// rule serves the trace builder (`lrup-backend-p3` `matrix.rs`), the
/// planner's cost model ([`CostModel::shard_cells`]) and the CLI's plan
/// display. T_input and T_range have no `is_real` and keep their heights.
///
/// # Panics
///
/// When `rows == 0`: these tables need `is_real[0] = 1` (spec-v4.1 §3), and
/// a one-row table would make its first row its last. The planner never
/// creates such a shard (the terminal line is glued to its predecessor).
pub fn line_table_height(rows: u64) -> u64 {
    assert!(rows >= 1, "T_derived, T_hint and T_conflict need at least one real row");
    (rows + 1).next_power_of_two()
}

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
    /// Committed cells of one shard. Heights match `matrix.rs`: the
    /// line-indexed tables reserve a pad row ([`line_table_height`]), T_input
    /// pads to the next power of two.
    pub fn shard_cells(&self, rows: LineRows, input_rows: Option<u64>) -> u64 {
        let pad = line_table_height;
        let w = &self.widths;
        let mut cells = pad(rows.derived) * w.derived
            + pad(rows.hint) * w.hint
            + pad(rows.conflict) * w.conflict
            + RANGE_ROWS * w.range;
        if let Some(n) = input_rows {
            cells += n.next_power_of_two() * w.input;
        }
        cells
    }

    /// Predicted peak bytes of one shard, headroom included. T_range's cells
    /// (counted by [`Self::shard_cells`]) are charged at
    /// `range_bytes_per_cell`, everything else at `bytes_per_cell`.
    pub fn shard_bytes(&self, rows: LineRows, input_rows: Option<u64>) -> u64 {
        self.bytes(self.shard_cells(rows, input_rows))
    }

    /// Committed cells of one shard of a canonical ZK layout ([`ZkLayout`]):
    /// every line-indexed table at exactly its cap, T_input (shard 0 only) at
    /// `input_height` (already padded, [`zk_input_height`]).
    pub fn capped_shard_cells(&self, caps: &ZkCaps, input_height: Option<u64>) -> u64 {
        let w = &self.widths;
        caps.derived * w.derived
            + caps.hint * w.hint
            + caps.conflict * w.conflict
            + RANGE_ROWS * w.range
            + input_height.map_or(0, |h| h * w.input)
    }

    /// Predicted peak bytes of one shard of a canonical ZK layout, headroom
    /// included (same split of rates as [`Self::shard_bytes`]).
    pub fn capped_shard_bytes(&self, caps: &ZkCaps, input_height: Option<u64>) -> u64 {
        self.bytes(self.capped_shard_cells(caps, input_height))
    }

    /// Bytes for `cells` committed cells, of which T_range's are charged at
    /// `range_bytes_per_cell`.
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
    let units: Vec<Range<usize>> = if n >= 2 {
        (0..n - 2).map(|i| i..i + 1).chain([n - 2..n]).collect()
    } else {
        vec![0..1]
    };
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

/// Row caps of the line-indexed tables in a canonical sharded ZK layout
///: every shard commits T_derived, T_hint and T_conflict
/// at exactly these heights (powers of two, reserved pad row included).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkCaps {
    pub derived: u64,
    pub hint: u64,
    pub conflict: u64,
}

impl ZkCaps {
    /// Whether a shard with these real rows fits the caps
    /// ([`line_table_height`] of each table at most its cap).
    pub fn fits(&self, rows: LineRows) -> bool {
        line_table_height(rows.derived) <= self.derived
            && line_table_height(rows.hint) <= self.hint
            && line_table_height(rows.conflict) <= self.conflict
    }
}

/// Consecutive chunks of `m` derived lines (indices into the proof's lines),
/// **aligned to the end**: every chunk but the first holds exactly `m`
/// lines, the first holds the remainder (`1..=m` lines). With `m = 1` the
/// last chunk holds the last two lines instead (a shard holding only the
/// terminal line would have an empty T_derived, violating
/// `is_real[0] = 1`).
///
/// End alignment makes the cut points a function of `id_end`, `m` and the
/// shard count only, not of the clause count. With
/// private cut points the alignment does not affect what a
/// certificate reveals.
///
/// # Panics
///
/// When `num_lines == 0` or `m == 0`.
pub fn zk_chunks(num_lines: usize, m: usize) -> Vec<Range<usize>> {
    assert!(num_lines >= 1, "proof has no derived lines");
    assert!(m >= 1, "a shard needs at least one line");
    let last = if m == 1 { 2.min(num_lines) } else { m.min(num_lines) };
    let mut chunks = vec![num_lines - last..num_lines];
    let mut end = num_lines - last;
    while end > 0 {
        let start = end.saturating_sub(m);
        chunks.push(start..end);
        end = start;
    }
    chunks.reverse();
    chunks
}

/// T_input's committed height in ZK mode: its rows
/// plus the reserved pad row, rounded up to a power of two, at least
/// `min_height` (the hiding floor, `ZK_MIN_HEIGHT`) and at least `cap`
/// (`--input-cap`, a power of two the prover may choose to hide the formula
/// size in a coarser bucket).
///
/// # Panics
///
/// When `cap` is not a power of two or is too small for the formula
/// (`input_rows + 1 > cap`): a silently exceeded cap would leak.
pub fn zk_input_height(input_rows: u64, min_height: u64, cap: Option<u64>) -> u64 {
    let needed = (input_rows + 1).next_power_of_two().max(min_height);
    match cap {
        None => needed,
        Some(c) => {
            assert!(c.is_power_of_two(), "--input-cap {c} is not a power of two");
            assert!(
                input_rows < c,
                "--input-cap {c} is too small: T_input needs {} rows (its {input_rows} literals and a pad row)",
                input_rows + 1
            );
            needed.max(c)
        }
    }
}

/// The canonical caps of `chunk_rows` (each chunk's real rows): per table the
/// largest [`line_table_height`] over the chunks, at least `min_height`.
pub fn zk_caps(chunk_rows: &[LineRows], min_height: u64) -> ZkCaps {
    let cap = |f: fn(&LineRows) -> u64| {
        chunk_rows
            .iter()
            .map(|r| line_table_height(f(r)))
            .max()
            .unwrap_or(1)
            .max(min_height)
    };
    ZkCaps {
        derived: cap(|r| r.derived),
        hint: cap(|r| r.hint),
        conflict: cap(|r| r.conflict),
    }
}

/// How a [`ZkLayout`] was cut.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZkCut {
    /// Consecutive chunks of this many derived lines ([`zk_chunks`]).
    Lines(usize),
    /// By row weight: every shard filled until a table reaches its cap
    /// ([`ZkLayout::by_weight`]).
    Weight,
}

/// A sharded ZK layout: contiguous line ranges,
/// every shard's line tables padded to the same [`ZkCaps`]; T_input (shard 0
/// only) at `input_height`, T_range at [`RANGE_ROWS`]. All shards therefore
/// share one shape, and a certificate reveals only the shard count and the
/// caps (via `degree_bits`): the cut points are not in it.
#[derive(Clone, Debug)]
pub struct ZkLayout {
    /// How the lines were cut.
    pub cut: ZkCut,
    /// Indices into the proof's derived lines, per shard.
    pub shards: Vec<Range<usize>>,
    /// Real rows per shard.
    pub rows: Vec<LineRows>,
    pub caps: ZkCaps,
    /// T_input's committed height (shard 0).
    pub input_height: u64,
}

impl ZkLayout {
    /// The layout of `lines` cut every `m` lines ([`zk_chunks`]), with the
    /// caps of its densest chunk.
    pub fn new(
        lines: &[LineRows],
        input_rows: u64,
        m: usize,
        min_height: u64,
        input_cap: Option<u64>,
    ) -> Self {
        Self::of_shards(ZkCut::Lines(m), zk_chunks(lines.len(), m), lines, input_rows, min_height, input_cap)
    }

    /// The layout of `lines` cut by row weight under `caps`: every shard
    /// takes lines until the next one would push a table past its cap
    /// ([`ZkCaps::fits`]). The terminal line stays with its predecessor (no
    /// shard holds only ⊥). The layout's caps are those of its fullest
    /// shards, at most `caps`.
    ///
    /// `None` when some line (or the final pair) does not fit `caps` alone.
    pub fn by_weight(
        lines: &[LineRows],
        input_rows: u64,
        caps: &ZkCaps,
        min_height: u64,
        input_cap: Option<u64>,
    ) -> Option<Self> {
        assert!(!lines.is_empty(), "proof has no derived lines");
        let n = lines.len();
        // Planning units: single lines, the terminal glued to its predecessor.
        let unit_end = |start: usize| if start + 2 >= n { n } else { start + 1 };
        let sum = |r: Range<usize>| lines[r].iter().fold(LineRows::default(), |a, &b| a.add(b));

        let mut shards = Vec::new();
        let (mut start, mut at, mut rows) = (0, 0, LineRows::default());
        while at < n {
            let end = unit_end(at);
            let unit = sum(at..end);
            if !caps.fits(unit) {
                return None;
            }
            let grown = rows.add(unit);
            if at > start && !caps.fits(grown) {
                shards.push(start..at);
                (start, rows) = (at, unit);
            } else {
                rows = grown;
            }
            at = end;
        }
        shards.push(start..n);
        Some(Self::of_shards(ZkCut::Weight, shards, lines, input_rows, min_height, input_cap))
    }

    fn of_shards(
        cut: ZkCut,
        shards: Vec<Range<usize>>,
        lines: &[LineRows],
        input_rows: u64,
        min_height: u64,
        input_cap: Option<u64>,
    ) -> Self {
        let rows: Vec<LineRows> = shards
            .iter()
            .map(|c| lines[c.clone()].iter().fold(LineRows::default(), |a, &b| a.add(b)))
            .collect();
        let caps = zk_caps(&rows, min_height);
        Self {
            cut,
            shards,
            rows,
            caps,
            input_height: zk_input_height(input_rows, min_height, input_cap),
        }
    }

    pub fn num_shards(&self) -> usize {
        self.shards.len()
    }

    /// Predicted prover peak: shard 0's (the shards share one shape and
    /// shard 0 also carries T_input), headroom included.
    pub fn peak_bytes(&self, model: &CostModel) -> u64 {
        model.capped_shard_bytes(&self.caps, Some(self.input_height))
    }
}

/// A sharded ZK layout cut by row weight whose predicted peak
/// ([`ZkLayout::peak_bytes`]) fits `budget`, with as few shards as this
/// search finds.
///
/// The caps are chosen first, then the lines are cut greedily under them
/// ([`ZkLayout::by_weight`]). Caps tried: for `e = 0, 1, …` the three tables'
/// total rows divided by `2^e` (so the caps keep the refutation's overall
/// row proportions), each raised to the height its largest single line
/// needs and to `min_height`; the first `e` that fits the budget is taken,
/// and then any single cap is doubled while the budget still allows it.
/// `e = 0` is one shard holding everything.
///
/// The smallest caps of all are the floor (every line alone, `min_height`),
/// so [`PlanError::OverBudget`] reports their peak as the exact minimum
/// budget.
pub fn plan_zk(
    lines: &[LineRows],
    input_rows: u64,
    model: &CostModel,
    min_height: u64,
    input_cap: Option<u64>,
    budget: u64,
) -> Result<ZkLayout, PlanError> {
    assert!(!lines.is_empty(), "proof has no derived lines");
    let input_height = zk_input_height(input_rows, min_height, input_cap);
    let cost = |caps: &ZkCaps| model.capped_shard_bytes(caps, Some(input_height));

    // The floor: the caps of the layout with one planning unit per shard.
    let floor = ZkLayout::new(lines, input_rows, 1, min_height, input_cap).caps;
    if cost(&floor) > budget {
        return Err(PlanError::OverBudget { budget, min_budget: cost(&floor) });
    }
    let total = lines.iter().fold(LineRows::default(), |a, &b| a.add(b));
    let scaled = |e: u32| {
        let cap = |rows: u64, floor: u64| line_table_height(rows.div_ceil(1 << e).max(1)).max(floor);
        ZkCaps {
            derived: cap(total.derived, floor.derived),
            hint: cap(total.hint, floor.hint),
            conflict: cap(total.conflict, floor.conflict),
        }
    };
    // Cost is non-increasing in e and reaches the floor's by e = 63.
    let mut caps = (0..64).map(scaled).find(|c| cost(c) <= budget).unwrap_or(floor);
    // Spend what is left of the budget on single tables, T_hint first: double
    // a cap while the budget allows and the cap can still be of use.
    let full = scaled(0);
    let get = |c: &ZkCaps, t: usize| [c.hint, c.derived, c.conflict][t];
    let doubled = |c: &ZkCaps, t: usize| {
        let mut c = *c;
        *[&mut c.hint, &mut c.derived, &mut c.conflict][t] *= 2;
        c
    };
    loop {
        let mut grew = false;
        for t in 0..3 {
            let next = doubled(&caps, t);
            if get(&caps, t) < get(&full, t) && cost(&next) <= budget {
                caps = next;
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    Ok(ZkLayout::by_weight(lines, input_rows, &caps, min_height, input_cap)
        .expect("the caps hold every line: they are at least the floor"))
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

    fn model() -> CostModel {
        CostModel {
            widths: TableWidths { input: 9, derived: 13, hint: 19, conflict: 16, range: 6 },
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

    /// The reserved pad row: a power-of-two row count doubles its height.
    #[test]
    fn line_tables_reserve_a_pad_row() {
        let heights: Vec<u64> = [1, 2, 3, 4, 7, 8, 9].map(line_table_height).to_vec();
        assert_eq!(heights, [2, 4, 4, 8, 8, 16, 16]);
        for r in 1..=1000 {
            let h = line_table_height(r);
            assert!(h.is_power_of_two() && h > r, "rows {r}: height {h}");
        }
    }

    #[test]
    #[should_panic(expected = "at least one real row")]
    fn empty_line_table_is_refused() {
        line_table_height(0);
    }

    /// Chunks of `m` lines aligned to the end: the remainder comes first,
    /// and the terminal line never sits alone.
    #[test]
    fn zk_chunks_align_to_the_end() {
        assert_eq!(zk_chunks(5, 5), [0..5]);
        assert_eq!(zk_chunks(5, 3), [0..2, 2..5]);
        assert_eq!(zk_chunks(5, 2), [0..1, 1..3, 3..5]);
        assert_eq!(zk_chunks(5, 1), [0..1, 1..2, 2..3, 3..5]); // terminal pair
        assert_eq!(zk_chunks(5, 4), [0..1, 1..5]);
        assert_eq!(zk_chunks(5, 9), [0..5]);
        assert_eq!(zk_chunks(6, 2), [0..2, 2..4, 4..6]);
        for n in 2..60 {
            for m in 1..=n + 1 {
                let c = zk_chunks(n, m);
                assert_eq!(c.first().unwrap().start, 0);
                assert_eq!(c.last().unwrap().end, n);
                assert!(c.windows(2).all(|w| w[0].end == w[1].start));
                assert!(c.iter().all(|r| !r.is_empty()));
                assert!(c.last().unwrap().len() >= 2, "n {n} m {m}: terminal alone");
                // Every chunk but the first (and, at m = 1, the last) has m lines:
                // the cut points depend on n only through the end.
                let inner = &c[1..c.len() - usize::from(m == 1 && c.len() > 1)];
                assert!(inner.iter().all(|r| r.len() == m), "n {n} m {m}");
                assert!(c[0].len() <= m.max(2), "n {n} m {m}");
            }
        }
    }

    /// Every shard of a canonical layout fits the caps, which are the
    /// per-table maxima and at least the floor.
    #[test]
    fn zk_layout_caps_cover_every_shard() {
        let lines = synthetic(1000);
        for m in [1, 7, 64, 333, 999, 1000] {
            let l = ZkLayout::new(&lines, 5000, m, 1024, None);
            assert!(l.rows.iter().all(|&r| l.caps.fits(r)), "m {m}");
            assert!(l.caps.derived >= 1024 && l.caps.hint >= 1024 && l.caps.conflict >= 1024);
            let max_hint = l.rows.iter().map(|r| line_table_height(r.hint)).max().unwrap();
            assert_eq!(l.caps.hint, max_hint.max(1024));
            assert_eq!(l.input_height, 8192);
            assert_eq!(l.num_shards(), zk_chunks(1000, m).len());
        }
        assert_eq!(zk_input_height(24, 1024, None), 1024);
        assert_eq!(zk_input_height(1023, 1024, None), 1024);
        assert_eq!(zk_input_height(1024, 1024, None), 2048); // reserved pad row
        assert_eq!(zk_input_height(24, 1024, Some(4096)), 4096);
    }

    /// Doubling `M` never shrinks the caps.
    #[test]
    fn zk_caps_monotone_under_doubling() {
        let lines = synthetic(3000);
        let mut m = 1;
        let mut prev = ZkLayout::new(&lines, 100, m, 1, None);
        while m < 3000 {
            m *= 2;
            let next = ZkLayout::new(&lines, 100, m, 1, None);
            assert!(next.caps.derived >= prev.caps.derived, "m {m}");
            assert!(next.caps.hint >= prev.caps.hint, "m {m}");
            assert!(next.caps.conflict >= prev.caps.conflict, "m {m}");
            prev = next;
        }
    }

    /// Weight cuts: every shard fits the caps, the shards partition the
    /// lines in order, no shard is only the terminal line, and no shard could
    /// have taken its successor's first line.
    #[test]
    fn by_weight_fills_every_shard() {
        let lines = synthetic(3000);
        for caps in [
            ZkCaps { derived: 1024, hint: 1024, conflict: 1024 },
            ZkCaps { derived: 1024, hint: 8192, conflict: 2048 },
            ZkCaps { derived: 1 << 20, hint: 1 << 20, conflict: 1 << 20 },
        ] {
            let l = ZkLayout::by_weight(&lines, 5000, &caps, 1024, None).unwrap();
            assert_eq!(l.cut, ZkCut::Weight);
            assert!(l.rows.iter().all(|&r| caps.fits(r)));
            assert!(l.caps.derived <= caps.derived && l.caps.hint <= caps.hint && l.caps.conflict <= caps.conflict);
            assert_eq!(l.shards.first().unwrap().start, 0);
            assert_eq!(l.shards.last().unwrap().end, lines.len());
            assert!(l.shards.windows(2).all(|w| w[0].end == w[1].start));
            assert!(l.shards.last().unwrap().len() >= 2, "the terminal line is never alone");
            for (i, w) in l.shards.windows(2).enumerate() {
                // The next planning unit: one line, or the final pair.
                let end = if w[1].start + 2 >= lines.len() { lines.len() } else { w[1].start + 1 };
                let unit = lines[w[1].start..end].iter().fold(LineRows::default(), |a, &b| a.add(b));
                assert!(!caps.fits(l.rows[i].add(unit)), "shard {i} was cut early");
            }
        }
        // A line that fits no cap.
        let tiny = ZkCaps { derived: 2, hint: 2, conflict: 2 };
        assert!(ZkLayout::by_weight(&lines, 5000, &tiny, 1, None).is_none());
    }

    /// On a refutation whose density varies, weight cuts need fewer shards
    /// than cutting every `M` lines under the same caps.
    #[test]
    fn by_weight_beats_fixed_lines_on_uneven_density() {
        // 2000 light lines (1 hint row each), then 200 heavy ones (100 each).
        let line = |hint: u64| LineRows { derived: 2, hint, conflict: 2 };
        let lines: Vec<LineRows> =
            (0..2000).map(|_| line(1)).chain((0..200).map(|_| line(100))).collect();
        let caps = ZkCaps { derived: 4096, hint: 4096, conflict: 4096 };
        let weight = ZkLayout::by_weight(&lines, 100, &caps, 1024, None).unwrap();
        // The largest M whose densest chunk still fits the caps.
        let m = (1..=lines.len())
            .rev()
            .find(|&m| {
                let l = ZkLayout::new(&lines, 100, m, 1024, None);
                l.rows.iter().all(|&r| caps.fits(r))
            })
            .unwrap();
        let fixed = ZkLayout::new(&lines, 100, m, 1024, None);
        assert!(weight.num_shards() < fixed.num_shards(), "{} vs {}", weight.num_shards(), fixed.num_shards());
    }

    /// The ZK planner returns a fitting layout, never more shards for more
    /// budget, and its error reports the exact minimum (one line per shard).
    #[test]
    fn plan_zk_fits_and_reports_the_minimum() {
        let lines = synthetic(3000);
        let m = model();
        let Err(PlanError::OverBudget { min_budget, .. }) = plan_zk(&lines, 1000, &m, 1024, None, 0) else {
            panic!("zero budget must fail");
        };
        assert_eq!(min_budget, ZkLayout::new(&lines, 1000, 1, 1024, None).peak_bytes(&m));
        assert!(plan_zk(&lines, 1000, &m, 1024, None, min_budget - 1).is_err());
        let mut budget = min_budget;
        let mut prev_shards = usize::MAX;
        while budget < 64 * min_budget {
            let l = plan_zk(&lines, 1000, &m, 1024, None, budget).unwrap();
            assert_eq!(l.cut, ZkCut::Weight);
            assert!(l.peak_bytes(&m) <= budget);
            assert!(l.rows.iter().all(|&r| l.caps.fits(r)));
            assert!(l.num_shards() <= prev_shards, "more budget must not mean more shards");
            prev_shards = l.num_shards();
            budget += budget / 5;
        }
        let all = plan_zk(&lines, 1000, &m, 1024, None, u64::MAX).unwrap();
        assert_eq!(all.num_shards(), 1);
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
}
