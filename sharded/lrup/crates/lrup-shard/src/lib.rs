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

    /// Predicted peak bytes of one shard, headroom included. T_range's cells
    /// (counted by [`Self::shard_cells`]) are charged at
    /// `range_bytes_per_cell`, everything else at `bytes_per_cell`.
    pub fn shard_bytes(&self, rows: LineRows, input_rows: Option<u64>) -> u64 {
        let cells = self.shard_cells(rows, input_rows);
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
