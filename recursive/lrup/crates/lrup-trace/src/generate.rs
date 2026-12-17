use std::collections::HashMap;
use std::fmt;
use std::ops::RangeInclusive;

use lrup_air::range::{RANGE_BITS, RANGE_ROWS};
use lrup_core::{LRUPLine, Lit, Proof};

use crate::types::*;

/// The most unit hints one derived clause may have (spec §0.5).
///
/// A non-unit hint row of unit hint `hidx` looks up the order offset
/// `hidx - 1 - s_u` in T_range, with `0 <= s_u < hidx` (`s_u = 0` for a literal
/// of the clause itself). With `k` unit hints the largest offset is `k - 1`,
/// reached when the last unit hint cites a clause literal, so every offset
/// fits T_range's 2^RANGE_BITS rows exactly when `k <= 2^RANGE_BITS`. The id-gap
/// limbs need no bound here: ids stay below 2^29 <= 2^(2 RANGE_BITS).
pub const MAX_UNITS_PER_LINE: usize = RANGE_ROWS;

/// A derived clause whose chain is too long for T_range: more than
/// [`MAX_UNITS_PER_LINE`] unit hints (hints before the conflict).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainTooLong {
    /// The derived line's id.
    pub line: u32,
    /// Its unit hints (all hints but the final conflict).
    pub units: usize,
}

impl fmt::Display for ChainTooLong {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "derived line {} has {} unit hints, but the range table (T_range, 2^{RANGE_BITS} rows) \
             allows at most 2^{RANGE_BITS} = {MAX_UNITS_PER_LINE} per derived clause \
             ({} hints including the conflict; spec §0.5)",
            self.line,
            self.units,
            MAX_UNITS_PER_LINE + 1,
        )
    }
}

impl std::error::Error for ChainTooLong {}

/// Check every derived clause against [`MAX_UNITS_PER_LINE`], the first one
/// over it is the error. Part of `validate_proof_shape`; trace generation
/// ([`TraceSource::new`]) checks it too.
pub fn check_chain_lengths(proof: &Proof) -> Result<(), ChainTooLong> {
    match proof
        .lrup_lines
        .iter()
        .find(|l| l.hints.len().saturating_sub(1) > MAX_UNITS_PER_LINE)
    {
        Some(l) => Err(ChainTooLong { line: l.id, units: l.hints.len() - 1 }),
        None => Ok(()),
    }
}

/// The whole refutation's trace. Requires the id layout
/// `validate_proof_shape` enforces (see [`TraceSource::new`]).
pub fn generate(proof: &Proof) -> Trace {
    TraceSource::new(proof).trace(&proof.lrup_lines, true)
}

/// Generates shard traces straight from the parsed proof (spec §9), so the
/// whole-refutation trace never exists.
///
/// Holds one citation count per clause — the only whole-refutation data a
/// shard's trace needs. A derived clause is provided once, by its own shard,
/// with its global `use_count`, and consumed wherever it is cited; cited
/// literals are read from the proof by id.
pub struct TraceSource<'a> {
    proof: &'a Proof,
    /// Id of the first clause (input or derived).
    base: u32,
    /// Citation count per clause, indexed by `id - base`.
    uses: Vec<u32>,
}

impl<'a> TraceSource<'a> {
    /// # Panics
    ///
    /// Unless clause ids are consecutive: inputs first, derived lines
    /// continuing directly after them (the layout `validate_proof_shape`
    /// enforces), when a hint cites an id outside that range, or when a
    /// derived clause has more unit hints than T_range can order-check
    /// ([`check_chain_lengths`]).
    pub fn new(proof: &'a Proof) -> Self {
        if let Err(e) = check_chain_lengths(proof) {
            panic!("{e}");
        }
        let ids = proof
            .inputs
            .iter()
            .map(|c| c.id)
            .chain(proof.lrup_lines.iter().map(|l| l.id));
        let base = ids.clone().next().unwrap_or(0);
        for (i, id) in ids.enumerate() {
            assert_eq!(
                id as u64,
                base as u64 + i as u64,
                "clause ids must be consecutive, derived lines directly after the inputs"
            );
        }

        let mut uses = vec![0u32; proof.inputs.len() + proof.lrup_lines.len()];
        for line in &proof.lrup_lines {
            for &h in &line.hints {
                let slot = h
                    .checked_sub(base)
                    .and_then(|i| uses.get_mut(i as usize))
                    .unwrap_or_else(|| panic!("line {} cites unknown clause {h}", line.id));
                *slot += 1;
            }
        }
        Self { proof, base, uses }
    }

    fn clause(&self, id: u32) -> &'a [Lit] {
        let i = (id - self.base) as usize;
        let n_inputs = self.proof.inputs.len();
        if i < n_inputs {
            &self.proof.inputs[i].lits
        } else {
            &self.proof.lrup_lines[i - n_inputs].clause_lits
        }
    }

    fn use_count(&self, id: u32) -> u32 {
        self.uses[(id - self.base) as usize]
    }

    /// The trace of derived lines `ids` (by id), plus T_input when
    /// `with_input`. RANGE multiplicities count this shard's lookups only.
    pub fn shard(&self, ids: RangeInclusive<u32>, with_input: bool) -> Trace {
        let derived_base = self.base + self.proof.inputs.len() as u32;
        let lines: &[LRUPLine] = if ids.is_empty() {
            &[]
        } else {
            let first = (ids.start() - derived_base) as usize;
            let last = (ids.end() - derived_base) as usize;
            &self.proof.lrup_lines[first..=last]
        };
        self.trace(lines, with_input)
    }

    fn trace(&self, lines: &[LRUPLine], with_input: bool) -> Trace {
        let mut mem_demand: HashMap<(u32, u32, Lit), u32> = HashMap::new();

        let mut hint_rows = Vec::new();
        let mut conflict_rows = Vec::new();
        let mut range_mults = vec![0u32; RANGE_ROWS];

        for line in lines {
            let mut assignment: HashMap<u32, (i32, u32)> = HashMap::new();
            for &lit in &line.clause_lits {
                let var = lit.unsigned_abs();
                let sign = if lit > 0 { -1 } else { 1 };
                assignment.insert(var, (sign, 0));
            }

            let num_hints = line.hints.len();
            let mut unit_index: u32 = 0;

            for (i, &hint_id) in line.hints.iter().enumerate() {
                let hint_clause = self.clause(hint_id);
                let is_conflict = i == num_hints - 1;

                if is_conflict {
                    emit_conflict(
                        line.id,
                        hint_id,
                        hint_clause,
                        &assignment,
                        &mut conflict_rows,
                        &mut mem_demand,
                        &mut range_mults,
                    );
                } else {
                    unit_index += 1;
                    let unit_lit = emit_hint(
                        line.id,
                        hint_id,
                        unit_index,
                        hint_clause,
                        &assignment,
                        &mut hint_rows,
                        &mut mem_demand,
                        &mut range_mults,
                    );
                    let var = unit_lit.unsigned_abs();
                    let sign = if unit_lit > 0 { 1 } else { -1 };
                    assignment.insert(var, (sign, unit_index));
                }
            }
        }

        for row in &mut hint_rows {
            if row.is_unit {
                row.mult = mem_demand
                    .get(&(row.line, row.hidx, -row.lit))
                    .copied()
                    .unwrap_or(0);
            }
        }

        let input_rows = if with_input {
            self.input_rows()
        } else {
            Vec::new()
        };
        let derived_rows = self.derived_rows(lines, &mem_demand);

        Trace {
            input_rows,
            derived_rows,
            hint_rows,
            conflict_rows,
            range_mults,
        }
    }

    fn input_rows(&self) -> Vec<InputRow> {
        let mut rows = Vec::new();
        for c in &self.proof.inputs {
            let len = c.lits.len() as u32;
            let use_count = self.use_count(c.id);
            for (j, &lit) in c.lits.iter().enumerate() {
                rows.push(InputRow {
                    id: c.id,
                    pos: (j + 1) as u32,
                    lit,
                    is_last: j + 1 == len as usize,
                    use_count,
                });
            }
        }
        rows
    }

    fn derived_rows(
        &self,
        lines: &[LRUPLine],
        mem_demand: &HashMap<(u32, u32, Lit), u32>,
    ) -> Vec<DerivedRow> {
        let mut rows = Vec::new();

        for line in lines {
            let clause_lits = &line.clause_lits;
            if clause_lits.is_empty() {
                continue;
            }
            let len = clause_lits.len() as u32;
            let use_count = self.use_count(line.id);

            for (j, &lit) in clause_lits.iter().enumerate() {
                let mult = mem_demand.get(&(line.id, 0, lit)).copied().unwrap_or(0);
                rows.push(DerivedRow {
                    id: line.id,
                    pos: (j + 1) as u32,
                    lit,
                    is_last: j + 1 == len as usize,
                    use_count,
                    mult,
                });
            }
        }

        rows
    }
}

fn id_gap(line: u32, h: u32) -> (u32, u32) {
    let gap = line - 1 - h;
    let lo = gap & (RANGE_ROWS as u32 - 1);
    let hi = gap >> RANGE_BITS;
    (lo, hi)
}

#[allow(clippy::too_many_arguments)]
fn emit_hint(
    line_id: u32,
    hint_id: u32,
    hidx: u32,
    hint_clause: &[Lit],
    assignment: &HashMap<u32, (i32, u32)>,
    rows: &mut Vec<HintRow>,
    mem_demand: &mut HashMap<(u32, u32, Lit), u32>,
    range_mults: &mut [u32],
) -> Lit {
    let len = hint_clause.len() as u32;
    let (lo, hi) = id_gap(line_id, hint_id);
    // The unit row carries the gap's high limb in `s_u`: its R_ord lookup
    // value hidx - 1 - s_u is then exactly `hi`.
    let unit_s_u = hidx as i64 - 1 - hi as i64;
    let mut unit_lit: Option<Lit> = None;
    let mut seen: u32 = 0;

    for (j, &lit) in hint_clause.iter().enumerate() {
        let var = lit.unsigned_abs();
        let is_unit = assignment.get(&var).is_none();

        if is_unit {
            unit_lit = Some(lit);
            seen += 1;
        }

        let s_u = if is_unit {
            unit_s_u
        } else {
            let (_, u_idx) = assignment[&var];
            *mem_demand.entry((line_id, u_idx, lit)).or_default() += 1;
            let range_val = (hidx - 1 - u_idx) as usize;
            range_mults[range_val] += 1;
            u_idx as i64
        };

        let is_last = j + 1 == len as usize;
        rows.push(HintRow {
            line: line_id,
            h: hint_id,
            hidx,
            pos: (j + 1) as u32,
            lit,
            is_unit,
            s_u,
            seen,
            last: is_last,
            mult: 0,
        });
    }

    // R_gap (lo) and the unit row's R_ord (hi).
    range_mults[lo as usize] += 1;
    range_mults[hi as usize] += 1;

    unit_lit.expect("hint must have exactly one unit literal")
}

fn emit_conflict(
    line_id: u32,
    hint_id: u32,
    hint_clause: &[Lit],
    assignment: &HashMap<u32, (i32, u32)>,
    rows: &mut Vec<ConflictRow>,
    mem_demand: &mut HashMap<(u32, u32, Lit), u32>,
    range_mults: &mut [u32],
) {
    let len = hint_clause.len() as u32;
    let (lo, hi) = id_gap(line_id, hint_id);

    for (j, &lit) in hint_clause.iter().enumerate() {
        let var = lit.unsigned_abs();
        let (_, u_idx) = assignment[&var];
        *mem_demand.entry((line_id, u_idx, lit)).or_default() += 1;

        let is_last = j + 1 == len as usize;
        rows.push(ConflictRow {
            line: line_id,
            h: hint_id,
            pos: (j + 1) as u32,
            lit,
            s_u: u_idx,
            last: is_last,
            hi: if is_last { hi } else { 0 },
        });
    }

    range_mults[lo as usize] += 1;
    range_mults[hi as usize] += 1;
}

#[cfg(test)]
mod tests {
    use super::*;
    use lrup_core::parse_lrup;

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

    #[test]
    fn trace_tiny() {
        let proof = parse_lrup(TINY);
        let trace = generate(&proof);

        assert_eq!(trace.input_rows.len(), 24);

        let clause1_rows: Vec<_> = trace.input_rows.iter().filter(|r| r.id == 1).collect();
        assert!(clause1_rows.iter().all(|r| r.use_count == 1));

        assert!(!trace.derived_rows.is_empty());

        for line in &proof.lrup_lines {
            let conflict_copies: Vec<_> = trace
                .conflict_rows
                .iter()
                .filter(|r| r.line == line.id && r.last)
                .collect();
            assert_eq!(
                conflict_copies.len(),
                1,
                "line {} should have 1 conflict",
                line.id
            );
        }

        for row in &trace.hint_rows {
            if row.last {
                assert_eq!(row.seen, 1, "hint copy must have exactly one unit");
            }
        }
    }

    #[test]
    fn derived_structure() {
        let proof = parse_lrup(TINY);
        let trace = generate(&proof);

        // Line 9: clause_lits=[1,2] → 2 derived rows
        let line9: Vec<_> = trace.derived_rows.iter().filter(|r| r.id == 9).collect();
        assert_eq!(line9.len(), 2);
        assert_eq!(line9[0].pos, 1);
        assert_eq!(line9[0].lit, 1);
        assert!(!line9[0].is_last);
        assert_eq!(line9[1].pos, 2);
        assert_eq!(line9[1].lit, 2);
        assert!(line9[1].is_last);

        // Line 13: clause_lits=[] → no derived rows
        let line13: Vec<_> = trace.derived_rows.iter().filter(|r| r.id == 13).collect();
        assert_eq!(line13.len(), 0);
    }

    #[test]
    fn hint_ramp_and_gap_fold() {
        let proof = parse_lrup(TINY);
        let trace = generate(&proof);

        for line in &proof.lrup_lines {
            // Copies of a line are contiguous and carry hidx 1..k in order
            // (the H8 ramp; the line's end is where `line` steps, Δ = 1).
            let rows: Vec<_> = trace.hint_rows.iter().filter(|r| r.line == line.id).collect();
            let hidxs: Vec<u32> = rows.iter().filter(|r| r.last).map(|r| r.hidx).collect();
            let expected: Vec<u32> = (1..=hidxs.len() as u32).collect();
            assert_eq!(hidxs, expected, "line {} hidx ramp", line.id);
        }

        // Unit rows carry hi in s_u: hidx - 1 - s_u == (line - 1 - h) >> RANGE_BITS.
        for r in trace.hint_rows.iter().filter(|r| r.is_unit) {
            let hi = ((r.line - 1 - r.h) >> RANGE_BITS) as i64;
            assert_eq!(r.hidx as i64 - 1 - r.s_u, hi);
        }
    }

    /// A refutation whose first derived clause (y) has a chain of `units`
    /// unit hints, the last citing the clause literal y (unit index 0), so
    /// its order offset is the worst case `units - 1`:
    ///   C_1 = (x1), C_i = (-x_{i-1} x_i) for 1 < i < units,
    ///   C_units = (y -x_{units-1} x_units), C_{units+1} = (-x_units),
    ///   C_{units+2} = (-y); y = var units+1.
    /// Line units+3 derives (y) from C_1..C_{units+1}; the terminal ⊥ from
    /// (y) and (-y).
    fn long_chain(units: u32) -> Proof {
        use lrup_core::{InputClause, ProofHeader};
        let y = units as i32 + 1;
        let mut lits: Vec<Vec<Lit>> = vec![vec![1]];
        lits.extend((2..units as i32).map(|i| vec![-(i - 1), i]));
        lits.push(vec![y, -(units as i32 - 1), units as i32]);
        lits.push(vec![-(units as i32)]);
        lits.push(vec![-y]);
        let inputs: Vec<InputClause> = lits
            .into_iter()
            .enumerate()
            .map(|(i, lits)| InputClause { id: i as u32 + 1, lits })
            .collect();
        let n = inputs.len() as u32;
        let lrup_lines = vec![
            LRUPLine { id: n + 1, clause_lits: vec![y], hints: (1..=units + 1).collect() },
            LRUPLine { id: n + 2, clause_lits: vec![], hints: vec![n + 1, n] },
        ];
        Proof {
            header: ProofHeader { num_vars: y as u32, num_input_clauses: n },
            inputs,
            lrup_lines,
        }
    }

    /// A chain of exactly 2^RANGE_BITS units: its largest order offset is the
    /// table's last value, and the trace generates.
    #[test]
    fn chain_at_the_range_bound() {
        let proof = long_chain(MAX_UNITS_PER_LINE as u32);
        assert_eq!(check_chain_lengths(&proof), Ok(()));
        let trace = generate(&proof);
        assert_eq!(trace.range_mults.len(), RANGE_ROWS);
        let max_offset = trace
            .hint_rows
            .iter()
            .filter(|r| !r.is_unit)
            .map(|r| r.hidx as i64 - 1 - r.s_u)
            .max();
        assert_eq!(max_offset, Some(RANGE_ROWS as i64 - 1), "the table's last value is used");
        assert!(trace.range_mults[RANGE_ROWS - 1] >= 1);
    }

    /// One unit more is rejected by the check, and trace generation stops
    /// with the same message instead of indexing past T_range.
    #[test]
    fn chain_over_the_range_bound() {
        let proof = long_chain(MAX_UNITS_PER_LINE as u32 + 1);
        let n = proof.inputs.len() as u32;
        let err = check_chain_lengths(&proof).unwrap_err();
        assert_eq!(err, ChainTooLong { line: n + 1, units: MAX_UNITS_PER_LINE + 1 });
        assert!(err.to_string().contains("at most 2^"), "{err}");

        let panic = std::panic::catch_unwind(|| generate(&proof)).unwrap_err();
        let msg = panic.downcast_ref::<String>().expect("formatted panic message");
        assert_eq!(*msg, err.to_string());
    }
}
