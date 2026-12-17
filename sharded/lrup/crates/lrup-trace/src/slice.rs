//! Cut a whole-refutation trace into one shard's trace (spec §9).
//!
//! Non-streaming: it needs the full trace, so it bounds nothing by itself.
//! It is the reference [`crate::TraceSource::shard`] must reproduce.

use std::ops::RangeInclusive;

use lrup_air::range::{RANGE_BITS, RANGE_ROWS};

use crate::types::*;

/// The rows of derived lines `lines`, plus T_input when `with_input`.
///
/// Every row keeps its whole-refutation values. In particular a derived
/// row's `use_count` counts citations from every shard: the clause is
/// provided once, by its own shard, and consumed wherever it is cited. Only
/// the RANGE multiplicities are shard-local; they are recounted from the
/// sliced rows.
pub fn slice(trace: &Trace, lines: RangeInclusive<u32>, with_input: bool) -> Trace {
    let hint_rows: Vec<HintRow> = trace
        .hint_rows
        .iter()
        .filter(|r| lines.contains(&r.line))
        .cloned()
        .collect();
    let conflict_rows: Vec<ConflictRow> = trace
        .conflict_rows
        .iter()
        .filter(|r| lines.contains(&r.line))
        .cloned()
        .collect();
    let range_mults = range_mults(&hint_rows, &conflict_rows);

    Trace {
        input_rows: if with_input {
            trace.input_rows.clone()
        } else {
            Vec::new()
        },
        derived_rows: trace
            .derived_rows
            .iter()
            .filter(|r| lines.contains(&r.id))
            .cloned()
            .collect(),
        hint_rows,
        conflict_rows,
        range_mults,
    }
}

/// RANGE lookups issued by these rows, as `generate` counts them: one per
/// non-unit hint row (unit-index order), and per copy the id gap's low and
/// high limbs.
fn range_mults(hint_rows: &[HintRow], conflict_rows: &[ConflictRow]) -> Vec<u32> {
    let mut mults = vec![0u32; RANGE_ROWS];
    let mut gap = |line: u32, h: u32| {
        let gap = line - 1 - h;
        mults[(gap as usize) & (RANGE_ROWS - 1)] += 1;
        mults[(gap >> RANGE_BITS) as usize] += 1;
    };
    for r in conflict_rows.iter().filter(|r| r.last) {
        gap(r.line, r.h);
    }
    for r in hint_rows.iter().filter(|r| r.last) {
        gap(r.line, r.h);
    }
    for r in hint_rows.iter().filter(|r| !r.is_unit) {
        mults[(r.hidx as i64 - 1 - r.s_u) as usize] += 1;
    }
    mults
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generate;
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

    /// Recounting RANGE over the whole range reproduces `generate`.
    #[test]
    fn full_slice_is_identity() {
        let full = generate(&parse_lrup(TINY));
        let s = slice(&full, 9..=13, true);
        assert_eq!(s.range_mults, full.range_mults);
        assert_eq!(s.input_rows.len(), full.input_rows.len());
        assert_eq!(s.derived_rows.len(), full.derived_rows.len());
        assert_eq!(s.hint_rows.len(), full.hint_rows.len());
        assert_eq!(s.conflict_rows.len(), full.conflict_rows.len());
    }

    /// Shards partition every table, and their RANGE counts add up.
    #[test]
    fn shards_partition_the_trace() {
        let full = generate(&parse_lrup(TINY));
        let shards = [slice(&full, 9..=10, true), slice(&full, 11..=13, false)];

        let sum = |f: fn(&Trace) -> usize| shards.iter().map(f).sum::<usize>();
        assert_eq!(sum(|t| t.input_rows.len()), full.input_rows.len());
        assert_eq!(sum(|t| t.derived_rows.len()), full.derived_rows.len());
        assert_eq!(sum(|t| t.hint_rows.len()), full.hint_rows.len());
        assert_eq!(sum(|t| t.conflict_rows.len()), full.conflict_rows.len());

        let summed: Vec<u32> = (0..RANGE_ROWS)
            .map(|i| shards.iter().map(|t| t.range_mults[i]).sum())
            .collect();
        assert_eq!(summed, full.range_mults);
    }

    /// The streaming generator reproduces the reference slicer on every
    /// contiguous split of TINY's lines into at most three shards.
    #[test]
    fn trace_source_matches_slice() {
        let proof = parse_lrup(TINY);
        let full = generate(&proof);
        let source = crate::TraceSource::new(&proof);
        for a in 9..=13 {
            for b in a..=13 {
                for (lo, hi) in [(9, a), (a + 1, b), (b + 1, 13)] {
                    if lo > hi {
                        continue;
                    }
                    let with_input = lo == 9;
                    assert_eq!(
                        source.shard(lo..=hi, with_input),
                        slice(&full, lo..=hi, with_input),
                        "shard {lo}..={hi}"
                    );
                }
            }
        }
    }
}
