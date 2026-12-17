use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
use p3_matrix::dense::RowMajorMatrix;

use lrup_core::Lit;
use lrup_shard::line_table_height;
use lrup_trace::Trace;

use crate::config::{Challenge, Val};
use crate::zk_ids::IdMap;

type F = Val;

fn lit_to_f(lit: Lit) -> F {
    if lit >= 0 {
        F::from_u32(lit as u32)
    } else { //lit is already negative, so -lit is positive and fits in u32
        -F::from_u32((-lit) as u32)
    }
}

fn bool_to_f(b: bool) -> F {
    if b { F::ONE } else { F::ZERO }
}

fn u32_to_f(v: u32) -> F {
    F::from_u32(v)
}

/// The terminal-mask cells appended to every row of a ZK main trace
///: the offset's basis coefficients, the same on every
/// row (the fork reads row 0). Empty in non-ZK mode (`None`), which leaves
/// the trace exactly the non-ZK layout.
fn mask_cells(mask: Option<Challenge>) -> Vec<F> {
    mask.map_or_else(Vec::new, |d| d.as_basis_coefficients_slice().to_vec())
}

fn i64_to_f(v: i64) -> F {
    if v >= 0 {
        F::from_u64(v as u64)
    } else {
        -F::from_u64(v.unsigned_abs())
    }
}

/// Build the InputAir main trace (width=1: just the `use` column), at least
/// `min_height` rows (a power of two: 1 non-ZK, `ZK_MIN_HEIGHT` in ZK mode;
/// it must match `PaddedInputAir`'s preprocessed height).
/// Preprocessed trace is built by PaddedInputAir.
///
/// Every builder takes `mask`: `Some(d)` in ZK mode appends the terminal-mask
/// columns holding `d` ([`mask_cells`]), `None` keeps the non-ZK layout.
pub fn input_main_trace(trace: &Trace, min_height: usize, mask: Option<Challenge>) -> RowMajorMatrix<F> {
    let m = mask_cells(mask);
    let width = 1 + m.len();
    let num_rows = trace.input_rows.len();
    let height = num_rows.next_power_of_two().max(min_height);
    let mut v = Vec::with_capacity(height * width);
    for row in &trace.input_rows {
        v.push(u32_to_f(row.use_count));
        v.extend_from_slice(&m);
    }
    for _ in num_rows..height {
        v.push(F::ZERO);
        v.extend_from_slice(&m);
    }
    RowMajorMatrix::new(v, width)
}

/// Build the DerivedAir main trace (width=7). Always ends in at least one
/// pad row ([`line_table_height`]), which the degree-2 last-row constraint
/// `is_real = 0` needs; at least `min_height` rows (a power of two).
/// Columns: id, pos, lit, is_last, use, mult, is_real.
pub fn derived_main_trace(
    trace: &Trace,
    id_end: u32,
    is_final: bool,
    min_height: usize,
    mask: Option<Challenge>,
) -> RowMajorMatrix<F> {
    let m = mask_cells(mask);
    let num_rows = trace.derived_rows.len();
    let height = (line_table_height(num_rows as u64) as usize).max(min_height);
    let width = 7 + m.len();
    let mut v = Vec::with_capacity(height * width);

    for row in &trace.derived_rows {
        v.push(u32_to_f(row.id));
        v.push(u32_to_f(row.pos));
        v.push(lit_to_f(row.lit));
        v.push(bool_to_f(row.is_last));
        v.push(u32_to_f(row.use_count));
        v.push(u32_to_f(row.mult));
        v.push(F::ONE); // is_real
        v.extend_from_slice(&m);
    }

    // Pad fill (spec §3): id steps once to id_end - is_final + 1 then holds
    // (D1 from the last real row, whose id D7 pins to id_end - is_final);
    // pos ramps from 1; everything else 0.
    let pad_id = u32_to_f(id_end - is_final as u32 + 1);
    for i in 0..(height - num_rows) {
        v.push(pad_id);                      // id
        v.push(u32_to_f((i + 1) as u32));    // pos: ramps 1,2,3,...
        v.push(F::ZERO);                     // lit
        v.push(F::ZERO);                     // is_last
        v.push(F::ZERO);                     // use
        v.push(F::ZERO);                     // mult
        v.push(F::ZERO);                     // is_real
        v.extend_from_slice(&m);
    }

    RowMajorMatrix::new(v, width)
}

/// Build the HintAir main trace (width=11). Always ends in at least one pad
/// row ([`line_table_height`]).
/// Columns: line, h, hidx, pos, lit, is_unit, s_u, seen, last, mult, is_real.
pub fn hint_main_trace(
    trace: &Trace,
    id_end: u32,
    min_height: usize,
    mask: Option<Challenge>,
) -> RowMajorMatrix<F> {
    let m = mask_cells(mask);
    let num_rows = trace.hint_rows.len();
    let height = (line_table_height(num_rows as u64) as usize).max(min_height);
    let width = 11 + m.len();
    let mut v = Vec::with_capacity(height * width);

    for row in &trace.hint_rows {
        v.push(u32_to_f(row.line));
        v.push(u32_to_f(row.h));
        v.push(u32_to_f(row.hidx));
        v.push(u32_to_f(row.pos));
        v.push(lit_to_f(row.lit));
        v.push(bool_to_f(row.is_unit));
        v.push(i64_to_f(row.s_u));
        v.push(u32_to_f(row.seen));
        v.push(bool_to_f(row.last));
        v.push(u32_to_f(row.mult));
        v.push(F::ONE); // is_real
        v.extend_from_slice(&m);
    }

    // Pad fill (spec §3): line=id_end+1 then holds; hidx=1; pos ramps from 1;
    // is_unit=1 (H6); everything else 0.
    let pad_line = u32_to_f(id_end + 1);
    for i in 0..(height - num_rows) {
        v.push(pad_line);                    // line
        v.push(F::ZERO);                     // h
        v.push(F::ONE);                      // hidx = 1
        v.push(u32_to_f((i + 1) as u32));   // pos: ramps 1,2,3,...
        v.push(F::ZERO);                     // lit
        v.push(F::ONE);                      // is_unit (forced by H6)
        v.push(F::ZERO);                     // s_u
        v.push(F::ZERO);                     // seen
        v.push(F::ZERO);                     // last
        v.push(F::ZERO);                     // mult
        v.push(F::ZERO);                     // is_real
        v.extend_from_slice(&m);
    }

    RowMajorMatrix::new(v, width)
}

/// Build the ConflictAir main trace (width=8). Always ends in at least one
/// pad row ([`line_table_height`]).
/// Columns: line, h, pos, lit, s_u, last, hi, is_real.
pub fn conflict_main_trace(
    trace: &Trace,
    id_end: u32,
    min_height: usize,
    mask: Option<Challenge>,
) -> RowMajorMatrix<F> {
    let m = mask_cells(mask);
    let num_rows = trace.conflict_rows.len();
    let height = (line_table_height(num_rows as u64) as usize).max(min_height);
    let width = 8 + m.len();
    let mut v = Vec::with_capacity(height * width);

    for row in &trace.conflict_rows {
        v.push(u32_to_f(row.line));
        v.push(u32_to_f(row.h));
        v.push(u32_to_f(row.pos));
        v.push(lit_to_f(row.lit));
        v.push(u32_to_f(row.s_u));
        v.push(bool_to_f(row.last));
        v.push(u32_to_f(row.hi));
        v.push(F::ONE); // is_real
        v.extend_from_slice(&m);
    }

    // Pad fill (spec §3): line=id_end+1 then holds; pos ramps from 1;
    // everything else 0.
    let pad_line = u32_to_f(id_end + 1);
    for i in 0..(height - num_rows) {
        v.push(pad_line);                    // line
        v.push(F::ZERO);                     // h
        v.push(u32_to_f((i + 1) as u32));   // pos: ramps 1,2,3,...
        v.push(F::ZERO);                     // lit
        v.push(F::ZERO);                     // s_u
        v.push(F::ZERO);                     // last
        v.push(F::ZERO);                     // hi
        v.push(F::ZERO);                     // is_real
        v.extend_from_slice(&m);
    }

    RowMajorMatrix::new(v, width)
}

/// Build the RangeAir main trace (width=1: multiplicity column).
/// Height is always 2^RANGE_BITS.
pub fn range_main_trace(trace: &Trace, mask: Option<Challenge>) -> RowMajorMatrix<F> {
    assert_eq!(trace.range_mults.len(), lrup_air::range::RANGE_ROWS);
    let m = mask_cells(mask);
    if m.is_empty() {
        let v: Vec<F> = trace.range_mults.iter().map(|&m| u32_to_f(m)).collect();
        return RowMajorMatrix::new(v, 1);
    }
    let width = 1 + m.len();
    let mut v = Vec::with_capacity(trace.range_mults.len() * width);
    for &mult in &trace.range_mults {
        v.push(u32_to_f(mult));
        v.extend_from_slice(&m);
    }
    RowMajorMatrix::new(v, width)
}

// ---------------------------------------------------------------------------
// ZK private formula

/// ZK T_input main trace: `use` and the terminal-mask columns, at exactly
/// `height` rows (the committed skeleton's height, `ZkInputAir::height`).
pub fn zk_input_main_trace(trace: &Trace, height: usize, mask: Option<Challenge>) -> RowMajorMatrix<F> {
    let m = mask_cells(mask);
    let width = 1 + m.len();
    assert!(trace.input_rows.len() < height, "T_input needs a reserved pad row");
    let mut v = Vec::with_capacity(height * width);
    for row in &trace.input_rows {
        v.push(u32_to_f(row.use_count));
        v.extend_from_slice(&m);
    }
    for _ in trace.input_rows.len()..height {
        v.push(F::ZERO);
        v.extend_from_slice(&m);
    }
    RowMajorMatrix::new(v, width)
}

/// Insert the `is_first` column (1 on row 0, else 0) of an anchored line
/// table (`lrup_air::anchor::Anchor::Bus`) at column `at`: after the
/// table's own columns, before the terminal-mask columns.
pub fn with_is_first(m: RowMajorMatrix<F>, at: usize) -> RowMajorMatrix<F> {
    let w = m.width;
    assert!(at <= w);
    let mut v = Vec::with_capacity(m.values.len() + m.values.len() / w);
    for (r, row) in m.values.chunks_exact(w).enumerate() {
        v.extend_from_slice(&row[..at]);
        v.push(bool_to_f(r == 0));
        v.extend_from_slice(&row[at..]);
    }
    RowMajorMatrix::new(v, w + 1)
}

/// ZK T_range main trace (`ZkRangeAir`): `val = 0..2^RANGE_BITS`, the
/// trace's multiplicity `mult`, then the mask. (T_input has no RANGE
/// lookup: its literals are checked nonzero locally, I8' in `input_zk.rs`.)
pub fn zk_range_main_trace(trace: &Trace, mask: Option<Challenge>) -> RowMajorMatrix<F> {
    zk_range_main_trace_of(&trace.range_mults, mask)
}

/// [`zk_range_main_trace`] over explicit multiplicities.
pub fn zk_range_main_trace_of(mults: &[u32], mask: Option<Challenge>) -> RowMajorMatrix<F> {
    assert_eq!(mults.len(), lrup_air::range::RANGE_ROWS);
    let m = mask_cells(mask);
    let width = 2 + m.len();
    let mut v = Vec::with_capacity(mults.len() * width);
    for (i, &mult) in mults.iter().enumerate() {
        v.push(F::from_usize(i));
        v.push(u32_to_f(mult));
        v.extend_from_slice(&m);
    }
    RowMajorMatrix::new(v, width)
}

// ---------------------------------------------------------------------------
// Sharded ZK with private shard boundaries: the line
// tables over renumbered ids ([`IdMap`]). The trace keeps its original ids;
// only these builders see the new ones, so the id-gap limbs and the RANGE
// multiplicities are recomputed here.

/// The limbs `(lo, hi)` of the id gap `line − 1 − h`, both below `2^RANGE_BITS`.
fn gap_limbs(line: u64, h: u64) -> (u64, u64) {
    use lrup_air::range::{RANGE_BITS, RANGE_ROWS};
    assert!(h < line, "a line cites a clause that is not earlier (line {line}, hint {h})");
    let gap = line - 1 - h;
    let hi = gap >> RANGE_BITS;
    assert!(
        hi < RANGE_ROWS as u64,
        "id gap {gap} (line {line}, hint {h}) does not fit two {RANGE_BITS}-bit limbs"
    );
    (gap & (RANGE_ROWS as u64 - 1), hi)
}

/// [`derived_main_trace`] over renumbered ids, for `PrivDerivedAir`. The
/// first padding row carries `mult = conflict_pad_rows`: its MEM entry
/// `(pad id [+ 1 in the final shard], 0, 0, 0)` is what every padding row of
/// the shard's T_conflict looks up.
pub fn priv_derived_main_trace(
    trace: &Trace,
    ids: &IdMap,
    conflict_pad_rows: usize,
    min_height: usize,
    mask: Option<Challenge>,
) -> RowMajorMatrix<F> {
    let m = mask_cells(mask);
    let num_rows = trace.derived_rows.len();
    let height = (line_table_height(num_rows as u64) as usize).max(min_height);
    let width = 7 + m.len();
    let mut v = Vec::with_capacity(height * width);

    for row in &trace.derived_rows {
        v.push(F::from_u64(ids.apply(row.id)));
        v.push(u32_to_f(row.pos));
        v.push(lit_to_f(row.lit));
        v.push(bool_to_f(row.is_last));
        v.push(u32_to_f(row.use_count));
        v.push(u32_to_f(row.mult));
        v.push(F::ONE); // is_real
        v.extend_from_slice(&m);
    }

    // Pad fill: id steps once to (last real id) + 1 then holds; pos ramps
    // from 1; mult on the first padding row answers T_conflict's padding.
    let last = trace.derived_rows.last().expect("T_derived needs a real row");
    let pad_id = F::from_u64(ids.apply(last.id) + 1);
    for i in 0..(height - num_rows) {
        v.push(pad_id);                      // id
        v.push(u32_to_f((i + 1) as u32));    // pos: ramps 1,2,3,...
        v.push(F::ZERO);                     // lit
        v.push(F::ZERO);                     // is_last
        v.push(F::ZERO);                     // use
        v.push(if i == 0 { F::from_usize(conflict_pad_rows) } else { F::ZERO }); // mult
        v.push(F::ZERO);                     // is_real
        v.extend_from_slice(&m);
    }

    RowMajorMatrix::new(v, width)
}

/// [`hint_main_trace`] over renumbered ids, for `PrivHintAir`. A unit row's
/// `s_u` carries the high limb of the *renumbered* gap.
pub fn priv_hint_main_trace(
    trace: &Trace,
    ids: &IdMap,
    min_height: usize,
    mask: Option<Challenge>,
) -> RowMajorMatrix<F> {
    let m = mask_cells(mask);
    let num_rows = trace.hint_rows.len();
    let height = (line_table_height(num_rows as u64) as usize).max(min_height);
    let width = 11 + m.len();
    let mut v = Vec::with_capacity(height * width);

    for row in &trace.hint_rows {
        let (line, h) = (ids.apply(row.line), ids.apply(row.h));
        let s_u = if row.is_unit {
            i64::from(row.hidx) - 1 - gap_limbs(line, h).1 as i64
        } else {
            row.s_u
        };
        v.push(F::from_u64(line));
        v.push(F::from_u64(h));
        v.push(u32_to_f(row.hidx));
        v.push(u32_to_f(row.pos));
        v.push(lit_to_f(row.lit));
        v.push(bool_to_f(row.is_unit));
        v.push(i64_to_f(s_u));
        v.push(u32_to_f(row.seen));
        v.push(bool_to_f(row.last));
        v.push(u32_to_f(row.mult));
        v.push(F::ONE); // is_real
        v.extend_from_slice(&m);
    }

    let last = trace.hint_rows.last().expect("T_hint needs a real row");
    let pad_line = F::from_u64(ids.apply(last.line) + 1);
    for i in 0..(height - num_rows) {
        v.push(pad_line);                    // line
        v.push(F::ZERO);                     // h
        v.push(F::ONE);                      // hidx = 1
        v.push(u32_to_f((i + 1) as u32));   // pos: ramps 1,2,3,...
        v.push(F::ZERO);                     // lit
        v.push(F::ONE);                      // is_unit (forced by H6)
        v.push(F::ZERO);                     // s_u
        v.push(F::ZERO);                     // seen
        v.push(F::ZERO);                     // last
        v.push(F::ZERO);                     // mult
        v.push(F::ZERO);                     // is_real
        v.extend_from_slice(&m);
    }

    RowMajorMatrix::new(v, width)
}

/// [`conflict_main_trace`] over renumbered ids, for `PrivConflictAir`. The
/// padding rows `(last real line + 1, 0, pos, 0, 0, 0, 0, 0)` look up the
/// MEM tuple `(line, 0, 0, 0)`, which T_derived's first padding row provides.
pub fn priv_conflict_main_trace(
    trace: &Trace,
    ids: &IdMap,
    min_height: usize,
    mask: Option<Challenge>,
) -> RowMajorMatrix<F> {
    let m = mask_cells(mask);
    let num_rows = trace.conflict_rows.len();
    let height = (line_table_height(num_rows as u64) as usize).max(min_height);
    let width = 8 + m.len();
    let mut v = Vec::with_capacity(height * width);

    for row in &trace.conflict_rows {
        let (line, h) = (ids.apply(row.line), ids.apply(row.h));
        let hi = if row.last { gap_limbs(line, h).1 } else { u64::from(row.hi) };
        v.push(F::from_u64(line));
        v.push(F::from_u64(h));
        v.push(u32_to_f(row.pos));
        v.push(lit_to_f(row.lit));
        v.push(u32_to_f(row.s_u));
        v.push(bool_to_f(row.last));
        v.push(F::from_u64(hi));
        v.push(F::ONE); // is_real
        v.extend_from_slice(&m);
    }

    let last = trace.conflict_rows.last().expect("T_conflict needs a real row");
    let pad_line = F::from_u64(ids.apply(last.line) + 1);
    for i in 0..(height - num_rows) {
        v.push(pad_line);                    // line
        v.push(F::ZERO);                     // h
        v.push(u32_to_f((i + 1) as u32));   // pos: ramps 1,2,3,...
        v.push(F::ZERO);                     // lit
        v.push(F::ZERO);                     // s_u
        v.push(F::ZERO);                     // last
        v.push(F::ZERO);                     // hi
        v.push(F::ZERO);                     // is_real
        v.extend_from_slice(&m);
    }

    RowMajorMatrix::new(v, width)
}

/// The RANGE multiplicities of a shard over renumbered ids, counted as
/// `lrup_trace` counts them: per copy the id gap's low and high limbs, and
/// one unit-order offset per non-unit hint row.
pub fn priv_range_mults(trace: &Trace, ids: &IdMap) -> Vec<u32> {
    let mut mults = vec![0u32; lrup_air::range::RANGE_ROWS];
    let mut gap = |line: u32, h: u32| {
        let (lo, hi) = gap_limbs(ids.apply(line), ids.apply(h));
        mults[lo as usize] += 1;
        mults[hi as usize] += 1;
    };
    for r in trace.conflict_rows.iter().filter(|r| r.last) {
        gap(r.line, r.h);
    }
    for r in trace.hint_rows.iter().filter(|r| r.last) {
        gap(r.line, r.h);
    }
    for r in trace.hint_rows.iter().filter(|r| !r.is_unit) {
        mults[(i64::from(r.hidx) - 1 - r.s_u) as usize] += 1;
    }
    mults
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeField64;
    use p3_matrix::Matrix;

    use super::*;
    use crate::sharded::shard_specs;
    use crate::zk_ids::zk_shard_specs;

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

    /// Renumbered ids put a gap above `2^RANGE_BITS` between a shard and
    /// everything before it as soon as T_input is tall. The builders must
    /// then carry the gap's high limb: in `s_u` on T_hint's unit rows
    /// (`hidx - 1 - hi`, negative here), in `hi` on T_conflict's last rows,
    /// and in the RANGE multiplicities.
    #[test]
    fn renumbered_gaps_use_the_high_limb() {
        use lrup_air::range::{RANGE_BITS, RANGE_ROWS};
        let proof = lrup_core::parse_lrup(TINY);
        let source = lrup_trace::TraceSource::new(&proof);
        let orig = shard_specs(9, &[10, 13]);
        // T_input at 2^21 rows: shard 1 starts at 2^21 + 1024.
        let zk = zk_shard_specs(1 << 21, &[[1024; 3]; 2]).unwrap();
        assert_eq!(zk[1].id_start, (1 << 21) + 1024);
        let ids = IdMap::new(&orig, &zk);
        let t = source.shard(11..=13, false);
        let p = Val::ORDER_U64;
        let u = |x: Val| x.as_canonical_u64();
        let two_b = 1u64 << RANGE_BITS;
        let mut lookups = 0u64;
        let mut high = 0;

        // T_hint: line 0, h 1, hidx 2, is_unit 5, s_u 6, last 8, is_real 10.
        let hint = priv_hint_main_trace(&t, &ids, 1024, None);
        for r in 0..t.hint_rows.len() {
            let row: Vec<Val> = hint.row_slice(r).unwrap().to_vec();
            assert_eq!(u(row[10]), 1);
            // R_ord = hidx - 1 - s_u, a range value on every real row.
            let r_ord = ((u128::from(u(row[2])) + 2 * u128::from(p) - 1 - u128::from(u(row[6])))
                % u128::from(p)) as u64;
            assert!(r_ord < two_b, "row {r}: R_ord {r_ord}");
            lookups += 1;
            if u(row[5]) == 1 {
                // Unit row: R_ord is the high limb, R_gap the low one.
                let gap = u(row[0]) - 1 - u(row[1]);
                assert_eq!(gap >> RANGE_BITS, r_ord, "row {r}: high limb");
                assert!(u(row[0]) >= zk[1].id_start);
                high += usize::from(r_ord > 0);
                lookups += 1;
            }
        }
        // T_conflict: line 0, h 1, last 5, hi 6, is_real 7.
        let conflict = priv_conflict_main_trace(&t, &ids, 1024, None);
        for r in 0..t.conflict_rows.len() {
            let row: Vec<Val> = conflict.row_slice(r).unwrap().to_vec();
            if u(row[5]) == 1 {
                let gap = u(row[0]) - 1 - u(row[1]);
                assert_eq!(gap >> RANGE_BITS, u(row[6]), "row {r}: hi");
                high += usize::from(u(row[6]) > 0);
                lookups += 2;
            }
        }
        // Padding rows: T_conflict's hold the last line plus one.
        let pad: Vec<Val> = conflict.row_slice(conflict.height() - 1).unwrap().to_vec();
        assert_eq!(u(pad[0]), ids.apply(13) + 1);
        assert_eq!(u(pad[7]), 0);

        assert!(high > 0, "no gap reached the high limb: the test is not exercising it");
        let mults = priv_range_mults(&t, &ids);
        assert_eq!(mults.len(), RANGE_ROWS);
        assert_eq!(mults.iter().map(|&m| u64::from(m)).sum::<u64>(), lookups);
        // The honest (unrenumbered) trace has no high limb at all on TINY.
        assert_eq!(t.range_mults.iter().map(|&m| u64::from(m)).sum::<u64>(), lookups);
        assert_ne!(mults, t.range_mults);
    }
}
