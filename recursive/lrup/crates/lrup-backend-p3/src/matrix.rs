use p3_field::PrimeCharacteristicRing;
use p3_matrix::dense::RowMajorMatrix;

use lrup_core::Lit;
use lrup_trace::Trace;

use crate::config::Val;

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

/// Check a requested padded height: a power of two holding every real row
/// (and at least one row). Heights above the next power of two are padding
/// beyond the minimum, which every table's pad fill admits (spec §3: the
/// fill is defined row by row, for any number of pad rows).
fn check_height(table: &str, rows: usize, height: usize) {
    assert!(
        height.is_power_of_two() && height >= rows.max(1),
        "{table}: padded height {height} must be a power of two >= its {rows} real rows"
    );
}

fn i64_to_f(v: i64) -> F {
    if v >= 0 {
        F::from_u64(v as u64)
    } else {
        -F::from_u64(v.unsigned_abs())
    }
}

/// Build the InputAir main trace (width=1: just the `use` column), padded to
/// `height` (its AIR's preprocessed height).
/// Preprocessed trace is built by InputAir itself.
pub fn input_main_trace(trace: &Trace, height: usize) -> RowMajorMatrix<F> {
    let num_rows = trace.input_rows.len();
    check_height("T_input", num_rows, height);
    let mut v = Vec::with_capacity(height);
    for row in &trace.input_rows {
        v.push(u32_to_f(row.use_count));
    }
    v.resize(height, F::ZERO);
    RowMajorMatrix::new(v, 1)
}

/// Build the DerivedAir main trace (width=7), padded to `height`.
/// Columns: id, pos, lit, is_last, use, mult, is_real.
pub fn derived_main_trace(
    trace: &Trace,
    id_end: u32,
    is_final: bool,
    height: usize,
) -> RowMajorMatrix<F> {
    let num_rows = trace.derived_rows.len();
    check_height("T_derived", num_rows, height);
    let width = 7;
    let mut v = Vec::with_capacity(height * width);

    for row in &trace.derived_rows {
        v.push(u32_to_f(row.id));
        v.push(u32_to_f(row.pos));
        v.push(lit_to_f(row.lit));
        v.push(bool_to_f(row.is_last));
        v.push(u32_to_f(row.use_count));
        v.push(u32_to_f(row.mult));
        v.push(F::ONE); // is_real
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
    }

    RowMajorMatrix::new(v, width)
}

/// Build the HintAir main trace (width=11), padded to `height`.
/// Columns: line, h, hidx, pos, lit, is_unit, s_u, seen, last, mult, is_real.
pub fn hint_main_trace(trace: &Trace, id_end: u32, height: usize) -> RowMajorMatrix<F> {
    let num_rows = trace.hint_rows.len();
    check_height("T_hint", num_rows, height);
    let width = 11;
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
    }

    RowMajorMatrix::new(v, width)
}

/// Build the ConflictAir main trace (width=8), padded to `height`.
/// Columns: line, h, pos, lit, s_u, last, hi, is_real.
pub fn conflict_main_trace(trace: &Trace, id_end: u32, height: usize) -> RowMajorMatrix<F> {
    let num_rows = trace.conflict_rows.len();
    check_height("T_conflict", num_rows, height);
    let width = 8;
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
    }

    RowMajorMatrix::new(v, width)
}

/// Build the RangeAir main trace (width=1: multiplicity column).
/// Height is always 2^RANGE_BITS.
pub fn range_main_trace(trace: &Trace) -> RowMajorMatrix<F> {
    let v: Vec<F> = trace.range_mults.iter().map(|&m| u32_to_f(m)).collect();
    assert_eq!(v.len(), lrup_air::range::RANGE_ROWS);
    RowMajorMatrix::new(v, 1)
}
