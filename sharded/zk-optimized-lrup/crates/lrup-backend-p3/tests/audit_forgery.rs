//! The `id_start` shadowing forgery. Spec §1 says "`id_start` = n anchors the
//! derived-id ramps — without it the prover chooses where derived ids begin
//! and can shadow input clause ids", and no AIR constraint enforces
//! `id_start == input_id_start + |clauses|` (`validate_proof_shape` runs on the
//! *prover* path only). The verifier therefore derives `id_start` from the
//! public clause list itself and never takes it from the prover.
//!
//! With `id_start` shadowing the last input clause id, T_input and T_derived
//! both provide COPY tuples under id 3. A hint copy consumes one tuple per
//! position, so it can take position 1 from the input clause and position 2
//! from the derived clause — a "clause" that exists nowhere. Two such copies
//! keep the per-position provider counts balanced.
//!
//! Accepted, this would be a verifying STARK proof of UNSAT for a
//! SATISFIABLE formula; the test requires rejection.

mod common;

use common::prove_and_verify_parts;
use lrup_air::range::RANGE_ROWS;
use lrup_trace::{ConflictRow, DerivedRow, HintRow, InputRow, Trace};

/// F = { (1), (-1 4), (-1 -9) } is satisfied by x1=T, x4=T, x9=F.
const C1: [i32; 1] = [1];
const C2: [i32; 2] = [-1, 4];
const C3: [i32; 2] = [-1, -9];

fn formula() -> Vec<Vec<i32>> {
    vec![C1.to_vec(), C2.to_vec(), C3.to_vec()]
}

/// Sanity: the formula really is satisfiable, so any accepted UNSAT proof of it
/// is a genuine soundness break rather than a mis-specified test.
#[test]
fn formula_is_satisfiable() {
    // x1 = true, x4 = true, x9 = false
    let sat = |lit: i32| match lit {
        1 | 4 => true,
        -1 | -4 => false,
        9 => false,
        -9 => true,
        _ => panic!("unexpected literal {lit}"),
    };
    for clause in formula() {
        assert!(
            clause.iter().copied().any(sat),
            "clause {clause:?} is not satisfied — test setup is wrong"
        );
    }
}

#[test]
fn id_shadowing_forges_unsat_for_sat_formula() {
    // Publics: derived ids start at 3, which is ALSO input clause 3's id.
    // The honest value would be 4.
    let id_start = 3;
    let id_end = 4;

    // T_input `use` counts, in preprocessed row order.
    //   C1 cited by line-3 hint and line-4 hint      -> 2
    //   C2 cited by line-3 conflict                  -> 1
    //   C3 cited by two hint copies and one conflict -> 2 per position
    let input_rows = vec![
        InputRow { id: 1, pos: 1, lit: 1,  is_last: true,  use_count: 2 },
        InputRow { id: 2, pos: 1, lit: -1, is_last: false, use_count: 1 },
        InputRow { id: 2, pos: 2, lit: 4,  is_last: true,  use_count: 1 },
        InputRow { id: 3, pos: 1, lit: -1, is_last: false, use_count: 2 },
        InputRow { id: 3, pos: 2, lit: -9, is_last: true,  use_count: 2 },
    ];

    // T_derived: line 3 derives (4 9). This is a genuine RUP derivation from
    // C1 and C2 — the forgery is not here.
    let derived_rows = vec![
        DerivedRow { id: 3, pos: 1, lit: 4, is_last: false, use_count: 1, mult: 1 },
        DerivedRow { id: 3, pos: 2, lit: 9, is_last: true,  use_count: 1, mult: 0 },
    ];

    // T_hint. Line 3 is honest. Line 4's copies at hidx 2 and 3 cite "clause 3"
    // but splice the input clause and the derived clause position-wise:
    //   hidx 2 = (input[1], derived[2]) = (-1,  9)
    //   hidx 3 = (derived[1], input[2]) = ( 4, -9)
    // Unit rows carry hi = 0 in s_u as hidx - 1.
    let hint_rows = vec![
        // line 3, copy of C1 -> unit 1, provides MEM (3,1,-1)
        HintRow { line: 3, h: 1, hidx: 1, pos: 1, lit: 1,  is_unit: true,  s_u: 0, seen: 1, last: true,  mult: 1 },
        // line 4, copy of C1 -> unit 1, provides MEM (4,1,-1) x2
        HintRow { line: 4, h: 1, hidx: 1, pos: 1, lit: 1,  is_unit: true,  s_u: 0, seen: 1, last: true,  mult: 2 },
        // line 4, spliced copy A: -1 certified against unit 1, 9 flagged unit
        HintRow { line: 4, h: 3, hidx: 2, pos: 1, lit: -1, is_unit: false, s_u: 1, seen: 0, last: false, mult: 0 },
        HintRow { line: 4, h: 3, hidx: 2, pos: 2, lit: 9,  is_unit: true,  s_u: 1, seen: 1, last: true,  mult: 2 },
        // line 4, spliced copy B: 4 flagged unit, -9 certified against unit 2
        HintRow { line: 4, h: 3, hidx: 3, pos: 1, lit: 4,  is_unit: true,  s_u: 2, seen: 1, last: false, mult: 0 },
        HintRow { line: 4, h: 3, hidx: 3, pos: 2, lit: -9, is_unit: false, s_u: 2, seen: 1, last: true,  mult: 0 },
    ];

    // T_conflict: line 3 conflicts on C2 (honest). Line 4 conflicts on the real
    // input clause C3 = (-1 -9), both literals covered by the spliced units.
    let conflict_rows = vec![
        ConflictRow { line: 3, h: 2, pos: 1, lit: -1, s_u: 1, last: false, hi: 0 },
        ConflictRow { line: 3, h: 2, pos: 2, lit: 4,  s_u: 0, last: true,  hi: 0 },
        ConflictRow { line: 4, h: 3, pos: 1, lit: -1, s_u: 1, last: false, hi: 0 },
        ConflictRow { line: 4, h: 3, pos: 2, lit: -9, s_u: 2, last: true,  hi: 0 },
    ];

    // RANGE multiplicities: 2 order lookups (both 0), 4 hint lo/hi pairs,
    // 2 conflict lo/hi pairs.
    let mut range_mults = vec![0u32; RANGE_ROWS];
    range_mults[0] = 12;
    range_mults[1] = 1;
    range_mults[2] = 1;

    let trace = Trace {
        input_rows,
        derived_rows,
        hint_rows,
        conflict_rows,
        range_mults,
    };

    let result = prove_and_verify_parts(formula(), 1, &trace, id_start, id_end);
    match result {
        Ok(()) => panic!("SOUNDNESS HOLE: forged UNSAT proof of a SATISFIABLE formula VERIFIED"),
        Err(e) => println!("rejected as expected: {e:?}"),
    }
}
