//! Negative (soundness) tests — spec §8.
//!
//! Each test applies one targeted mutation to an otherwise-honest trace and
//! asserts the system rejects it. Rejection shows up either as a panic from
//! the debug-build in-prover constraint/lookup checkers (which check exactly
//! what the verifier enforces cryptographically) or as a verification error;
//! both count. A mutation that verifies end-to-end is an under-constrained
//! AIR — a soundness hole.

use std::panic::{AssertUnwindSafe, catch_unwind};

mod common;

use common::{prove_and_verify, prove_and_verify_mutated, prove_and_verify_parts};
use lrup_air::range::RANGE_ROWS;
use lrup_core::{Proof, parse_lrup};
use lrup_backend_p3::{ZkCertificate, prove_parts_zk, verify_zk};
use lrup_trace::{ConflictRow, DerivedRow, HintRow, InputRow, Trace, generate};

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

fn tiny() -> Proof {
    parse_lrup(TINY)
}

/// Assert that the mutated trace is rejected (verifier error, or panic from
/// the debug constraint/lookup checkers inside the prover).
fn expect_reject(name: &str, proof: &Proof, mutate: impl FnOnce(&mut Trace)) {
    let outcome = catch_unwind(AssertUnwindSafe(|| prove_and_verify_mutated(proof, mutate)));
    assert!(
        !matches!(outcome, Ok(Ok(_))),
        "{name}: forged trace was ACCEPTED — soundness hole"
    );
}

/// [`expect_reject`] through the ZK prover and verifier (`prove_parts_zk`,
/// `verify_zk`): the forgery must stay rejected with the LogUp
/// terminals masked. In a release build the prover's
/// debug checkers are off, so the rejection is the verifier's.
fn expect_reject_zk(name: &str, proof: &Proof, mutate: impl FnOnce(&mut Trace)) {
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        let mut trace = generate(proof);
        mutate(&mut trace);
        let clauses: Vec<Vec<i32>> = proof.inputs.iter().map(|c| c.lits.clone()).collect();
        let id_end = proof.lrup_lines.last().unwrap().id;
        let (cert, _, _) = prove_parts_zk(clauses, &trace, id_end);
        let cert = ZkCertificate::from_bytes(&cert.to_bytes()).expect("round-trip failed");
        verify_zk(&cert.formula, &cert).map(|_| ())
    }));
    assert!(
        !matches!(outcome, Ok(Ok(_))),
        "{name} (zk): forged trace was ACCEPTED — soundness hole"
    );
    if let Ok(Err(e)) = &outcome {
        println!("{name} (zk): rejected by the verifier: {e:?}");
    }
}

/// Decrement the MEM provide multiplicity for key (id, u, lit).
/// For u=0 the provide lives on T_derived; for u>0 on the T_hint unit row
/// whose MEM provide tuple is (line, hidx, -unit_lit) = (id, u, lit).
fn dec_mult(t: &mut Trace, id: u32, u: u32, lit: i32) {
    if u == 0 {
        let row = t
            .derived_rows
            .iter_mut()
            .find(|r| r.id == id && r.lit == lit)
            .expect("derived base row not found");
        assert!(row.mult > 0);
        row.mult -= 1;
    } else {
        let row = t
            .hint_rows
            .iter_mut()
            .find(|r| r.line == id && r.hidx == u && r.is_unit && r.lit == -lit)
            .expect("hint unit row not found");
        assert!(row.mult > 0);
        row.mult -= 1;
    }
}

/// Increment the MEM provide multiplicity for key (id, u, lit); see `dec_mult`.
fn inc_mult(t: &mut Trace, id: u32, u: u32, lit: i32) {
    if u == 0 {
        let row = t
            .derived_rows
            .iter_mut()
            .find(|r| r.id == id && r.lit == lit)
            .expect("derived base row not found");
        row.mult += 1;
    } else {
        let row = t
            .hint_rows
            .iter_mut()
            .find(|r| r.line == id && r.hidx == u && r.is_unit && r.lit == -lit)
            .expect("hint unit row not found");
        row.mult += 1;
    }
}

/// Indices of the hint copy citing clause `h` for derived line `line`.
fn hint_copy(t: &Trace, line: u32, h: u32) -> Vec<usize> {
    (0..t.hint_rows.len())
        .filter(|&i| t.hint_rows[i].line == line && t.hint_rows[i].h == h)
        .collect()
}

// ---------------------------------------------------------------------------
// Positive controls
// ---------------------------------------------------------------------------

/// Spec §5 worked example (rebased to 1-based LRAT ids).
#[test]
fn spec_worked_example_verifies() {
    let proof = parse_lrup(
        "\
p cnf 2 4
1 1 2 0
2 1 -2 0
3 -1 2 0
4 -1 -2 0
5 1 0 1 2 0
6 0 5 3 4 0
",
    );
    prove_and_verify(&proof).expect("spec §5 example must verify");
}

// ---------------------------------------------------------------------------
// Spec §8 mutations
// ---------------------------------------------------------------------------

/// §8.1 Prefix copy: drop a hint copy's last literal and close the copy one
/// row early. With MEM and RANGE bookkeeping patched, only COPY can object:
/// the new final row consumes `last` = 1 at a position where the provider has
/// `is_last` = 0.
#[test]
fn prefix_copy_rejected() {
    expect_reject("prefix_copy", &tiny(), prefix_copy);
}

/// [`prefix_copy_rejected`] under `--zk` (masked LogUp terminals).
#[test]
fn prefix_copy_rejected_zk() {
    expect_reject_zk("prefix_copy", &tiny(), prefix_copy);
}

fn prefix_copy(t: &mut Trace) {
    // Copy (line 12, h=5, hidx=3) of C5 = (-1, -3, -4): unit at pos 2
    // (-3), pos 3 (-4) certified against s_u = 2. Drop pos 3.
    let idx = hint_copy(t, 12, 5);
    assert_eq!(idx.len(), 3);
    let dropped = t.hint_rows.remove(idx[2]);
    assert!(!dropped.is_unit && dropped.s_u == 2);
    dec_mult(t, 12, 2, -4); // its MEM demand (12, 2, -4) is gone
    t.range_mults[(3 - 1 - 2) as usize] -= 1; // its R_ord value is gone
    t.hint_rows[idx[1]].last = true;
}

/// §8.2 Overlong copy: append a row past the clause's end and move `last` to
/// it. MEM and RANGE are patched for the extra row, so only COPY can object:
/// the old final row now consumes `last` = 0 against `is_last` = 1, and the
/// new row's position does not exist.
#[test]
fn overlong_copy_rejected() {
    expect_reject("overlong_copy", &tiny(), |t| {
        // Copy (line 12, h=5, hidx=3) of C5 = (-1, -3, -4): append a pos-4
        // duplicate of the non-unit -4 row.
        let idx = hint_copy(t, 12, 5);
        assert_eq!(idx.len(), 3);
        let mut extra = t.hint_rows[idx[2]].clone();
        assert!(!extra.is_unit && extra.last);
        t.hint_rows[idx[2]].last = false;
        extra.pos = 4;
        t.hint_rows.insert(idx[2] + 1, extra);
        inc_mult(t, 12, 2, -4);
        t.range_mults[(3 - 1 - 2) as usize] += 1;
    });
}

/// §8.3 Forward unit reference: a hint's non-unit literal certifies against a
/// base row at or after its own unit index (RANGE order check; MEM tuple).
#[test]
fn forward_unit_reference_rejected() {
    expect_reject("forward_unit_reference", &tiny(), |t| {
        // Copy (line 13, h=4, hidx=4) of C4 = (-2, -3, 4): row (-2) honestly
        // certifies s_u = 2. Point it forward at s_u = 4, patching the honest
        // bookkeeping so only the forward reference itself can be flagged.
        let idx = hint_copy(t, 13, 4);
        let i = idx
            .iter()
            .copied()
            .find(|&i| t.hint_rows[i].lit == -2)
            .unwrap();
        dec_mult(t, 13, 2, -2); // old MEM demand (13, 2, -2) is gone
        t.range_mults[(4 - 1 - 2) as usize] -= 1; // old order value 1 is gone
        t.hint_rows[i].s_u = 4;
    });
}

/// §8.4 Duplicate unit index: two copies of one line carrying the same `hidx`
/// (unrepresentable under H8; mutate `hidx` to confirm the ramp arithmetic
/// over Δ rejects).
#[test]
fn duplicate_unit_index_rejected() {
    expect_reject("duplicate_unit_index", &tiny(), |t| {
        // Line 9 has two hint copies: hidx=1 (h=1) and hidx=2 (h=6).
        // Set the second copy's hidx to 1. H8's ramp arithmetic rejects:
        // at the copy boundary, hidx_next - hidx - 1 = 1 - 1 - 1 = -1 ≠ 0.
        let idx = hint_copy(t, 9, 6);
        for &i in &idx {
            t.hint_rows[i].hidx = 1;
        }
    });
}

/// §8.5 Missing conflict copy: delete a line's conflict rows. With all MEM and
/// RANGE bookkeeping patched, the C1/C8 ramp imbalance is the remaining
/// violation — proving the conflict ramp is load-bearing.
#[test]
fn missing_conflict_rejected() {
    expect_reject("missing_conflict", &tiny(), |t| {
        // Line 9's conflict is C3 = (2, 3, -4), certifying (9,0,2), (9,1,3),
        // (9,2,-4); its id-gap limbs are lo = 9-1-3 = 5, hi = 0.
        t.conflict_rows.retain(|r| r.line != 9);
        dec_mult(t, 9, 0, 2);
        dec_mult(t, 9, 1, 3);
        dec_mult(t, 9, 2, -4);
        t.range_mults[5] -= 1; // lo
        t.range_mults[0] -= 1; // hi
        for r in t.input_rows.iter_mut().filter(|r| r.id == 3) {
            r.use_count -= 1; // the deleted copy no longer cites C3
        }
    });
}

/// §8.6 Truncated final line: cut T_hint before the final chain's last row
/// (H9: Δ = 1 and `line` = `id_end` at the real→pad boundary).
#[test]
fn truncated_final_line_rejected() {
    expect_reject("truncated_final_line", &tiny(), |t| {
        let last = t.hint_rows.pop().unwrap();
        assert!(last.last && last.line == 13);
    });
}

/// §8.7 Unit certified on wrong bus: recast a unit-clause copy's unit literal
/// as a MEM lookup (is_unit=0). The copy then has no unit row and fails H4's
/// last·(seen−1) locally.
#[test]
fn unit_certified_on_wrong_bus_rejected() {
    expect_reject("unit_certified_on_wrong_bus", &tiny(), |t| {
        // Copy (line 13, h=11) of the unit clause C11 = (1): a single row
        // whose literal is the unit. Recast it as a non-unit MEM lookup.
        let idx = hint_copy(t, 13, 11);
        assert_eq!(idx.len(), 1);
        let row = &mut t.hint_rows[idx[0]];
        row.is_unit = false;
        row.s_u = 1;
        row.seen = 0;
    });
}

/// §8.8 Duplicate line id: two hint blocks claiming one id (unrepresentable
/// under H8; mutate to confirm).
#[test]
fn duplicate_line_id_rejected() {
    expect_reject("duplicate_line_id", &tiny(), |t| {
        for r in t.hint_rows.iter_mut().filter(|r| r.line == 10) {
            r.line = 9;
        }
    });
}

/// §8.9 Self-citation (h >= line): the unit row's R_ord/R_gap limb lookups
/// have no in-range witness for a non-positive gap (P1).
#[test]
fn self_citation_rejected() {
    expect_reject("self_citation", &tiny(), |t| {
        for &i in &hint_copy(t, 13, 11) {
            t.hint_rows[i].h = 13;
        }
    });
}

/// §8.9 Self-citation, fully patched: line 12's conflict copy re-cites its own
/// clause C12 = (2) — trivially "falsified" under the line's own assumption.
/// COPY, MEM, `use` and the in-range RANGE values are all patched, so the only
/// remaining violation is the `lo` limb of the gap 12 - 1 - 12 = -1, which no
/// `hi` can bring into range (P1). Pins the gap check as load-bearing.
#[test]
fn self_citation_conflict_rejected() {
    expect_reject("self_citation_conflict", &tiny(), |t| {
        // Honest line-12 conflict: copy of C3 = (2, 3, -4), certifying
        // (12,0,2), (12,3,3), (12,2,-4); gap 12-1-3 = 8 -> lo 8, hi 0.
        let first = t.conflict_rows.iter().position(|r| r.line == 12).unwrap();
        let old: Vec<ConflictRow> = t.conflict_rows.drain(first..first + 3).collect();
        assert!(old.iter().all(|r| r.line == 12 && r.h == 3));
        t.conflict_rows.insert(
            first,
            ConflictRow { line: 12, h: 12, pos: 1, lit: 2, s_u: 0, last: true, hi: 0 },
        );
        // MEM: (12,0,2) is still demanded once; the other two are gone.
        dec_mult(t, 12, 3, 3);
        dec_mult(t, 12, 2, -4);
        // RANGE: old lo 8 is gone; hi 0 is re-demanded; new lo (-1) is unpaid.
        t.range_mults[8] -= 1;
        // COPY: C3 loses a citation, C12 gains one.
        for r in t.input_rows.iter_mut().filter(|r| r.id == 3) {
            r.use_count -= 1;
        }
        for r in t.derived_rows.iter_mut().filter(|r| r.id == 12) {
            r.use_count += 1;
        }
    });
}

/// §8.10 Non-empty terminal: forge T_derived rows for id `id_end` in the
/// final shard (D7).
#[test]
fn nonempty_terminal_rejected() {
    expect_reject("nonempty_terminal", &tiny(), nonempty_terminal);
}

/// [`nonempty_terminal_rejected`] under `--zk` (masked LogUp terminals).
#[test]
fn nonempty_terminal_rejected_zk() {
    expect_reject_zk("nonempty_terminal", &tiny(), nonempty_terminal);
}

fn nonempty_terminal(t: &mut Trace) {
    // The terminal line (id=13) has no derived rows. Forge one: D7 binds
    // the last real id to id_end - is_final = 12, so an id-13 row violates
    // the boundary constraint.
    t.derived_rows.push(DerivedRow {
        id: 13,
        pos: 1,
        lit: 1,
        is_last: true,
        use_count: 0,
        mult: 0,
    });
}

/// §8.11 Two units in one copy: `seen` booleanity (H4).
#[test]
fn two_units_in_copy_rejected() {
    expect_reject("two_units_in_copy", &tiny(), |t| {
        // Copy (line 13, h=2) of C2 = (-1, -2, 3): flag -2 as a second unit.
        let idx = hint_copy(t, 13, 2);
        let i = idx
            .iter()
            .copied()
            .find(|&i| t.hint_rows[i].lit == -2)
            .unwrap();
        t.hint_rows[i].is_unit = true;
    });
}

/// §8.12 Chain for an input id: a hint block claiming `line < id_start`
/// is unrepresentable under H8 (the ramp cannot reach below `id_start`).
#[test]
fn chain_for_input_id_rejected() {
    expect_reject("chain_for_input_id", &tiny(), |t| {
        for &i in &hint_copy(t, 9, 1) {
            t.hint_rows[i].line = 1;
        }
    });
}

/// §8.13 Range-table forgery: perturb one `mult` bucket (terminal sum).
#[test]
fn range_table_forgery_rejected() {
    expect_reject("range_table_forgery", &tiny(), |t| {
        t.range_mults[0] += 1;
    });
}

/// §8.15 Index-0 masquerade: a unit row's provide re-aimed at
/// (line, 0, -lit) needs hidx = 0. The unit row's `s_u` is shifted too, so its
/// `hi` limb stays 0 and only the H8 ramp can object.
#[test]
fn index0_masquerade_rejected() {
    expect_reject("index0_masquerade", &tiny(), |t| {
        // Copy (line 13, h=11, hidx=1): a single unit row.
        let idx = hint_copy(t, 13, 11);
        assert_eq!(idx.len(), 1);
        let row = &mut t.hint_rows[idx[0]];
        row.hidx = 0;
        row.s_u = -1;
    });
}

/// §8.16 Non-uniform `use`: confirms that no `use`-constancy constraint is
/// needed — COPY balance alone rejects a per-row lie.
#[test]
fn nonuniform_use_rejected() {
    expect_reject("nonuniform_use", &tiny(), |t| {
        // Derived clause 9 = (1, 2) is cited twice: use (2, 2) -> (3, 1).
        let rows: Vec<&mut DerivedRow> = t.derived_rows.iter_mut().filter(|r| r.id == 9).collect();
        assert_eq!(rows.len(), 2);
        let [a, b] = <[&mut DerivedRow; 2]>::try_from(rows).ok().unwrap();
        assert_eq!((a.use_count, b.use_count), (2, 2));
        a.use_count = 3;
        b.use_count = 1;
    });
}

/// §8.17 Pad-row provide: a T_input pad row (0, 0, 0, 0) claims `use` = 1.
/// No consumer can reach position 0 (consumer `pos` ramps from 1), so the
/// provide can never be balanced — which is why T_input needs no `is_real`.
#[test]
fn input_pad_row_use_rejected() {
    expect_reject("input_pad_row_use", &tiny(), |t| {
        // TINY has 24 input rows in a height-32 table; row 24 is padding.
        assert!(t.input_rows.len() < t.input_rows.len().next_power_of_two());
        t.input_rows.push(InputRow {
            id: 0,
            pos: 0,
            lit: 0,
            is_last: false,
            use_count: 1,
        });
    });
}

/// §8.18 Out-of-range `hi` on a unit row: `s_u = hidx` makes hi = -1 and the
/// R_gap value gap + 2^RANGE_BITS. By P1 no unit-row `s_u` can hide the excess.
#[test]
fn out_of_range_hi_rejected() {
    expect_reject("out_of_range_hi", &tiny(), |t| {
        // Copy (line 12, h=5, hidx=3): unit row at pos 2, mid-copy.
        let idx = hint_copy(t, 12, 5);
        let row = &mut t.hint_rows[idx[1]];
        assert!(row.is_unit && !row.last);
        row.s_u = row.hidx as i64;
    });
}

// ---------------------------------------------------------------------------
// Hand-forged end-to-end attack
// ---------------------------------------------------------------------------

/// §8.14 The canonical attack the RANGE acyclicity check exists to stop: an
/// "UNSAT certificate" for a SATISFIABLE formula in which two units support
/// each other circularly.
///
/// Formula (satisfied by x1 = x2 = true):
///   C1 = (−1, 2),  C2 = (−2, 1),  C3 = (1, 2)
///
/// Line 4 derives (2): hint C1 gives unit ¬x1; conflict C3 verifies.
/// Line 5 derives ⊥ with the circular chain:
///   - hint C1 (hidx=1): "unit" at −1, certifying literal 2 against the
///     unit of hidx=2 (s_u = 2 — a FORWARD reference),
///   - hint C2 (hidx=2): "unit" at −2, certifying literal 1 against hidx=1,
///   - conflict C3: certifies both literals.
///
/// Every local constraint and every bus balances (COPY, MEM) EXCEPT the RANGE
/// order lookup on hint 1's forward reference, whose value hidx−1−s_u = −2
/// wraps outside the range table. This test pins acyclicity as load-bearing.
#[test]
fn circular_unit_support_rejected() {
    let clauses: Vec<Vec<i32>> = vec![vec![-1, 2], vec![-2, 1], vec![1, 2]];

    let mut input_rows = Vec::new();
    // C1 cited by line 4 hint + line 5 hint = 2
    // C2 cited by line 5 hint = 1
    // C3 cited by line 4 conflict + line 5 conflict = 2
    let use_counts = [2u32, 1, 2];
    for (i, c) in clauses.iter().enumerate() {
        for (j, &lit) in c.iter().enumerate() {
            input_rows.push(InputRow {
                id: (i + 1) as u32,
                pos: (j + 1) as u32,
                lit,
                is_last: j == 1,
                use_count: use_counts[i],
            });
        }
    }

    // T_derived: line 4 clause_lits=(2). Terminal line 5 (⊥) has no rows.
    // MEM provide (4, 0, 2): demanded by hint C1 (lit=2, s_u=0) and
    // conflict C3 (lit=2, s_u=0), total 2.
    let derived_rows = vec![DerivedRow {
        id: 4,
        pos: 1,
        lit: 2,
        is_last: true,
        use_count: 0,
        mult: 2,
    }];

    // T_hint:
    //
    // Line 4: hint C1=(−1, 2), hidx=1.
    //   Negate clause (2): var 2 → FALSE.
    //   lit −1: var 1 unassigned → UNIT (unit_lit=−1).
    //   lit  2: var 2 assigned at s_u=0 → falsified.
    //   MEM provide (4, 1, −(−1)) = (4, 1, 1) × 1 (demanded by conflict C3).
    //
    // Line 5: circular chain (no clause lits → no initial assignment).
    //   hint C1, hidx=1: "unit" −1; lit 2 at s_u=2 (FORWARD).
    //   hint C2, hidx=2: "unit" −2; lit 1 at s_u=1.
    // Unit rows carry hi = 0 in s_u as hidx - 1 - hi = hidx - 1.
    let hint_rows = vec![
        // Line 4, C1, hidx=1
        HintRow { line: 4, h: 1, hidx: 1, pos: 1, lit: -1, is_unit: true,  s_u: 0, seen: 1, last: false, mult: 1 },
        HintRow { line: 4, h: 1, hidx: 1, pos: 2, lit:  2, is_unit: false, s_u: 0, seen: 1, last: true,  mult: 0 },
        // Line 5, C1, hidx=1
        HintRow { line: 5, h: 1, hidx: 1, pos: 1, lit: -1, is_unit: true,  s_u: 0, seen: 1, last: false, mult: 2 },
        HintRow { line: 5, h: 1, hidx: 1, pos: 2, lit:  2, is_unit: false, s_u: 2, seen: 1, last: true,  mult: 0 },
        // Line 5, C2, hidx=2
        HintRow { line: 5, h: 2, hidx: 2, pos: 1, lit: -2, is_unit: true,  s_u: 1, seen: 1, last: false, mult: 2 },
        HintRow { line: 5, h: 2, hidx: 2, pos: 2, lit:  1, is_unit: false, s_u: 1, seen: 1, last: true,  mult: 0 },
    ];

    // T_conflict:
    //
    // Line 4, C3=(1, 2):
    //   lit 1: s_u=1 (unit from hidx=1). lit 2: s_u=0 (clause lit).
    //   lo = 4−1−3 = 0, hi = 0.
    //
    // Line 5, C3=(1, 2):
    //   lit 1: s_u=1. lit 2: s_u=2.
    //   lo = 5−1−3 = 1, hi = 0.
    let conflict_rows = vec![
        ConflictRow { line: 4, h: 3, pos: 1, lit: 1, s_u: 1, last: false, hi: 0 },
        ConflictRow { line: 4, h: 3, pos: 2, lit: 2, s_u: 0, last: true,  hi: 0 },
        ConflictRow { line: 5, h: 3, pos: 1, lit: 1, s_u: 1, last: false, hi: 0 },
        ConflictRow { line: 5, h: 3, pos: 2, lit: 2, s_u: 2, last: true,  hi: 0 },
    ];

    // RANGE multiplicities (not counting the forward reference's order value
    // hidx−1−s_u = 1−1−2 = −2, which wraps outside the table).
    let mut range_mults = vec![0u32; RANGE_ROWS];
    // Hint lo is R_gap on the unit row; hint hi is the unit row's R_ord.
    // Line 4: hint order 1−1−0 = 0; hint lo=2, hi=0; conflict lo=0, hi=0
    range_mults[0] += 1; // hint order
    range_mults[2] += 1; // hint lo
    range_mults[0] += 1; // hint hi
    range_mults[0] += 1; // conflict lo
    range_mults[0] += 1; // conflict hi
    // Line 5: hint 2 order 2−1−1 = 0; hint 1 lo=3, hi=0; hint 2 lo=2, hi=0;
    // conflict lo=1, hi=0
    range_mults[0] += 1; // hint 2 order
    range_mults[3] += 1; // hint 1 lo
    range_mults[0] += 1; // hint 1 hi
    range_mults[2] += 1; // hint 2 lo
    range_mults[0] += 1; // hint 2 hi
    range_mults[1] += 1; // conflict lo
    range_mults[0] += 1; // conflict hi

    let trace = Trace {
        input_rows,
        derived_rows,
        hint_rows,
        conflict_rows,
        range_mults,
    };

    let outcome = catch_unwind(AssertUnwindSafe(|| {
        prove_and_verify_parts(clauses, 1, &trace, 4, 5)
    }));
    assert!(
        !matches!(outcome, Ok(Ok(_))),
        "circular_unit_support: forged UNSAT proof of a SAT formula was ACCEPTED"
    );
}
