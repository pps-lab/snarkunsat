//! Reserved pad row — the regression test for the
//! degree-2 completeness condition.
//!
//! T_derived, T_hint and T_conflict end with the degree-2 `when_last_row:
//! is_real = 0`, so they are only provable if their last row is padding.
//! Without the pad row `lrup_shard::line_table_height` reserves, a table whose
//! real row count is a power of two fills its height exactly and the honest
//! certificate fails to verify (`OodEvaluationMismatch`). Each proof here
//! has such tables and must prove and verify in both modes. In ZK mode the
//! 1024-row floor already leaves padding below 1024 rows, so the ZK runs
//! check the floor-padded layout rather than the pad-row rule itself.

use lrup_backend_p3::{
    Certificate, ZkCertificate, prove_parts, prove_parts_zk, verify_parts, verify_zk,
};
use lrup_core::{Proof, parse_lrup};
use lrup_shard::line_table_height;
use lrup_trace::generate;

/// Spec §5 worked example (1-based ids): T_derived 1 row, T_conflict 4.
const SPEC_EXAMPLE: &str = "\
p cnf 2 4
1 1 2 0
2 1 -2 0
3 -1 2 0
4 -1 -2 0
5 1 0 1 2 0
6 0 5 3 4 0
";

/// Same formula, a redundant refutation: T_hint 8 rows, T_conflict 8.
/// Line 7 re-derives (x1) with the hints swapped (assume ¬x1: C2 gives ¬x2,
/// C1 conflicts); lines 5 and 6 give the units the terminal uses.
const POW2_HINT: &str = "\
p cnf 2 4
1 1 2 0
2 1 -2 0
3 -1 2 0
4 -1 -2 0
5 1 0 1 2 0
6 2 0 1 3 0
7 1 0 2 1 0
8 0 5 6 4 0
";

/// Real rows per table (derived, hint, conflict) of an honest trace.
fn rows(proof: &Proof) -> [usize; 3] {
    let t = generate(proof);
    [t.derived_rows.len(), t.hint_rows.len(), t.conflict_rows.len()]
}

fn parts(proof: &Proof) -> (Vec<Vec<i32>>, usize, u32, u32) {
    let clauses = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    let input_id_start = proof.inputs[0].id as usize;
    let id_start = proof.lrup_lines[0].id;
    let id_end = proof.lrup_lines.last().unwrap().id;
    (clauses, input_id_start, id_start, id_end)
}

/// Non-ZK: proves, verifies, and commits each line table at
/// `(rows + 1).next_power_of_two()`, i.e. with at least one pad row.
fn check_non_zk(proof: &Proof) {
    let (clauses, input_id_start, id_start, id_end) = parts(proof);
    let trace = generate(proof);
    let (cert, _) = prove_parts(clauses.clone(), input_id_start, &trace, id_start, id_end);
    let cert = Certificate::from_bytes(&cert.to_bytes()).expect("round-trip failed");
    for (i, r) in rows(proof).into_iter().enumerate() {
        let height = line_table_height(r as u64) as usize;
        assert!(height > r, "table {i}: no pad row");
        assert_eq!(cert.batch_proof.degree_bits[1 + i], height.trailing_zeros() as usize);
    }
    verify_parts(clauses, input_id_start, &cert).expect("non-ZK certificate must verify");
}

fn check_zk(proof: &Proof) {
    let (clauses, _, _, id_end) = parts(proof);
    let trace = generate(proof);
    let (cert, _, _) = prove_parts_zk(clauses, &trace, id_end);
    let cert = ZkCertificate::from_bytes(&cert.to_bytes()).expect("round-trip failed");
    verify_zk(&cert.formula, &cert).expect("ZK certificate must verify");
}

#[test]
fn spec_example_has_full_tables() {
    let [derived, _, conflict] = rows(&parse_lrup(SPEC_EXAMPLE));
    assert_eq!((derived, conflict), (1, 4), "update the test: no power-of-two table left");
}

#[test]
fn pow2_hint_has_full_tables() {
    let [_, hint, conflict] = rows(&parse_lrup(POW2_HINT));
    assert_eq!((hint, conflict), (8, 8), "update the test: no power-of-two table left");
}

#[test]
fn spec_example_verifies_non_zk() {
    check_non_zk(&parse_lrup(SPEC_EXAMPLE));
}

#[test]
fn spec_example_verifies_zk() {
    check_zk(&parse_lrup(SPEC_EXAMPLE));
}

#[test]
fn pow2_hint_verifies_non_zk() {
    check_non_zk(&parse_lrup(POW2_HINT));
}

#[test]
fn pow2_hint_verifies_zk() {
    check_zk(&parse_lrup(POW2_HINT));
}
