//! The private formula of ZK mode: forgeries on the
//! committed T_input skeleton, the statement binding, and `com_F`'s
//! freshness.
//!
//! The forgeries are built through the parts API: an honest batch of
//! TINY9 (TINY plus an uncited unit clause 9 = `(5)`, so that clause can be
//! changed without touching any COPY consumer), then T_input replaced by the
//! same constraints over a forged skeleton (`test_hooks::forge_input_skeleton`)
//! — a malicious prover commits whatever matrix it likes as `com_F`. Each
//! forgery violates only the mechanism under test; it is proved (release
//! build: the prover's debug checkers are off) and must be rejected by the
//! verifier with the expected error: `OodEvaluationMismatch` on T_input
//! (index 0) for a local constraint, `TerminalSumNonZero` for a bus
//! (ANCHOR). In a debug build the prover's constraint/lookup checkers panic
//! first, which also counts as a rejection.
//!
//! Literals are checked nonzero by the local I8'
//! `lit · inv = is_real` (no RANGE lookup, no bound on the variable index):
//! a formula over variables above 2^20 proves and verifies.
//!
//! Every ZK prove is ~5 GB: run with `--test-threads=1`.

use std::panic::{AssertUnwindSafe, catch_unwind};

use lrup_backend_p3::test_hooks::{forge_input_skeleton, prove_zk_batch, zk_batch};
use lrup_backend_p3::{
    Challenge, ZkCertificate, ZkProveVerifyError, check_formula, prove_parts_zk, verify_zk,
};
use lrup_core::parse_lrup;
use lrup_trace::generate;
use p3_batch_stark::{BatchVerificationError, VerificationError};
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64};
use p3_lookup::LookupError;
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::InvalidProofShapeError;

type Val = p3_goldilocks::Goldilocks;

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

/// TINY with an uncited unit clause 9 = (5); the derived ids shift by one.
const TINY9: &str = "\
p cnf 5 9
1 1 2 -3 0
2 -1 -2 3 0
3 2 3 -4 0
4 -2 -3 4 0
5 -1 -3 -4 0
6 1 3 4 0
7 -1 2 4 0
8 1 -2 -4 0
9 5 0
10 1 2 0 1 6 3 0
11 1 3 0 10 8 6 0
12 1 0 11 10 4 8 0
13 2 0 12 7 5 3 0
14 0 12 13 2 4 5 0
";

/// TINY with variable 3 renamed 2^20 + 1 and variable 4 renamed 2^31 − 1:
/// variables above 2^20 are allowed.
const TINY_BIG_VARS: &str = "\
p cnf 2147483647 8
1 1 2 -1048577 0
2 -1 -2 1048577 0
3 2 1048577 -2147483647 0
4 -2 -1048577 2147483647 0
5 -1 -1048577 -2147483647 0
6 1 1048577 2147483647 0
7 -1 2 2147483647 0
8 1 -2 -2147483647 0
9 1 2 0 1 6 3 0
10 1 1048577 0 9 8 6 0
11 1 0 10 9 4 8 0
12 2 0 11 7 5 3 0
13 0 11 12 2 4 5 0
";

/// Skeleton columns (`lrup_air::input_zk::cols`).
const W: usize = 7;
const ID: usize = 0;
const POS: usize = 1;
const LIT: usize = 2;
const IS_LAST: usize = 3;
const IS_REAL: usize = 4;
const INV: usize = 5;
const IS_FINAL: usize = 6;
/// TINY9's skeleton: 24 rows of clauses 1..=8, clause 9 on row 24.
const CLAUSE9: usize = 24;

/// The canonical field inverse of a positive literal (the honest `inv`).
fn inv(lit: u64) -> u64 {
    Val::from_u64(lit).inverse().as_canonical_u64()
}

fn tiny_cert() -> ZkCertificate {
    let proof = parse_lrup(TINY);
    let clauses = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    let (cert, _, _) = prove_parts_zk(clauses, &generate(&proof), 13);
    ZkCertificate::from_bytes(&cert.to_bytes()).unwrap()
}

/// Deterministic, nonzero offsets summing to zero.
fn offsets() -> Vec<Challenge> {
    let mut d: Vec<Challenge> = (1..5u32)
        .map(|k| {
            Challenge::from_basis_coefficients_fn(|j| {
                Val::from_u64(0x9e37_79b9_7f4a_7c15u64.wrapping_mul(u64::from(k) * 3 + j as u64))
            })
        })
        .collect();
    let sum: Challenge = d.iter().copied().sum();
    d.push(-sum);
    d
}

/// Prove TINY9 with a forged skeleton (and patched traces) and verify it
/// against its own `com_F`. `Ok(Err(e))`: the verifier's rejection;
/// `Err(_)`: the prover panicked (debug checkers).
fn forged(
    skeleton: impl FnOnce(&mut Vec<u64>),
    traces: impl FnOnce(&mut [RowMajorMatrix<Val>]),
) -> std::thread::Result<Result<(), ZkProveVerifyError>> {
    let proof = parse_lrup(TINY9);
    let clauses: Vec<Vec<i32>> = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    let trace = generate(&proof);
    let (mut airs, mut ts, pvs) = zk_batch(&clauses, &trace, 14, &offsets());
    forge_input_skeleton(&mut airs, skeleton);
    traces(&mut ts);
    catch_unwind(AssertUnwindSafe(|| {
        let (cert, _) = prove_zk_batch(&airs, &ts, &pvs, 14);
        let cert = ZkCertificate::from_bytes(&cert.to_bytes()).unwrap();
        verify_zk(&cert.formula, &cert).map(|_| ())
    }))
}

enum Want {
    /// A local constraint of T_input (instance 0).
    InputConstraint,
    /// A bus does not balance.
    BusImbalance,
}

fn expect(name: &str, want: Want, outcome: std::thread::Result<Result<(), ZkProveVerifyError>>) {
    match outcome {
        Ok(Ok(())) => panic!("{name}: forged skeleton ACCEPTED — soundness hole"),
        Err(_) => {
            assert!(cfg!(debug_assertions), "{name}: the release prover panicked");
            eprintln!("{name}: rejected by the prover's debug checkers");
        }
        Ok(Err(e)) => {
            let ok = match want {
                Want::InputConstraint => matches!(
                    e,
                    BatchVerificationError::Verification(VerificationError::OodEvaluationMismatch {
                        index: Some(0)
                    })
                ),
                Want::BusImbalance => {
                    matches!(e, BatchVerificationError::Lookup(LookupError::TerminalSumNonZero))
                }
            };
            assert!(ok, "{name}: rejected for another reason: {e:?}");
            eprintln!("{name}: rejected: {e:?}");
        }
    }
}

/// The honest TINY9 batch (control): the patching helpers keep it valid.
#[test]
fn honest_tiny9_verifies() {
    match forged(|_| {}, |_| {}) {
        Ok(Ok(())) => {}
        other => panic!("honest TINY9 must verify: {:?}", other.map(|r| r.err())),
    }
}

/// Input ids not consecutive: clause 9 numbered 10 (a gap) or 8 (a repeat).
/// The id ramp I3' fails on T_input.
#[test]
fn non_consecutive_input_ids_rejected() {
    expect(
        "id gap",
        Want::InputConstraint,
        forged(|s| s[CLAUSE9 * W + ID] = 10, |_| {}),
    );
    expect(
        "id repeat",
        Want::InputConstraint,
        forged(|s| s[CLAUSE9 * W + ID] = 8, |_| {}),
    );
}

/// The derived ids must start right after the formula. The skeleton gains
/// an uncited clause 10 = (5) on the first pad row, so the formula has
/// n = 10 and derived line 10 would shadow input clause 10; or loses
/// clause 9 (n = 8), leaving a gap. COPY is untouched (the clause is
/// uncited), so only ANCHOR (provides n + 1, the line tables consume 10) is
/// off.
#[test]
fn derived_ids_not_anchored_after_the_formula_rejected() {
    expect(
        "T_derived row 0 shadows input clause 10",
        Want::BusImbalance,
        forged(
            |s| {
                let row = CLAUSE9 + 1;
                s[CLAUSE9 * W + IS_FINAL] = 0;
                s[row * W..(row + 1) * W].copy_from_slice(&[10, 1, 5, 1, 1, inv(5), 1]);
            },
            |_| {},
        ),
    );
    expect(
        "gap between the formula and the derived ids",
        Want::BusImbalance,
        forged(
            |s| {
                s[CLAUSE9 * W..(CLAUSE9 + 1) * W].fill(0);
                s[(CLAUSE9 - 1) * W + IS_FINAL] = 1;
            },
            |_| {},
        ),
    );
}

/// I8' (`lit · inv = is_real`, every row) and I5' on `inv`: a zero literal
/// on a real row (clause 9 = (0), whatever its `inv`), a wrong `inv` on a
/// real row (clause 9 = (5) with `inv = 1`), and a nonzero `inv` on a pad
/// row all fail locally on T_input. Clause 9 is uncited, so COPY balances.
#[test]
fn zero_literal_or_bad_inverse_rejected() {
    expect(
        "zero literal",
        Want::InputConstraint,
        forged(
            |s| {
                s[CLAUSE9 * W + LIT] = 0;
                s[CLAUSE9 * W + INV] = 0;
            },
            |_| {},
        ),
    );
    expect(
        "wrong inv on a real row",
        Want::InputConstraint,
        forged(|s| s[CLAUSE9 * W + INV] = 1, |_| {}),
    );
    expect(
        "nonzero inv on a pad row",
        Want::InputConstraint,
        forged(|s| s[30 * W + INV] = 1, |_| {}),
    );
}

/// No variable cap: a refutation over variables 2^20 + 1 and 2^31 − 1
/// proves, verifies against its
/// `com_F`, and the CNF checks against the opening.
#[test]
fn variables_above_2_20_prove_and_verify() {
    let proof = parse_lrup(TINY_BIG_VARS);
    let clauses: Vec<Vec<i32>> = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    assert!(clauses.iter().flatten().any(|l| l.unsigned_abs() > 1 << 20));
    let (cert, opening, _) = prove_parts_zk(clauses.clone(), &generate(&proof), 13);
    let cert = ZkCertificate::from_bytes(&cert.to_bytes()).unwrap();
    verify_zk(&cert.formula, &cert).expect("a formula over large variables must verify");
    assert!(check_formula(&clauses, &opening, &cert.formula));
}

/// A nonzero pad row (an id, or a COPY-reachable position, below the real
/// rows): I5' fails on T_input.
#[test]
fn nonzero_pad_row_rejected() {
    expect(
        "pad row with an id",
        Want::InputConstraint,
        forged(|s| s[30 * W + ID] = 7, |_| {}),
    );
    expect(
        "pad row with pos 1 and is_last",
        Want::InputConstraint,
        forged(
            |s| {
                s[30 * W + POS] = 1;
                s[30 * W + IS_LAST] = 1;
            },
            |_| {},
        ),
    );
    // A pad row marked real breaks the pad suffix / clause-end rules.
    expect(
        "pad row marked real",
        Want::InputConstraint,
        forged(|s| s[30 * W + IS_REAL] = 1, |_| {}),
    );
}

/// The statement binds: a certificate is rejected against another formula's
/// `com_F` (the embedded statement differs), and still rejected when its
/// embedded statement is swapped too (the PCS openings do not match the
/// other root). Two proofs of one formula give different `com_F` (fresh
/// formula seeds).
#[test]
fn another_formulas_commitment_rejected_and_com_f_is_fresh() {
    let a = tiny_cert();
    let b = tiny_cert();
    assert_ne!(a.formula, b.formula, "two proofs of one formula share com_F");
    assert_eq!(a.formula.log_height, b.formula.log_height);
    verify_zk(&a.formula, &a).expect("honest certificate must verify");

    match verify_zk(&b.formula, &a) {
        Err(BatchVerificationError::Verification(VerificationError::InvalidProofShape(
            InvalidProofShapeError::PreprocessedVerifierKeyInconsistency,
        ))) => {}
        other => panic!("another formula's com_F: {other:?}"),
    }
    let mut swapped = ZkCertificate::from_bytes(&a.to_bytes()).unwrap();
    swapped.formula = b.formula;
    let err = verify_zk(&b.formula, &swapped).expect_err("swapped com_F must be rejected");
    eprintln!("swapped com_F: rejected: {err:?}");
}
