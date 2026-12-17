//! Private-formula mode (`lrup_air::input_private`, `sharded/private.rs`).
//!
//! Positive: TINY with one variable renamed above 2^20 (`BIG_VAR`), proved in
//! private mode as two shards, verified natively from the clauses and from
//! the commitment alone. Negatives: malformed skeletons (id gap / repeat,
//! nonzero pad row, wrong `n`, zero literal, wrong `inv` on a real row,
//! nonzero `inv` on a pad row), shown on the constraint system directly, and
//! one (nonzero pad row) end to end through a forged proof. A variable index
//! above 2^20 satisfies every constraint (literals are only checked nonzero).
//! Shard 0's T_range (`PrivateRangeAir`) rejects a corrupted value column
//! (a repeated or skipped value, a nonzero start).
//!
//! The skeleton forgeries use `test_hooks::with_private_skeleton_edits`,
//! process-global: run this binary with `--test-threads=1`. Each proving test
//! commits a 2^20-row T_range (release, ~1.5 GB).

mod common;

use common::expect_verifier_reject;
use p3_air::{Air, BaseAir, check_all_constraints};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::dense::RowMajorMatrix;

use lrup_air::input_private::cols;
use lrup_air::range::{PrivateRangeAir, RANGE_ROWS, RangeAir};
use lrup_backend_p3::test_hooks::with_private_skeleton_edits;
use lrup_backend_p3::{
    LrupProofAir, PrivateInputAir, PrivateShardedProver, ShardLayout,
    ShardedCertificate, Val, private_formula_commitment, verify_sharded_parts,
    verify_sharded_private, verify_sharded_private_committed,
};
use lrup_core::{Proof, parse_lrup};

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

/// TINY: 8 clauses of 3 literals, so T_input has 24 real rows at height 32.
const N: usize = 8;
const ROWS: usize = 24;
const HEIGHT: usize = 32;

fn clauses(proof: &Proof) -> Vec<Vec<i32>> {
    proof.inputs.iter().map(|c| c.lits.clone()).collect()
}

/// A variable index above 2^20.
const BIG_VAR: i32 = 3_000_001;

/// TINY with variable 4 renamed to [`BIG_VAR`]. Variable 4 occurs only in
/// input clauses (no derived clause), so the refutation is unchanged.
fn tiny_big() -> Proof {
    let mut proof = parse_lrup(TINY);
    for c in &mut proof.inputs {
        for l in &mut c.lits {
            if l.unsigned_abs() == 4 {
                *l = l.signum() * BIG_VAR;
            }
        }
    }
    proof
}

fn private_input(proof: &Proof) -> LrupProofAir {
    let air = PrivateInputAir::new(clauses(proof), None).unwrap();
    assert_eq!(air.height(), HEIGHT);
    LrupProofAir::PrivateInput(air)
}

/// Prove `proof` in private mode along `id_ends`, returning the certificate
/// (round-tripped through its bytes) and shard 0's preprocessed commitment.
fn prove_private(proof: &Proof, id_ends: Vec<u32>) -> (ShardedCertificate, lrup_backend_p3::Cap) {
    let prover = PrivateShardedProver::commit(proof, &ShardLayout::pow2(id_ends), None)
        .unwrap_or_else(|e| panic!("{e}"));
    let com = prover.formula_commitment().clone();
    let cert = prover.certificate().unwrap_or_else(|e| panic!("{e}"));
    let cert = ShardedCertificate::from_bytes(&cert.to_bytes()).expect("round-trip failed");
    (cert, com)
}

#[test]
fn private_sharded_round_trip() {
    let proof = tiny_big();
    let clauses = clauses(&proof);
    assert!(clauses.iter().flatten().any(|l| l.unsigned_abs() > 1 << 20));
    let (cert, com) = prove_private(&proof, vec![11, 13]);
    assert_eq!(cert.shards.len(), 2);
    let bits = &cert.shards[0].batch_proof.degree_bits;
    assert_eq!(bits[0], 5, "T_input at (24 + 1).next_power_of_two() = 32 rows");

    // From the clauses, and from the commitment alone.
    let v = verify_sharded_private(&clauses, &cert).expect("private verify from the clauses");
    assert_eq!(v.shards[0].spec.id_start, N as u32 + 1);
    assert_eq!(private_formula_commitment(&clauses, bits).unwrap(), com);
    let w = verify_sharded_private_committed(N, &com, &cert).expect("private verify from com");
    assert_eq!((&v.shards, v.bindings_root, v.alpha), (&w.shards, w.bindings_root, w.alpha));

    // A wrong clause count, another formula, the public verifier: rejected.
    for n in [N - 1, N + 1] {
        assert!(verify_sharded_private_committed(n, &com, &cert).is_err(), "n = {n}");
    }
    let mut other = clauses.clone();
    other[N - 1][0] = -other[N - 1][0];
    assert!(verify_sharded_private(&other, &cert).is_err());
    let other_com = private_formula_commitment(&other, bits).unwrap();
    assert_ne!(other_com, com);
    assert!(verify_sharded_private_committed(N, &other_com, &cert).is_err());
    assert!(verify_sharded_parts(&clauses, 1, &cert).is_err());
}

/// A prover committing a skeleton with a nonzero pad row (the reserved last
/// row) is rejected by the commitment-only verifier: I5' fails.
#[test]
fn forged_pad_row_is_rejected() {
    let edits = [(HEIGHT - 1, cols::LIT, 5)];
    let err = expect_verifier_reject(
        "nonzero pad row",
        || with_private_skeleton_edits(&edits, || prove_private(&parse_lrup(TINY), vec![13])),
        |(cert, com)| verify_sharded_private_committed(N, &com, &cert).map(|_| ()),
    );
    eprintln!("{err:?}");
}

/// Whether TINY's private skeleton, with `edits`, satisfies every local
/// constraint for the public value `n` (`use` = 0 throughout).
fn locally_valid(edits: &[(usize, usize, i64)], n: usize) -> bool {
    locally_valid_for(&parse_lrup(TINY), edits, n)
}

fn locally_valid_for(proof: &Proof, edits: &[(usize, usize, i64)], n: usize) -> bool {
    let air = private_input(proof);
    let main = RowMajorMatrix::new(vec![Val::ZERO; HEIGHT], 1);
    with_private_skeleton_edits(edits, || {
        check_all_constraints(&air, &main, &[Val::from_usize(n)], None).is_ok()
    })
}

#[test]
fn malformed_skeletons_break_local_constraints() {
    assert!(locally_valid(&[], N));
    let id_of = |r: usize| (r / 3 + 1) as i64;

    // Clause 2 onward shifted up: ids 1, 3, 4, ..., 9 (n follows the shift).
    let gap: Vec<_> = (3..ROWS).map(|r| (r, cols::ID, id_of(r) + 1)).collect();
    assert!(!locally_valid(&gap, N + 1));
    // Clause 2 reuses id 1: ids 1, 1, 2, ..., 7.
    let repeat: Vec<_> = (3..ROWS).map(|r| (r, cols::ID, id_of(r) - 1)).collect();
    assert!(!locally_valid(&repeat, N - 1));
    // A nonzero pad row (the reserved last row, or the first pad row).
    assert!(!locally_valid(&[(HEIGHT - 1, cols::LIT, 5)], N));
    assert!(!locally_valid(&[(ROWS, cols::ID, N as i64 + 1)], N));
    // A wrong clause count.
    assert!(!locally_valid(&[], N - 1));
    assert!(!locally_valid(&[], N + 1));
}

/// I8' `lit · inv = is_real`: only nonzero literals, with their inverse on
/// real rows and 0 on pad rows. TINY's row 0 is clause 1's literal +1
/// (`inv` 1).
#[test]
fn literals_are_checked_nonzero_only() {
    // A zero literal, with `inv` kept or zeroed too.
    assert!(!locally_valid(&[(0, cols::LIT, 0)], N));
    assert!(!locally_valid(&[(0, cols::LIT, 0), (0, cols::INV, 0)], N));
    // A wrong `inv` on a real row; a nonzero `inv` on a pad row.
    assert!(!locally_valid(&[(0, cols::INV, 5)], N));
    assert!(!locally_valid(&[(0, cols::LIT, -1)], N));
    assert!(!locally_valid(&[(ROWS, cols::INV, 1)], N));
    assert!(!locally_valid(&[(HEIGHT - 1, cols::INV, 1)], N));
    // A variable index above 2^20 satisfies every constraint.
    assert!(locally_valid_for(&tiny_big(), &[], N));
}

/// [`PrivateRangeAir`] with its value column replaced by `vals`: a prover
/// committing a corrupted range table in shard 0.
struct ForgedRange {
    vals: Vec<Val>,
}

impl BaseAir<Val> for ForgedRange {
    fn width(&self) -> usize {
        <PrivateRangeAir as BaseAir<Val>>::width(&PrivateRangeAir)
    }

    fn preprocessed_width(&self) -> usize {
        <PrivateRangeAir as BaseAir<Val>>::preprocessed_width(&PrivateRangeAir)
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<Val>> {
        Some(RowMajorMatrix::new(self.vals.clone(), 1))
    }
}

impl<AB: p3_lookup::InteractionBuilder<F = Val>> Air<AB> for ForgedRange {
    fn eval(&self, builder: &mut AB) {
        PrivateRangeAir.eval(builder)
    }
}

#[test]
fn corrupted_range_column_breaks_private_range() {
    let honest: Vec<Val> = (0..RANGE_ROWS as u64).map(Val::from_u64).collect();
    let mult = RowMajorMatrix::new(vec![Val::ZERO; RANGE_ROWS], 1);
    let valid = |vals: Vec<Val>| {
        check_all_constraints(&ForgedRange { vals }, &mult, &[], Some(1)).is_ok()
    };
    assert!(valid(honest.clone()));
    // The plain RangeAir has no such constraints: the same forgery passes it.
    let mut repeated = honest.clone();
    repeated[1000] = repeated[999];
    let plain = RowMajorMatrix::new(repeated.clone(), 1);
    assert!(valid_plain(plain, &mult));
    assert!(!valid(repeated));
    let mut skipped = honest.clone();
    skipped[1000] += Val::ONE;
    assert!(!valid(skipped));
    let shifted: Vec<Val> = honest.iter().map(|v| *v + Val::ONE).collect();
    assert!(!valid(shifted));
}

/// RangeAir's local constraints (none) on a given value column.
fn valid_plain(vals: RowMajorMatrix<Val>, mult: &RowMajorMatrix<Val>) -> bool {
    struct Plain(RowMajorMatrix<Val>);
    impl BaseAir<Val> for Plain {
        fn width(&self) -> usize {
            1
        }
        fn preprocessed_width(&self) -> usize {
            1
        }
        fn preprocessed_trace(&self) -> Option<RowMajorMatrix<Val>> {
            Some(self.0.clone())
        }
    }
    impl<AB: p3_lookup::InteractionBuilder<F = Val>> Air<AB> for Plain {
        fn eval(&self, builder: &mut AB) {
            RangeAir.eval(builder)
        }
    }
    check_all_constraints(&Plain(vals), mult, &[], Some(1)).is_ok()
}
