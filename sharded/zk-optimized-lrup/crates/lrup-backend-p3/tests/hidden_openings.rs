//! Hidden openings of the hiding PCS with a wrong length (`src/hiding_shape.rs`).
//!
//! A ZK opening proof is `(hidden, fri)`, `hidden[round][matrix][point]` the
//! random-codeword values stripped from the public openings. p3 0.6.3's
//! `HidingFriPcs::verify` checks the round / matrix / point counts but
//! appends each hidden vector whatever its length, and the inner PCS absorbs
//! the merged vectors with no length prefix: the prover picks the message
//! boundaries. The verifier must reject, before any PCS or transcript work,
//! every point that does not carry exactly `NUM_RANDOM_CODEWORDS` (4) hidden
//! values. In ZK mode that includes the preprocessed round: T_input's
//! skeleton is committed by the prover like a main trace (`com_F`).
//! ZK shards without T_input have no preprocessed
//! round.
//!
//! Each tampered certificate is also run through the verifier without the
//! shape check (`without_hidden_check`), which must still reject it, only later and
//! for another reason (printed; run with `--nocapture` to see them).
//!
//! Every ZK prove is 5–8 GB: run with `--test-threads=1`. The hook is
//! process-global; every test takes `serial()` as well.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Mutex, MutexGuard, OnceLock};

use p3_batch_stark::{BatchVerificationError, VerificationError};
use p3_field::PrimeCharacteristicRing;
use p3_fri::verifier::FriError;
use p3_merkle_tree::MerkleTreeError;

use lrup_backend_p3::test_hooks::without_hidden_check;
use lrup_backend_p3::{
    Challenge, ShardedVerifyError, ZkCertificate, ZkProveVerifyError, ZkShardedCertificate,
    prove_parts_zk, prove_zk_sharded, verify_zk, verify_zk_sharded, zk_layout,
};
use lrup_core::{Proof, parse_lrup};
use lrup_trace::generate;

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

/// Random codewords per committed matrix (`zk_config::NUM_RANDOM_CODEWORDS`).
const HIDDEN: usize = 4;
/// Opening rounds of a batch holding T_input: random, main, quotient,
/// preprocessed (the hiding skeleton), permutation. A ZK shard without
/// T_input has no preprocessed round (4 rounds).
const ROUNDS_WITH_INPUT: usize = 5;

type Hidden = Vec<Vec<Vec<Vec<Challenge>>>>;
type Pcs = FriError<MerkleTreeError, MerkleTreeError>;

static SERIAL: Mutex<()> = Mutex::new(());

fn serial() -> MutexGuard<'static, ()> {
    SERIAL.lock().unwrap_or_else(|e| e.into_inner())
}

fn tiny() -> (Proof, Vec<Vec<i32>>) {
    let proof = parse_lrup(TINY);
    let clauses = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    (proof, clauses)
}

/// The honest nesting: `rounds` rounds, `HIDDEN` values per point in every
/// round, two points per permutation matrix (the last round).
fn assert_honest_shape(hidden: &Hidden, rounds: usize, what: &str) {
    assert_eq!(hidden.len(), rounds, "{what}: round count");
    for (r, round) in hidden.iter().enumerate() {
        assert!(!round.is_empty(), "{what}: round {r} has no matrices");
        for (m, mat) in round.iter().enumerate() {
            let want_points = match r {
                0 | 2 => 1..=1,
                _ if r == rounds - 1 => 2..=2,
                _ => 1..=2,
            };
            assert!(want_points.contains(&mat.len()), "{what}: round {r} matrix {m} points");
            for (p, point) in mat.iter().enumerate() {
                assert_eq!(point.len(), HIDDEN, "{what}: round {r} matrix {m} point {p}");
            }
        }
    }
}

/// A tampering of one hidden vector, and the error it must raise.
#[derive(Clone, Copy, Debug)]
enum Tamper {
    /// Append a value at (round, last matrix, last point).
    Extra(usize),
    /// Drop a value at (round, last matrix, last point).
    Missing(usize),
    /// Move a value from point 0 to point 1 of the first permutation
    /// matrix: the absorbed total is unchanged, only a boundary moves.
    Moved,
}

/// Apply `t`, returning the `PointEvaluationCountMismatch` it must raise.
fn tamper(hidden: &mut Hidden, t: Tamper) -> Pcs {
    let mismatch = |batch, matrix, point, expected, got| Pcs::PointEvaluationCountMismatch {
        batch,
        matrix,
        point,
        expected,
        got,
    };
    let want = |_| HIDDEN;
    let last = hidden.len() - 1;
    match t {
        Tamper::Extra(r) | Tamper::Missing(r) => {
            let m = hidden[r].len() - 1;
            let p = hidden[r][m].len() - 1;
            let v = &mut hidden[r][m][p];
            if matches!(t, Tamper::Extra(_)) {
                v.push(Challenge::ONE);
            } else {
                assert!(v.pop().is_some(), "nothing to drop");
            }
            let got = v.len();
            mismatch(r, m, p, want(r), got)
        }
        Tamper::Moved => {
            let mat = &mut hidden[last][0];
            let v = mat[0].pop().unwrap();
            mat[1].push(v);
            mismatch(last, 0, 0, HIDDEN, HIDDEN - 1)
        }
    }
}

/// Every tampering of a batch with `rounds` opening rounds: an extra and a
/// missing value in every round, one moved between points.
fn tamperings(rounds: usize) -> Vec<Tamper> {
    let mut ts: Vec<Tamper> = (0..rounds).map(Tamper::Extra).collect();
    ts.extend((0..rounds).map(Tamper::Missing));
    ts.push(Tamper::Moved);
    ts
}

fn assert_shape_rejection(got: Result<(), ZkProveVerifyError>, want: &Pcs, what: &str) {
    match got {
        Err(BatchVerificationError::Verification(VerificationError::InvalidOpeningArgument(e)))
            if format!("{e:?}") == format!("{want:?}") => {}
        Ok(()) => panic!("{what}: ACCEPTED"),
        Err(e) => panic!("{what}: rejected with the wrong error: {e:?} (want {want:?})"),
    }
}

/// The verifier without the shape check must reject too (later, for another reason).
fn without_shape_check<E: std::fmt::Debug>(what: &str, want: &Pcs, run: impl FnOnce() -> Result<(), E>) {
    let outcome = catch_unwind(AssertUnwindSafe(|| without_hidden_check(run)));
    let shown = match &outcome {
        Ok(Ok(())) => panic!("{what}: ACCEPTED by the verifier without the shape check"),
        Ok(Err(e)) => format!("{e:?}"),
        Err(_) => "panic".to_string(),
    };
    assert!(!shown.contains(&format!("{want:?}")), "{what}: the verifier without the shape check raised the shape error");
    eprintln!("{what}: without the shape check: {shown}");
}

// ---- monolithic ------------------------------------------------------------

fn zk_cert() -> &'static ZkCertificate {
    static CERT: OnceLock<ZkCertificate> = OnceLock::new();
    CERT.get_or_init(|| {
        let (proof, clauses) = tiny();
        let (cert, _, _) = prove_parts_zk(clauses, &generate(&proof), 13);
        ZkCertificate::from_bytes(&cert.to_bytes()).unwrap()
    })
}

fn verify_tiny_zk(cert: &ZkCertificate) -> Result<(), ZkProveVerifyError> {
    verify_zk(&cert.formula, cert).map(|_| ())
}

#[test]
fn zk_honest_shape_verifies() {
    let _g = serial();
    let cert = zk_cert();
    assert_honest_shape(&cert.batch_proof.opening_proof.0, ROUNDS_WITH_INPUT, "ZK");
    verify_tiny_zk(cert).expect("honest ZK certificate must verify");
}

#[test]
fn zk_wrong_hidden_lengths_rejected() {
    let _g = serial();
    for t in tamperings(ROUNDS_WITH_INPUT) {
        let mut cert = ZkCertificate::from_bytes(&zk_cert().to_bytes()).unwrap();
        let want = tamper(&mut cert.batch_proof.opening_proof.0, t);
        let cert = ZkCertificate::from_bytes(&cert.to_bytes()).unwrap();
        let what = format!("ZK {t:?}");
        assert_shape_rejection(verify_tiny_zk(&cert), &want, &what);
        without_shape_check(&what, &want, || verify_tiny_zk(&cert));
    }
}

// ---- sharded ---------------------------------------------------------------

/// TINY in two shards (lines 9..=10, 11..=13: M = 3, aligned to the end).
fn sharded_cert() -> &'static ZkShardedCertificate {
    static CERT: OnceLock<ZkShardedCertificate> = OnceLock::new();
    CERT.get_or_init(|| {
        let (proof, _) = tiny();
        let (cert, _, _) = prove_zk_sharded(&proof, &zk_layout(&proof, 3, None));
        assert_eq!(cert.shards.len(), 2);
        ZkShardedCertificate::from_bytes(&cert.to_bytes()).unwrap()
    })
}

fn verify_sharded(cert: &ZkShardedCertificate) -> Result<(), ShardedVerifyError> {
    verify_zk_sharded(&cert.formula, cert).map(|_| ())
}

#[test]
fn sharded_honest_shape_verifies() {
    let _g = serial();
    let cert = sharded_cert();
    for (s, shard) in cert.shards.iter().enumerate() {
        let rounds = ROUNDS_WITH_INPUT - usize::from(s > 0);
        assert_honest_shape(&shard.batch_proof.opening_proof.0, rounds, &format!("shard {s}"));
    }
    verify_sharded(cert).expect("honest two-shard ZK certificate must verify");
}

#[test]
fn sharded_wrong_hidden_lengths_rejected() {
    let _g = serial();
    for s in 0..2 {
        for t in tamperings(ROUNDS_WITH_INPUT - usize::from(s > 0)) {
            let mut cert = ZkShardedCertificate::from_bytes(&sharded_cert().to_bytes()).unwrap();
            let want = tamper(&mut cert.shards[s].batch_proof.opening_proof.0, t);
            let cert = ZkShardedCertificate::from_bytes(&cert.to_bytes()).unwrap();
            let what = format!("shard {s} {t:?}");
            match verify_sharded(&cert) {
                Err(ShardedVerifyError::Batch(e)) => assert_shape_rejection(Err(e), &want, &what),
                other => panic!("{what}: not the shape error: {other:?}"),
            }
            without_shape_check(&what, &want, || verify_sharded(&cert));
        }
    }
}
