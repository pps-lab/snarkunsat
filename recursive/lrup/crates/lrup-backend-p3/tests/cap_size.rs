//! Merkle caps with extra roots (transcript malleability, `src/caps.rs`).
//!
//! An honest commitment is a single root. p3 0.6.3 deserialized a cap of any
//! length, opened paths only against root 0, and absorbed every root into the
//! transcript, so extra roots moved message boundaries while being bound by
//! nothing. p3 0.9 rejects a wrong root count in the MMCS at query time
//! (`check_cap_size`, `WrongCapSize`); `caps.rs` rejects it before anything
//! is absorbed. Both must hold for every commitment kind.
//!
//! Padding a finished certificate would not exercise the gap: the extra
//! digest changes every later challenge and the proof fails anyway. So the
//! padded certificates here come from the real prover with
//! `test_hooks::pad_commits` appending the extra digest at commit time,
//! before the prover observes it. Each such certificate
//!
//! - passes the verifier without the cap checks (`without_cap_check`: no `caps.rs`, MMCS
//!   opening against root 0 only, as 0.6.3 did) — so it is transcript-
//!   consistent and really exercises the gap;
//! - fails with `caps.rs`'s error (`CapMismatch`) on the real verifier;
//! - fails with p3's `WrongCapSize` with `caps.rs` switched off
//!   (`without_backend_cap_check`).
//!
//! The hook state is process-global: every test takes `serial()`.

use std::sync::{Mutex, MutexGuard};

use p3_batch_stark::{BatchCommitments, BatchVerificationError, VerificationError};
use p3_fri::verifier::FriError;
use p3_merkle_tree::MerkleTreeError;
use p3_symmetric::MerkleCap;

use lrup_backend_p3::test_hooks::{
    Digest, pad_commits, record_commits, without_backend_cap_check, without_cap_check,
};
use lrup_backend_p3::{
    Certificate, ProveVerifyError, ShardedCertificate, VerifyError, ZkCertificate,
    ZkProveVerifyError,
    prove_parts, prove_parts_zk, prove_sharded_parts, verify_parts, verify_parts_zk,
    verify_sharded_parts,
};
use lrup_core::{Proof, parse_lrup};
use lrup_trace::{TraceSource, generate};

type Cap = MerkleCap<p3_goldilocks::Goldilocks, Digest>;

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

static SERIAL: Mutex<()> = Mutex::new(());

fn serial() -> MutexGuard<'static, ()> {
    SERIAL.lock().unwrap_or_else(|e| e.into_inner())
}

fn tiny() -> (Proof, Vec<Vec<i32>>) {
    let proof = parse_lrup(TINY);
    let clauses = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    (proof, clauses)
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Main,
    Permutation,
    Quotient,
    Random,
    /// The first FRI commit-phase commitment.
    Fri,
}

/// Every cap of one batch proof, tagged with its kind.
fn caps<'a>(
    commitments: &'a BatchCommitments<Cap>,
    fri_commits: &'a [Cap],
) -> Vec<(Kind, &'a Cap)> {
    let mut caps = vec![(Kind::Main, &commitments.main)];
    caps.extend(commitments.permutation.iter().map(|c| (Kind::Permutation, c)));
    caps.push((Kind::Quotient, &commitments.quotient_chunks));
    caps.extend(commitments.random.iter().map(|c| (Kind::Random, c)));
    assert!(!fri_commits.is_empty(), "FRI proof has no commit-phase commitments");
    caps.push((Kind::Fri, &fri_commits[0]));
    caps.extend(fri_commits[1..].iter().map(|c| (Kind::Fri, c)));
    caps
}

fn root(caps: &[(Kind, &Cap)], kind: Kind) -> Digest {
    let cap = caps
        .iter()
        .find(|(k, _)| *k == kind)
        .unwrap_or_else(|| panic!("proof has no {kind:?} commitment"))
        .1;
    assert_eq!(cap.num_roots(), 1, "honest {kind:?} cap");
    cap.roots()[0]
}

/// The prover's commit calls that produced `target` in the recorded run.
fn calls_for(recorded: &[Digest], target: Digest) -> Vec<usize> {
    let calls: Vec<usize> = (0..recorded.len()).filter(|&i| recorded[i] == target).collect();
    assert!(!calls.is_empty(), "target root was never committed");
    calls
}

/// Exactly the targeted cap (`kind`, first of its kind) carries two roots.
fn assert_padded(caps: &[(Kind, &Cap)], kind: Kind) {
    let mut seen = false;
    for (k, cap) in caps {
        let want = if *k == kind && !seen {
            seen = true;
            2
        } else {
            1
        };
        assert_eq!(cap.num_roots(), want, "{k:?} cap root count (padding {kind:?})");
    }
}

fn expected_error(kind: Kind) -> FriError<MerkleTreeError, MerkleTreeError> {
    match kind {
        Kind::Fri => FriError::CommitPhaseMmcsError(MerkleTreeError::CapMismatch),
        _ => FriError::InputError(MerkleTreeError::CapMismatch),
    }
}

/// p3 0.9's own MMCS rejection of a padded cap: one root expected, two found.
fn expected_upstream_error(kind: Kind) -> FriError<MerkleTreeError, MerkleTreeError> {
    let e = MerkleTreeError::WrongCapSize { expected: 1, got: 2 };
    match kind {
        Kind::Fri => FriError::CommitPhaseMmcsError(e),
        _ => FriError::InputError(e),
    }
}

fn assert_upstream_rejection<T: std::fmt::Debug>(
    result: Result<T, ProveVerifyError>,
    kind: Kind,
    what: &str,
) {
    match result {
        Err(VerifyError::Batch(BatchVerificationError::Verification(
            VerificationError::InvalidOpeningArgument(e),
        ))) if format!("{e:?}") == format!("{:?}", expected_upstream_error(kind)) => {}
        Ok(_) => panic!("{what}: padded {kind:?} cap ACCEPTED without caps.rs"),
        Err(e) => panic!("{what}: padded {kind:?} cap rejected without caps.rs, but not by p3's cap check: {e:?}"),
    }
}

fn assert_cap_rejection<T: std::fmt::Debug>(
    result: Result<T, ProveVerifyError>,
    kind: Kind,
    what: &str,
) {
    match result {
        Err(VerifyError::Batch(BatchVerificationError::Verification(
            VerificationError::InvalidOpeningArgument(e),
        )))
            if format!("{e:?}") == format!("{:?}", expected_error(kind)) => {}
        Ok(_) => panic!("{what}: padded {kind:?} cap ACCEPTED"),
        Err(e) => panic!("{what}: padded {kind:?} cap rejected with the wrong error: {e:?}"),
    }
}

// ---- monolithic ------------------------------------------------------------

fn prove_mono() -> Certificate {
    let (proof, clauses) = tiny();
    let (cert, _) = prove_parts(clauses, 1, &generate(&proof), 9, 13);
    Certificate::from_bytes(&cert.to_bytes()).expect("certificate round-trip failed")
}

fn verify_mono(cert: &Certificate) -> Result<(), ProveVerifyError> {
    verify_parts(tiny().1, 1, cert).map(|_| ())
}

fn mono_caps(cert: &Certificate) -> Vec<(Kind, &Cap)> {
    let bp = &cert.batch_proof;
    caps(&bp.commitments, &bp.opening_proof.commit_phase_commits)
}

fn check_mono(kind: Kind) {
    let _g = serial();
    let (honest, recorded) = record_commits(prove_mono);
    verify_mono(&honest).expect("honest monolithic certificate must verify");

    let calls = calls_for(&recorded, root(&mono_caps(&honest), kind));
    let padded = pad_commits(&calls, prove_mono);
    assert_padded(&mono_caps(&padded), kind);

    without_cap_check(|| verify_mono(&padded))
        .expect("transcript-consistent padded certificate must pass the verifier without the cap check");
    assert_cap_rejection(verify_mono(&padded), kind, "monolithic");
    assert_upstream_rejection(without_backend_cap_check(|| verify_mono(&padded)), kind, "monolithic");
}

#[test]
fn mono_main() {
    check_mono(Kind::Main);
}

#[test]
fn mono_permutation() {
    check_mono(Kind::Permutation);
}

#[test]
fn mono_quotient() {
    check_mono(Kind::Quotient);
}

#[test]
fn mono_fri_commit_phase() {
    check_mono(Kind::Fri);
}

/// Wire-level malformations of a finished certificate: the main cap's bincode
/// `Vec` length rewritten to 0 (root dropped), 2 (one digest appended) or 3.
/// p3 0.9 refuses a non-power-of-two root count while deserializing
/// (`MerkleCap`'s `Deserialize`, p3-symmetric `hash.rs:74`), so 0 and 3 never
/// decode; 2 decodes, and the verifier must reject it with the cap error
/// before touching the transcript, not panic.
#[test]
fn mono_wire_level_root_count() {
    let _g = serial();
    let bytes = prove_mono().to_bytes();
    // CertificateFor -> BatchProof -> BatchCommitments -> main: MerkleCap,
    // serialized as its root Vec: u64 LE length, then 6 u64 limbs per root.
    assert_eq!(bytes[..8], 1u64.to_le_bytes(), "main cap length prefix");
    let root = &bytes[8..8 + 48];
    let with_roots = |n: u64| {
        let mut wire = n.to_le_bytes().to_vec();
        for _ in 0..n {
            wire.extend_from_slice(root);
        }
        wire.extend_from_slice(&bytes[8 + 48..]);
        wire
    };

    for n in [0, 3] {
        assert!(
            Certificate::from_bytes(&with_roots(n)).is_err(),
            "a {n}-root cap must not deserialize"
        );
    }
    let cert = Certificate::from_bytes(&with_roots(2)).expect("bincode accepts a 2-root cap");
    assert_cap_rejection(verify_mono(&cert), Kind::Main, "2 roots");
}

// ---- sharded ---------------------------------------------------------------

const ID_ENDS: [u32; 2] = [10, 13];

fn prove_shards() -> ShardedCertificate {
    let (proof, clauses) = tiny();
    let source = TraceSource::new(&proof);
    let (cert, _) = prove_sharded_parts(&clauses, 1, &ID_ENDS, |spec| {
        source.shard(spec.id_start..=spec.id_end, spec.with_input)
    });
    ShardedCertificate::from_bytes(&cert.to_bytes()).expect("certificate round-trip failed")
}

fn verify_shards(cert: &ShardedCertificate) -> Result<(), ProveVerifyError> {
    verify_sharded_parts(&tiny().1, 1, cert).map(|_| ())
}

fn shard_caps(cert: &ShardedCertificate, shard: usize) -> Vec<(Kind, &Cap)> {
    let bp = &cert.shards[shard].batch_proof;
    caps(&bp.commitments, &bp.opening_proof.commit_phase_commits)
}

fn check_sharded(shard: usize, kind: Kind) {
    let _g = serial();
    let (honest, recorded) = record_commits(prove_shards);
    assert_eq!(honest.shards.len(), 2);
    verify_shards(&honest).expect("honest 2-shard certificate must verify");

    // A main root is committed twice (phase 1 and the phase-2 recommit);
    // both calls are padded so the prover's recommit check still holds.
    let calls = calls_for(&recorded, root(&shard_caps(&honest, shard), kind));
    let padded = pad_commits(&calls, prove_shards);
    for s in 0..2 {
        if s == shard {
            assert_padded(&shard_caps(&padded, s), kind);
        } else {
            shard_caps(&padded, s)
                .iter()
                .for_each(|(k, c)| assert_eq!(c.num_roots(), 1, "shard {s} {k:?}"));
        }
    }

    without_cap_check(|| verify_shards(&padded))
        .expect("transcript-consistent padded certificate must pass the verifier without the cap check");
    assert_cap_rejection(verify_shards(&padded), kind, &format!("shard {shard}"));
    assert_upstream_rejection(
        without_backend_cap_check(|| verify_shards(&padded)),
        kind,
        &format!("shard {shard}"),
    );
}

#[test]
fn sharded_shard0_main() {
    check_sharded(0, Kind::Main);
}

#[test]
fn sharded_shard1_main() {
    check_sharded(1, Kind::Main);
}

#[test]
fn sharded_shard1_permutation() {
    check_sharded(1, Kind::Permutation);
}

#[test]
fn sharded_shard1_quotient() {
    check_sharded(1, Kind::Quotient);
}

#[test]
fn sharded_shard1_fri_commit_phase() {
    check_sharded(1, Kind::Fri);
}

// ---- zero knowledge --------------------------------------------------------

fn prove_zk() -> ZkCertificate {
    let (proof, clauses) = tiny();
    let (cert, _) = prove_parts_zk(clauses, 1, &generate(&proof), 9, 13);
    ZkCertificate::from_bytes(&cert.to_bytes()).expect("certificate round-trip failed")
}

fn verify_zk(cert: &ZkCertificate) -> Result<(), ZkProveVerifyError> {
    verify_parts_zk(tiny().1, 1, cert).map(|_| ())
}

fn zk_caps(cert: &ZkCertificate) -> Vec<(Kind, &Cap)> {
    let bp = &cert.batch_proof;
    caps(&bp.commitments, &bp.opening_proof.1.commit_phase_commits)
}

fn check_zk(kind: Kind) {
    let _g = serial();
    // Salts and blinding come from OS entropy, so roots differ between runs,
    // but the sequence of commit calls does not: pad by call index.
    let (honest, recorded) = record_commits(prove_zk);
    verify_zk(&honest).expect("honest ZK certificate must verify");

    let calls = calls_for(&recorded, root(&zk_caps(&honest), kind));
    let padded = pad_commits(&calls, prove_zk);
    assert_padded(&zk_caps(&padded), kind);

    without_cap_check(|| verify_zk(&padded))
        .expect("transcript-consistent padded certificate must pass the verifier without the cap check");
    assert_cap_rejection(verify_zk(&padded), kind, "ZK");
    assert_upstream_rejection(without_backend_cap_check(|| verify_zk(&padded)), kind, "ZK");
}

#[test]
fn zk_main() {
    check_zk(Kind::Main);
}

#[test]
fn zk_permutation() {
    check_zk(Kind::Permutation);
}

#[test]
fn zk_quotient() {
    check_zk(Kind::Quotient);
}

#[test]
fn zk_random() {
    check_zk(Kind::Random);
}

#[test]
fn zk_fri_commit_phase() {
    check_zk(Kind::Fri);
}
