//! Malformed certificates are rejected with an error, never a panic:
//! instance counts, degree bits (including the fixed heights of the
//! preprocessed tables), shard layouts and `id_end` claims all come from
//! untrusted bytes. Ends with a byte-corruption sweep over monolithic, ZK
//! and sharded certificates, and a check that no bytes may follow a
//! certificate (decoding is exact, so every byte of the file is bound).

use std::panic::{AssertUnwindSafe, catch_unwind};

use p3_batch_stark::{BatchVerificationError, VerificationError};
use p3_uni_stark::InvalidProofShapeError;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use lrup_backend_p3::{
    Certificate, CertificateError, ShardedCertificate, VerifyError, ZkCertificate, prove,
    prove_sharded, prove_zk, verify, verify_parts, verify_parts_zk, verify_sharded,
    verify_sharded_parts,
};
use lrup_air::range::RANGE_BITS;
use lrup_core::{parse_dimacs, parse_lrup};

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

const TINY_CNF: &str = "\
p cnf 4 8
1 2 -3 0
-1 -2 3 0
2 3 -4 0
-2 -3 4 0
-1 -3 -4 0
1 3 4 0
-1 2 4 0
1 -2 -4 0
";

fn clauses() -> Vec<Vec<i32>> {
    parse_lrup(TINY).inputs.iter().map(|c| c.lits.clone()).collect()
}

fn mono() -> Certificate {
    let (cert, _) = prove(&parse_lrup(TINY));
    Certificate::from_bytes(&cert.to_bytes()).unwrap()
}

fn sharded() -> ShardedCertificate {
    let (cert, _) = prove_sharded(&parse_lrup(TINY), &[10, 13]);
    ShardedCertificate::from_bytes(&cert.to_bytes()).unwrap()
}

/// Run `f`; it must return an error matching `ok`, not accept and not panic.
fn expect_error<T: std::fmt::Debug, E: std::fmt::Debug>(
    name: &str,
    f: impl FnOnce() -> Result<T, E>,
    ok: impl FnOnce(&E) -> bool,
) {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(Err(e)) if ok(&e) => {}
        Ok(Err(e)) => panic!("{name}: rejected with an unexpected error: {e:?}"),
        Ok(Ok(v)) => panic!("{name}: ACCEPTED ({v:?})"),
        Err(_) => panic!("{name}: the verifier PANICKED"),
    }
}

fn is_cert<E: std::fmt::Debug>(want: CertificateError) -> impl FnOnce(&VerifyError<E>) -> bool {
    move |e| matches!(e, VerifyError::Certificate(c) if *c == want)
}

fn is_shape<E: std::fmt::Debug>(e: &VerifyError<E>) -> bool {
    matches!(
        e,
        VerifyError::Batch(BatchVerificationError::Verification(
            VerificationError::InvalidProofShape(_)
        ))
    )
}

// ---- monolithic ------------------------------------------------------------

#[test]
fn instance_count() {
    let mut c = mono();
    c.batch_proof.degree_bits.pop();
    expect_error("4 instances", || verify_parts(clauses(), 1, &c), is_cert(
        CertificateError::InstanceCount { shard: None, expected: 5, got: 4 },
    ));
    c.batch_proof.degree_bits.extend([3, 3]);
    expect_error("6 instances", || verify_parts(clauses(), 1, &c), is_cert(
        CertificateError::InstanceCount { shard: None, expected: 5, got: 6 },
    ));
}

#[test]
fn preprocessed_heights() {
    // T_range is fixed at 2^RANGE_BITS, T_input at its skeleton's height (2^5 here).
    let range = RANGE_BITS;
    for (air, bits, expected) in [(4, range + 1, range), (4, range - 1, range), (0, 6, 5), (0, 4, 5)] {
        let mut c = mono();
        c.batch_proof.degree_bits[air] = bits;
        expect_error(
            &format!("instance {air} at 2^{bits}"),
            || verify_parts(clauses(), 1, &c),
            is_cert(CertificateError::PreprocessedHeight {
                shard: None,
                air,
                expected_degree_bits: expected,
                got: bits,
            }),
        );
    }
}

#[test]
fn degree_bits_out_of_range() {
    for bits in [33, 63, 64, 200, usize::MAX] {
        let mut c = mono();
        c.batch_proof.degree_bits[2] = bits;
        expect_error(&format!("T_hint at {bits} bits"), || verify_parts(clauses(), 1, &c), |e| {
            matches!(
                e,
                VerifyError::Batch(BatchVerificationError::Verification(
                    VerificationError::InvalidProofShape(InvalidProofShapeError::DegreeBitsTooLarge { .. })
                ))
            )
        });
    }
    // In range but wrong: fails later, still without a panic.
    for bits in [0, 1, 20, 32] {
        let mut c = mono();
        c.batch_proof.degree_bits[1] = bits;
        expect_error(&format!("T_derived at {bits} bits"), || verify_parts(clauses(), 1, &c), |_| true);
    }
}

#[test]
fn id_end_claims() {
    let mut c = mono();
    c.id_end = 1 << 29;
    expect_error("id_end 2^29", || verify_parts(clauses(), 1, &c), is_cert(
        CertificateError::IdEndOutOfRange { shard: None, id_end: 1 << 29 },
    ));
    c.id_end = u32::MAX;
    expect_error("id_end u32::MAX", || verify_parts(clauses(), 1, &c), is_cert(
        CertificateError::IdEndOutOfRange { shard: None, id_end: u32::MAX },
    ));
    c.id_end = 8;
    expect_error("id_end before id_start", || verify_parts(clauses(), 1, &c), is_cert(
        CertificateError::IdEndBeforeStart { shard: None, id_start: 9, id_end: 8 },
    ));
    let c = mono();
    expect_error("input parsed with another id_end", || verify(&parse_dimacs(TINY_CNF, 12), &c),
        is_cert(CertificateError::IdEndMismatch { input: 12, certificate: 13 }));
}

#[test]
fn zk_degree_bits() {
    let (c, _) = prove_zk(&parse_lrup(TINY));
    let c = ZkCertificate::from_bytes(&c.to_bytes()).unwrap();
    // Every ZK table is at least 2^9 rows; extended degree bits add 1.
    assert!(c.batch_proof.degree_bits.iter().all(|&b| b >= 10), "{:?}", c.batch_proof.degree_bits);
    // T_range at its non-ZK height: ZK extends every height by one bit.
    for (air, bits) in [(1, 0), (4, RANGE_BITS), (0, 0), (2, 100)] {
        let mut c = ZkCertificate::from_bytes(&c.to_bytes()).unwrap();
        c.batch_proof.degree_bits[air] = bits;
        expect_error(&format!("ZK instance {air} at {bits} bits"), || verify_parts_zk(clauses(), 1, &c), |e| {
            is_shape(e) || matches!(e, VerifyError::Certificate(CertificateError::PreprocessedHeight { .. }))
        });
    }
}

// ---- sharded ---------------------------------------------------------------

#[test]
fn sharded_layouts() {
    let cnf = |id_end| parse_dimacs(TINY_CNF, id_end);
    let mut c = sharded();
    c.shards[0].id_end = 13;
    expect_error("non-increasing id_ends", || verify_sharded(&cnf(13), &c), is_cert(
        CertificateError::IdEndBeforeStart { shard: Some(1), id_start: 14, id_end: 13 },
    ));
    let mut c = sharded();
    c.shards[1].id_end = 1 << 30;
    expect_error("id_end 2^30", || verify_sharded(&cnf(1 << 30), &c), is_cert(
        CertificateError::IdEndOutOfRange { shard: Some(1), id_end: 1 << 30 },
    ));
    let c = sharded();
    expect_error("input parsed with another id_end", || verify_sharded(&cnf(12), &c),
        is_cert(CertificateError::IdEndMismatch { input: 12, certificate: 13 }));
    let mut c = sharded();
    c.shards.clear();
    expect_error("no shards", || verify_sharded(&cnf(13), &c), is_cert(CertificateError::NoShards));
}

#[test]
fn sharded_degree_bits() {
    let mut c = sharded();
    c.shards[1].batch_proof.degree_bits.insert(0, 3);
    expect_error("shard 1 with T_input's slot", || verify_sharded_parts(&clauses(), 1, &c), is_cert(
        CertificateError::InstanceCount { shard: Some(1), expected: 4, got: 5 },
    ));
    let mut c = sharded();
    c.shards[1].batch_proof.degree_bits[3] = RANGE_BITS + 1;
    expect_error("shard 1 T_range one bit too tall", || verify_sharded_parts(&clauses(), 1, &c), is_cert(
        CertificateError::PreprocessedHeight {
            shard: Some(1),
            air: 3,
            expected_degree_bits: RANGE_BITS,
            got: RANGE_BITS + 1,
        },
    ));
    let mut c = sharded();
    c.shards[0].batch_proof.degree_bits[1] = 64;
    expect_error("shard 0 T_derived at 64 bits", || verify_sharded_parts(&clauses(), 1, &c), is_shape);
}

// ---- byte corruption -------------------------------------------------------

/// Flip one random byte at a time; whatever decodes must be rejected without
/// a panic (accepting would mean the byte is not bound, which for these
/// formats only holds for nothing).
fn sweep(name: &str, bytes: &[u8], samples: usize, verify: impl Fn(&[u8]) -> Option<bool>) {
    let mut rng = SmallRng::seed_from_u64(0x5EED ^ bytes.len() as u64);
    let mut decoded = 0;
    for _ in 0..samples {
        let mut b = bytes.to_vec();
        let i = rng.random_range(0..b.len());
        let x: u8 = rng.random_range(1..=255);
        b[i] ^= x;
        match catch_unwind(AssertUnwindSafe(|| verify(&b))) {
            Err(_) => panic!("{name}: the verifier PANICKED on byte {i} ^= {x:#04x}"),
            Ok(Some(true)) => panic!("{name}: byte {i} ^= {x:#04x} ACCEPTED"),
            Ok(Some(false)) => decoded += 1,
            Ok(None) => {}
        }
    }
    println!("{name}: {samples} corruptions, {decoded} decoded and rejected, rest refused at decode");
}

#[test]
fn corrupted_bytes_never_panic() {
    let input = parse_dimacs(TINY_CNF, 13);

    let bytes = mono().to_bytes();
    sweep("monolithic", &bytes, 300, |b| {
        let c = Certificate::from_bytes(b).ok()?;
        let input = parse_dimacs(TINY_CNF, c.id_end);
        Some(verify(&input, &c).is_ok())
    });

    let bytes = sharded().to_bytes();
    sweep("sharded", &bytes, 150, |b| {
        let c = ShardedCertificate::from_bytes(b).ok()?;
        Some(verify_sharded_parts(&clauses(), 1, &c).is_ok())
    });

    let (zk, _) = prove_zk(&parse_lrup(TINY));
    let bytes = zk.to_bytes();
    sweep("zk", &bytes, 100, |b| {
        let c = ZkCertificate::from_bytes(b).ok()?;
        Some(verify_parts_zk(clauses(), 1, &c).is_ok())
    });
    let _ = input;
}

// ---- trailing bytes --------------------------------------------------------

/// Decoding is exact: bytes appended to a certificate are refused at decode
/// (bincode 1's top-level `deserialize` would ignore them). The encoding
/// itself is unchanged: re-encoding a decoded certificate gives the same
/// bytes, which are plain `bincode::serialize` output (after the magic, for
/// sharded certificates).
#[test]
fn trailing_bytes_rejected() {
    fn check<C>(
        name: &str,
        bytes: Vec<u8>,
        plain: Vec<u8>,
        to_bytes: impl Fn(&C) -> Vec<u8>,
        from_bytes: impl Fn(&[u8]) -> Result<C, bincode::Error>,
    ) {
        assert_eq!(bytes, plain, "{name}: encoding is not plain bincode");
        let decoded = from_bytes(&bytes).unwrap_or_else(|e| panic!("{name}: honest bytes: {e}"));
        assert_eq!(to_bytes(&decoded), bytes, "{name}: round trip changed the bytes");
        for tail in [&[0u8][..], &[0xff], &[0; 8], b"junk appended"] {
            let mut b = bytes.clone();
            b.extend_from_slice(tail);
            assert!(from_bytes(&b).is_err(), "{name}: {} trailing byte(s) accepted", tail.len());
        }
    }

    let c = mono();
    check("monolithic", c.to_bytes(), bincode::serialize(&c).unwrap(),
        Certificate::to_bytes, Certificate::from_bytes);

    let c = sharded();
    let mut plain = ShardedCertificate::MAGIC.to_vec();
    plain.extend(bincode::serialize(&c).unwrap());
    check("sharded", c.to_bytes(), plain, ShardedCertificate::to_bytes,
        ShardedCertificate::from_bytes);

    let (c, _) = prove_zk(&parse_lrup(TINY));
    check("zk", c.to_bytes(), bincode::serialize(&c).unwrap(), ZkCertificate::to_bytes,
        ZkCertificate::from_bytes);
}
