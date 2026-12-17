//! The sharded LogUp size cap (`LOGUP_ROWS_BITS`) at the verifier and prover
//! entry points.
//!
//! No test can build a certificate past the real cap (2^55 lookup
//! occurrences), so the cap is lowered with the `with_logup_rows_bits` test
//! hook until an honest two-shard TINY certificate exceeds it. The hook is
//! process-global: this binary holds a single test.

use std::panic::{AssertUnwindSafe, catch_unwind};

use lrup_backend_p3::test_hooks::with_logup_rows_bits;
use lrup_backend_p3::{
    LOGUP_ROWS_BITS, ShardedCertificate, ShardedVerifyError, prove_sharded_parts,
    verify_sharded_parts,
};
use lrup_core::{Proof, parse_lrup};
use lrup_trace::TraceSource;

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

const ID_ENDS: [u32; 2] = [10, 13];

/// Lookup occurrences per row (Lean `Air.occsPerRow`): input, derived, hint,
/// conflict, range. Shards after the first have no T_input.
const OCCS: [u128; 5] = [1, 2, 5, 4, 1];

fn clauses(proof: &Proof) -> Vec<Vec<i32>> {
    proof.inputs.iter().map(|c| c.lits.clone()).collect()
}

fn prove(proof: &Proof) -> ShardedCertificate {
    let source = TraceSource::new(proof);
    let (cert, _) = prove_sharded_parts(&clauses(proof), 1, &ID_ENDS, |spec| {
        source.shard(spec.id_start..=spec.id_end, spec.with_input)
    });
    ShardedCertificate::from_bytes(&cert.to_bytes()).expect("certificate round-trip failed")
}

/// `N = Σ_shards Σ_AIRs occs · 2^degree_bits`, from the certificate's shape.
fn declared_lookup_rows(cert: &ShardedCertificate) -> u128 {
    cert.shards
        .iter()
        .map(|s| {
            let db = &s.batch_proof.degree_bits;
            let occs = &OCCS[OCCS.len() - db.len()..];
            occs.iter().zip(db).map(|(o, &b)| o << b).sum::<u128>()
        })
        .sum()
}

#[test]
fn logup_size_cap_enforced() {
    let proof = parse_lrup(TINY);
    let cert = prove(&proof);
    let verify = || verify_sharded_parts(&clauses(&proof), 1, &cert).map(|_| ());

    let n = declared_lookup_rows(&cert);
    // Two T_range tables (2^20 rows each) dominate: 2^21 < N < 2^22.
    let below = n.ilog2();
    assert!(n > 1u128 << below && n <= 1u128 << (below + 1));
    assert!(below + 1 < LOGUP_ROWS_BITS);

    verify().expect("honest two-shard TINY must verify under the real cap");
    with_logup_rows_bits(below + 1, verify).expect("N ≤ 2^(⌊log2 N⌋+1): must verify");
    match with_logup_rows_bits(below, verify) {
        Err(ShardedVerifyError::LogupSizeExceeded {
            lookup_rows,
            max_bits,
        }) => {
            assert_eq!(
                lookup_rows, n,
                "the verifier counts from the declared heights"
            );
            assert_eq!(max_bits, below);
        }
        other => panic!("expected LogupSizeExceeded, got {other:?}"),
    }

    // The prover refuses before proving anything.
    let refused = with_logup_rows_bits(below, || catch_unwind(AssertUnwindSafe(|| prove(&proof))));
    assert!(
        refused.is_err(),
        "the prover must refuse a shard set over the cap"
    );
}
