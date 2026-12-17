//! Probes of the untrusted backend / trace-gen surface.

use lrup_backend_p3::{Certificate, prove_parts, verify_parts};
use lrup_core::parse_lrup;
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

fn tiny_clauses() -> Vec<Vec<i32>> {
    vec![
        vec![1, 2, -3],
        vec![-1, -2, 3],
        vec![2, 3, -4],
        vec![-2, -3, 4],
        vec![-1, -3, -4],
        vec![1, 3, 4],
        vec![-1, 2, 4],
        vec![1, -2, -4],
    ]
}

fn honest_cert() -> Certificate {
    let proof = parse_lrup(TINY);
    let trace = generate(&proof);
    let (cert, _) = prove_parts(tiny_clauses(), 1, &trace, 9, 13);
    cert
}

/// A1: the certificate must not verify against a DIFFERENT formula of the same
/// shape. Binding is via the verifier-recomputed preprocessed commitment.
#[test]
fn a1_cross_formula_rejected() {
    let cert = honest_cert();
    let mut other = tiny_clauses();
    other[7] = vec![1, -2, 4]; // flip one literal, same shape
    let r = verify_parts(other, 1, &cert);
    println!("A1 cross-formula: {r:?}");
    assert!(r.is_err(), "SOUNDNESS: cert verified against a different formula");
}

/// A2: literal ORDER inside a clause is part of the preprocessed skeleton.
/// A CNF that is logically identical but ordered differently must fail —
/// this is a usability trap, not a soundness hole.
#[test]
fn a2_literal_order_matters() {
    let cert = honest_cert();
    let mut other = tiny_clauses();
    other[0] = vec![2, 1, -3]; // same clause, permuted
    let r = verify_parts(other, 1, &cert);
    println!("A2 permuted literals: {}", if r.is_ok() { "ACCEPTED" } else { "REJECTED" });
}

/// A3: tampering with the certificate's id_end claim must be rejected.
#[test]
fn a3_id_end_tampering_rejected() {
    for bad in [12u32, 14, 100] {
        let mut cert = honest_cert();
        cert.id_end = bad;
        let r = std::panic::catch_unwind(|| verify_parts(tiny_clauses(), 1, &cert));
        match r {
            Ok(Ok(_)) => panic!("SOUNDNESS: id_end={bad} accepted"),
            Ok(Err(e)) => println!("A3 id_end={bad}: rejected ({e:?})"),
            Err(_) => println!("A3 id_end={bad}: PANICKED (should be a clean Err)"),
        }
    }
}

/// A4: a certificate with forged degree_bits. Must be rejected, ideally
/// without panicking (a panic on attacker input is a verifier DoS).
#[test]
fn a4_forged_degree_bits() {
    let base = honest_cert();
    for inst in 0..5 {
        for delta in [-1i32, 1] {
            let mut cert = honest_cert();
            let d = base.batch_proof.degree_bits[inst] as i32 + delta;
            if d < 0 {
                continue;
            }
            cert.batch_proof.degree_bits[inst] = d as usize;
            let r = std::panic::catch_unwind(|| verify_parts(tiny_clauses(), 1, &cert));
            match r {
                Ok(Ok(_)) => panic!("SOUNDNESS: instance {inst} degree {d} accepted"),
                Ok(Err(_)) => println!("A4 inst={inst} db={d}: clean Err"),
                Err(_) => println!("A4 inst={inst} db={d}: PANICKED"),
            }
        }
    }
}
