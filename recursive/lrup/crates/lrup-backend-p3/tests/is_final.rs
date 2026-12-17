//! `is_final` (spec §1, §9): the public that tells D7 whether this proof
//! ends at the terminal ⊥ (T_derived stops one id early) or is a non-final
//! shard (T_derived covers `id_end` itself).
//!
//! A refutation prefix — every line but the terminal ⊥ — is a self-contained
//! non-final statement: its COPY/MEM/RANGE traffic balances on its own, so
//! it proves standalone, without cross-shard challenge sharing.
//!
//! Rejection goes through `common::expect_verifier_reject`, as in
//! `soundness.rs`: in release the verifier must return `Err`; in debug the
//! prover's constraint checks may panic first, which is accepted there.

mod common;

use common::expect_verifier_reject;
use lrup_backend_p3::{Certificate, ProveVerifyError, prove_shard_parts, verify_shard_parts};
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

fn tiny() -> Proof {
    parse_lrup(TINY)
}

/// TINY without its terminal ⊥: lines 9..=12, all non-empty clauses.
fn tiny_prefix() -> Proof {
    let mut p = tiny();
    p.lrup_lines.pop();
    p
}

/// Prove with `prove_is_final`, round-tripping the serialized certificate.
fn prove(proof: &Proof, prove_is_final: bool) -> Certificate {
    let clauses: Vec<Vec<i32>> = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    let input_id_start = proof.inputs[0].id as usize;
    let id_start = proof.lrup_lines[0].id;
    let id_end = proof.lrup_lines.last().unwrap().id;
    let trace = generate(proof);

    let (cert, _) =
        prove_shard_parts(clauses, input_id_start, &trace, id_start, id_end, prove_is_final);
    Certificate::from_bytes(&cert.to_bytes()).expect("certificate round-trip failed")
}

/// Verify `cert` against `proof`'s formula with `verify_is_final`.
fn verify(proof: &Proof, cert: &Certificate, verify_is_final: bool) -> Result<(), ProveVerifyError> {
    let clauses: Vec<Vec<i32>> = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    let input_id_start = proof.inputs[0].id as usize;
    verify_shard_parts(clauses, input_id_start, cert, verify_is_final).map(|_| ())
}

fn prove_and_verify(
    proof: &Proof,
    prove_is_final: bool,
    verify_is_final: bool,
) -> Result<(), ProveVerifyError> {
    verify(proof, &prove(proof, prove_is_final), verify_is_final)
}

/// Prove with `prove_is_final`, verify with `verify_is_final`: must be
/// rejected (`is_final` is binding).
fn expect_reject(name: &str, proof: &Proof, prove_is_final: bool, verify_is_final: bool) {
    expect_verifier_reject(
        name,
        || prove(proof, prove_is_final),
        |cert| verify(proof, &cert, verify_is_final),
    );
}

/// Positive control: the prefix proves as a non-final shard. Its T_derived
/// has 6 real rows padded to 8, so the pad fill `id_end - is_final + 1`
/// (here 13, the next shard's id_start) is exercised.
#[test]
fn prefix_proves_as_non_final() {
    let p = tiny_prefix();
    assert_eq!(generate(&p).derived_rows.len(), 6);
    prove_and_verify(&p, false, false).expect("non-final prefix should verify");
}

/// The verifier, not the certificate, supplies `is_final`: a non-final
/// certificate must not pass as a complete refutation.
#[test]
fn non_final_cert_rejected_as_final() {
    expect_reject("prefix cert verified as final", &tiny_prefix(), false, true);
}

/// A prefix cannot claim to end at ⊥: D7 would need T_derived to stop at
/// id 11, but line 12 has clause literals.
#[test]
fn prefix_claiming_final_rejected() {
    expect_reject("prefix proved as final", &tiny_prefix(), true, true);
}

/// A complete refutation proved as non-final: D7 would need T_derived to
/// reach id 13, but ⊥ has no clause literals.
#[test]
fn full_proof_claiming_non_final_rejected() {
    expect_reject("full proof proved as non-final", &tiny(), false, false);
}

/// A complete refutation proves and verifies as final through the `is_final` entry points.
#[test]
fn full_proof_proves_as_final() {
    prove_and_verify(&tiny(), true, true).expect("final proof should verify");
}
