//! Shared prove-then-verify harness for the integration tests.
//!
//! These wrappers compose the library's split `prove_parts`/`verify_parts`
//! API, round-tripping through the serialized certificate so tests cover the
//! exact bytes the CLI writes and reads. Not part of the library surface:
//! production callers go through `prove`/`verify`.

// Each test binary compiles this module separately and uses a subset of it.
#![allow(dead_code)]

use std::fmt::Debug;
use std::panic::{AssertUnwindSafe, catch_unwind};

use lrup_backend_p3::{Certificate, ProveVerifyError, prove_parts, verify_parts};
use lrup_core::Proof;
use lrup_trace::{Trace, generate};

/// The forgery gate: `prove` builds a certificate from a forged trace (or
/// tampers with an honest one) and `verify` must return `Err`.
///
/// In a release build (`!cfg!(debug_assertions)`) proving must succeed and
/// the verifier must reject: a panic on either side fails the test, so every
/// forgery is shown to be caught by the verifier itself. Returns the
/// verifier's error so callers can pin the variant.
///
/// In a debug build the vendored prover runs `check_constraints` /
/// `check_lookups` before committing and panics on a trace that breaks the
/// AIR, so most forgeries never reach the verifier. That prover panic is
/// accepted here as a rejection (returning `None`), but it says nothing about
/// the verifier: the soundness gate is `cargo test --workspace --release
/// --locked`. A verifier panic fails the test in both builds.
pub fn expect_verifier_reject<C, E: Debug>(
    name: &str,
    prove: impl FnOnce() -> C,
    verify: impl FnOnce(C) -> Result<(), E>,
) -> Option<E> {
    let cert = match catch_unwind(AssertUnwindSafe(prove)) {
        Ok(cert) => cert,
        Err(_) if cfg!(debug_assertions) => {
            eprintln!("{name}: rejected by the debug-build prover checks (verifier not reached)");
            return None;
        }
        Err(_) => panic!("{name}: proving panicked in a release build; the verifier was never run"),
    };
    match verify(cert) {
        Ok(()) => panic!("{name}: forgery ACCEPTED by the verifier: soundness hole"),
        Err(e) => {
            eprintln!("{name}: rejected by the verifier: {e:?}");
            Some(e)
        }
    }
}

/// A certificate together with the statement parts the verifier needs.
pub struct Proved {
    pub clauses: Vec<Vec<i32>>,
    pub input_id_start: usize,
    pub cert: Certificate,
}

/// Prove `trace` (honest or mutated) for `proof`'s statement, round-tripping
/// the certificate through its bytes.
pub fn prove_mutated(proof: &Proof, mutate: impl FnOnce(&mut Trace)) -> Proved {
    let mut trace = generate(proof);
    mutate(&mut trace);
    let clauses = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    let input_id_start = proof.inputs[0].id as usize;
    let id_start = proof.lrup_lines[0].id;
    let id_end = proof.lrup_lines.last().unwrap().id;
    prove_trace_parts(clauses, input_id_start, &trace, id_start, id_end)
}

/// Prove over raw parts, round-tripping the certificate through its bytes.
/// `id_start`/`id_end` feed the prover only.
pub fn prove_trace_parts(
    clauses: Vec<Vec<i32>>,
    input_id_start: usize,
    trace: &Trace,
    id_start: u32,
    id_end: u32,
) -> Proved {
    let (cert, _prove_time) = prove_parts(clauses.clone(), input_id_start, trace, id_start, id_end);
    let cert = Certificate::from_bytes(&cert.to_bytes()).expect("certificate round-trip failed");
    Proved { clauses, input_id_start, cert }
}

/// Verify a [`Proved`] certificate; the verifier derives its own `id_start`
/// from the clause list.
pub fn verify_proved(p: Proved) -> Result<(), ProveVerifyError> {
    verify_parts(p.clauses, p.input_id_start, &p.cert).map(|_| ())
}

/// Prove an honest proof end-to-end through the split path (the verifier
/// reconstructs its common data independently).
pub fn prove_and_verify(proof: &Proof) -> Result<(), ProveVerifyError> {
    prove_and_verify_trace(proof, &generate(proof))
}

/// Prove-and-verify with a caller-controlled mutation applied to the honest
/// trace first. A mutation that still verifies is an under-constrained AIR.
pub fn prove_and_verify_mutated(
    proof: &Proof,
    mutate: impl FnOnce(&mut Trace),
) -> Result<(), ProveVerifyError> {
    let mut trace = generate(proof);
    mutate(&mut trace);
    prove_and_verify_trace(proof, &trace)
}

fn prove_and_verify_trace(proof: &Proof, trace: &Trace) -> Result<(), ProveVerifyError> {
    let clauses = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    let input_id_start = proof.inputs[0].id as usize;
    let id_start = proof.lrup_lines[0].id;
    let id_end = proof.lrup_lines.last().unwrap().id;
    prove_and_verify_parts(clauses, input_id_start, trace, id_start, id_end)
}

/// Prove-and-verify over raw parts, for fully hand-forged traces that never
/// came from a real proof. `id_start`/`id_end` feed the prover only; the
/// verifier derives its own `id_start` from the clause list.
pub fn prove_and_verify_parts(
    clauses: Vec<Vec<i32>>,
    input_id_start: usize,
    trace: &Trace,
    id_start: u32,
    id_end: u32,
) -> Result<(), ProveVerifyError> {
    verify_proved(prove_trace_parts(clauses, input_id_start, trace, id_start, id_end))
}

/// A synthetic refutation with `k` derived lines (k >= 2), long enough to cut
/// into many shards: inputs `x1`, `-x(i-1) | x(i)` for i = 2..=k, and `-xk`
/// (ids 1..=k+1); line `x(j)` for j = 2..=k by RUP from `x(j-1)` and
/// `-x(j-1) | x(j)`; then the empty clause from `x(k)` and `-x(k)`.
///
/// Returns the LRUP text and the matching DIMACS formula. Derived ids run
/// `k+2 ..= 2k+1`.
pub fn chain(k: u32) -> (String, String) {
    assert!(k >= 2);
    let n = k + 1;
    let mut inputs = vec![vec![1i64]];
    inputs.extend((2..=k).map(|i| vec![-(i as i64 - 1), i as i64]));
    inputs.push(vec![-(k as i64)]);

    let mut lrup = format!("p cnf {k} {n}\n");
    let mut cnf = format!("p cnf {k} {n}\n");
    for (i, c) in inputs.iter().enumerate() {
        let lits: Vec<String> = c.iter().map(|l| l.to_string()).collect();
        lrup.push_str(&format!("{} {} 0\n", i + 1, lits.join(" ")));
        cnf.push_str(&format!("{} 0\n", lits.join(" ")));
    }
    // Line deriving x(j) has id n + j - 1.
    for j in 2..=k {
        let prev_unit = if j == 2 { 1 } else { n + j - 2 };
        lrup.push_str(&format!("{} {j} 0 {prev_unit} {j} 0\n", n + j - 1));
    }
    lrup.push_str(&format!("{} 0 {} {} 0\n", n + k, n + k - 1, k + 1));
    (lrup, cnf)
}
