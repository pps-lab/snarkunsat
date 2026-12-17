//! Shared prove-then-verify harness for the integration tests.
//!
//! These wrappers compose the library's split `prove_parts`/`verify_parts`
//! API, round-tripping through the serialized certificate so tests cover the
//! exact bytes the CLI writes and reads. Not part of the library surface:
//! production callers go through `prove`/`verify`.

// Each test binary compiles this module separately and uses a subset of it.
#![allow(dead_code)]

use lrup_backend_p3::{Certificate, ProveVerifyError, prove_parts, verify_parts};
use lrup_core::Proof;
use lrup_trace::{Trace, generate};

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
    let (cert, _prove_time) = prove_parts(clauses.clone(), input_id_start, trace, id_start, id_end);
    let cert = Certificate::from_bytes(&cert.to_bytes()).expect("certificate round-trip failed");
    verify_parts(clauses, input_id_start, &cert).map(|_| ())
}
