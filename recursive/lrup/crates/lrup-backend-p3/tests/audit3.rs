//! Completeness probes of lrup-trace/src/generate.rs.
//!
//! These are valid LRUP refutations of genuinely UNSAT formulas. If prove ->
//! verify fails (or panics), the prover silently emits a bad certificate.

use lrup_backend_p3::{prove, verify};
use lrup_core::{parse_dimacs, parse_lrup};

fn roundtrip(name: &str, lrup: &str, cnf: &str) {
    let r = std::panic::catch_unwind(|| {
        let proof = parse_lrup(lrup);
        let (cert, _) = prove(&proof);
        let input = parse_dimacs(cnf, cert.id_end);
        verify(&input, &cert).map(|_| ())
    });
    match r {
        Ok(Ok(())) => println!("{name}: VERIFIED"),
        Ok(Err(e)) => println!("{name}: PROVER EMITTED AN UNVERIFIABLE CERTIFICATE -> {e:?}"),
        Err(_) => println!("{name}: PANICKED during prove/verify"),
    }
}

/// B1: baseline — every line has >= 2 hints.
#[test]
fn b1_baseline() {
    roundtrip(
        "B1 baseline",
        "p cnf 2 3\n1 1 2 0\n2 -1 0\n3 -2 0\n4 1 0 3 1 0\n5 0 2 4 0\n",
        "p cnf 2 3\n1 2 0\n-1 0\n-2 0\n",
    );
}

/// B2: line 4 has a SINGLE hint — the assumption ~C falsifies clause 1
/// outright, with no unit propagation. A legal RUP step.
#[test]
fn b2_single_hint_line() {
    roundtrip(
        "B2 single-hint line",
        "p cnf 3 3\n1 1 2 0\n2 -1 0\n3 -2 0\n4 1 2 3 0 1 0\n5 0 2 3 1 0\n",
        "p cnf 3 3\n1 2 0\n-1 0\n-2 0\n",
    );
}

/// B3: the refutation is a single line — the empty clause follows from the
/// input clauses by unit propagation alone, so there are no derived clauses.
#[test]
fn b3_no_derived_clauses() {
    roundtrip(
        "B3 no derived clauses",
        "p cnf 2 3\n1 1 2 0\n2 -1 0\n3 -2 0\n4 0 2 3 1 0\n",
        "p cnf 2 3\n1 2 0\n-1 0\n-2 0\n",
    );
}
