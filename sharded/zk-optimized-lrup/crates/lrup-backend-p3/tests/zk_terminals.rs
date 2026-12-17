//! LogUp terminal masking under `--zk` (vendored fork
//! `terminal_mask.rs`).
//!
//! Each table's published terminal is `bus_sum_i + gamma * d_i`, with secret
//! offsets `d_i` (summing to zero) in the last three main columns and `gamma`
//! the third lookup challenge. These tests check that the terminals still
//! balance, are re-randomized per proof, are not the bus sums an observer can
//! recompute from the public transcript, follow exactly that formula, and
//! that the offsets are bound by the main commitment.
//!
//! Each ZK proof of TINY takes ~5.5 GB; run with `--test-threads=2`.

use lrup_backend_p3::test_hooks::{
    TERMINAL_MASK_WIDTH, ZkConfig, ZkProofAir, make_zk_verifier_config, prove_zk_batch, zk_batch,
};
use lrup_backend_p3::{Challenge, ZkCertificate, ZkProveVerifyError, prove_parts_zk, verify_zk};
use lrup_core::{Proof, parse_lrup};
use lrup_trace::generate;
use p3_air::BaseAir;
use p3_batch_stark::{
    BatchLogUp, BatchTranscript, BatchVerificationError, CommonData, StarkGenericConfig,
    shard_binding,
};
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing};
use p3_lookup::logup::LogUpGadget;
use p3_lookup::{LookupError, LookupProtocol};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;

type Val = p3_goldilocks::Goldilocks;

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

const NAMES: [&str; 5] = ["input", "derived", "hint", "conflict", "range"];
const HINT: usize = 2;
const CONFLICT: usize = 3;

fn tiny() -> Proof {
    parse_lrup(TINY)
}

fn clauses(proof: &Proof) -> Vec<Vec<i32>> {
    proof.inputs.iter().map(|c| c.lits.clone()).collect()
}

/// The production ZK prover (OS-random offsets), round-tripped through bytes.
fn prove_tiny_zk() -> ZkCertificate {
    let proof = tiny();
    let (cert, _, _) = prove_parts_zk(clauses(&proof), &generate(&proof), 13);
    ZkCertificate::from_bytes(&cert.to_bytes()).expect("round-trip failed")
}

fn verify(cert: &ZkCertificate) -> Result<(), ZkProveVerifyError> {
    verify_zk(&cert.formula, cert).map(|_| ())
}

fn terminals(cert: &ZkCertificate) -> Vec<Challenge> {
    cert.batch_proof
        .lookup_terminals
        .iter()
        .map(|t| t.expect("every lrup table has lookups").0)
        .collect()
}

/// Deterministic, nonzero, distinct offsets summing to zero.
fn fixed_offsets() -> [Challenge; 5] {
    let mut d: Vec<Challenge> = (1..5u32)
        .map(|k| {
            Challenge::from_basis_coefficients_fn(|j| {
                Val::from_u64(0x9e37_79b9_7f4a_7c15u64.wrapping_mul(u64::from(k) * 3 + j as u64))
            })
        })
        .collect();
    let sum: Challenge = d.iter().copied().sum();
    d.push(-sum);
    d.try_into().unwrap()
}

/// The honest ZK batch of TINY for `offsets`.
fn tiny_batch(
    offsets: &[Challenge; 5],
) -> (Vec<ZkProofAir>, Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>) {
    let proof = tiny();
    zk_batch(&clauses(&proof), &generate(&proof), 13, offsets)
}

/// What anyone can recompute from the certificate: replay the public
/// transcript up to the lookup challenges, then evaluate each table's true
/// bus sum (the unmasked LogUp terminal) on the honest trace. Returns
/// `(bus sums, gamma)`.
fn unmasked_bus_sums(cert: &ZkCertificate) -> (Vec<Challenge>, Challenge) {
    let (airs, traces, pvs) = tiny_batch(&[Challenge::ZERO; 5]);
    let config = make_zk_verifier_config();
    // T_input's preprocessed root is the statement com_F.
    let common = CommonData::from_airs_and_degrees_committed(
        &config,
        &airs,
        &cert.batch_proof.degree_bits,
        cert.formula.cap(),
    );
    let binding = shard_binding(&config, &airs, &cert.batch_proof, &pvs, &common)
        .expect("honest certificate has a valid shape");

    // The verifier's transcript order (fork `ShardBinding::observe`).
    let mut transcript = BatchTranscript::<ZkConfig>::new(config.initialise_challenger());
    transcript.observe_instance_count(binding.instances.len());
    for inst in &binding.instances {
        transcript.observe_instance_binding(
            inst.log_ext_degree,
            inst.log_degree,
            inst.width,
            inst.num_quotient_chunks,
        );
    }
    transcript.observe_main(&binding.main_commitment, &binding.public_values);
    transcript.observe_preprocessed_commitment(
        &binding.preprocessed_widths,
        binding.preprocessed_commitment.as_ref(),
    );
    let challenges = transcript.sample_perm_challenges(&common.lookups, &BatchLogUp::new(true));

    let mut gamma = None;
    let sums = (0..5)
        .map(|i| {
            let lookups = &common.lookups[i];
            let n = 2 * lookups.len();
            assert_eq!(challenges[i].len(), n + 1, "{}: (alpha, beta) per lookup, then gamma", NAMES[i]);
            let g = challenges[i][n];
            assert!(gamma.is_none_or(|g0| g0 == g), "gamma is shared by every table");
            gamma = Some(g);
            let (_, bus) = LogUpGadget::new().generate_permutation::<ZkConfig>(
                &traces[i],
                &BaseAir::<Val>::preprocessed_trace(&airs[i]),
                &pvs[i],
                lookups,
                &challenges[i][..n],
            );
            bus.expect("table has lookups").0
        })
        .collect();
    (sums, gamma.unwrap())
}

/// (i) The published terminals still sum to zero, and moving `delta` from one
/// table to another (sum preserved) is rejected: each terminal is bound to
/// its own table's accumulator by the last-row constraint, and absorbed into
/// the transcript before the constraint-folding challenge, so the forgery
/// already fails at the first transcript-derived check (in practice the FRI
/// query proof-of-work).
#[test]
fn zk_terminals_sum_to_zero_and_a_shift_is_rejected() {
    let cert = prove_tiny_zk();
    verify(&cert).expect("honest ZK certificate must verify");
    let t = terminals(&cert);
    assert_eq!(t.iter().copied().sum::<Challenge>(), Challenge::ZERO);

    let delta = Challenge::from_u32(0x1234_5678) + Challenge::GENERATOR;
    let mut forged = ZkCertificate::from_bytes(&cert.to_bytes()).unwrap();
    forged.batch_proof.lookup_terminals[HINT].as_mut().unwrap().0 += delta;
    forged.batch_proof.lookup_terminals[CONFLICT].as_mut().unwrap().0 -= delta;
    assert_eq!(terminals(&forged).iter().copied().sum::<Challenge>(), Challenge::ZERO);
    let err = verify(&forged).expect_err("shifted terminals must be rejected");
    assert!(
        !matches!(err, BatchVerificationError::Lookup(LookupError::TerminalSumNonZero)),
        "the forgery keeps the sum zero, so the rejection must come from elsewhere: {err:?}"
    );
}

/// (ii) Two proofs of the same instance publish different terminals: the
/// offsets are fresh per proof.
#[test]
fn zk_terminals_differ_between_proofs() {
    let a = terminals(&prove_tiny_zk());
    let b = terminals(&prove_tiny_zk());
    for i in 0..5 {
        assert_ne!(a[i], b[i], "{}: same terminal in two ZK proofs", NAMES[i]);
    }
}

/// (iii) No published terminal is the bus sum an observer recomputes from the
/// public transcript and the (here: known) witness.
#[test]
fn zk_terminals_are_not_the_unmasked_bus_sums() {
    let cert = prove_tiny_zk();
    let (bus, gamma) = unmasked_bus_sums(&cert);
    assert_eq!(bus.iter().copied().sum::<Challenge>(), Challenge::ZERO, "honest buses balance");
    assert!(!gamma.is_zero());
    let t = terminals(&cert);
    for i in 0..5 {
        assert_ne!(t[i], bus[i], "{}: published terminal is the unmasked bus sum", NAMES[i]);
    }
    // The differences are gamma times offsets that cancel.
    let d: Vec<Challenge> = (0..5).map(|i| (t[i] - bus[i]) * gamma.inverse()).collect();
    assert_eq!(d.iter().copied().sum::<Challenge>(), Challenge::ZERO);
}

/// (iii, exact) With chosen offsets, each terminal is exactly
/// `bus_sum + gamma * d`, and the offsets are where `matrix.rs` put them.
#[test]
fn zk_terminal_is_bus_sum_plus_gamma_times_offset() {
    let offsets = fixed_offsets();
    let (airs, traces, pvs) = tiny_batch(&offsets);
    for (i, trace) in traces.iter().enumerate() {
        assert_eq!(trace.width(), BaseAir::<Val>::width(&airs[i]));
        assert_eq!(trace.width(), BaseAir::<Val>::width(&airs[i].inner) + TERMINAL_MASK_WIDTH);
        assert_eq!(p3_batch_stark::read_offset::<Val, Challenge>(trace), offsets[i]);
    }
    let cert = ZkCertificate::from_bytes(&prove_zk_batch(&airs, &traces, &pvs, 13).0.to_bytes()).unwrap();
    verify(&cert).expect("chosen-offset ZK certificate must verify");
    let (bus, gamma) = unmasked_bus_sums(&cert);
    let t = terminals(&cert);
    for i in 0..5 {
        assert_eq!(t[i], bus[i] + gamma * offsets[i], "{}", NAMES[i]);
    }
}

/// (iv) The offsets are bound by the main commitment: a certificate whose
/// T_hint mask (row 0, the row the constraints read) no longer cancels the
/// other tables' is rejected.
#[test]
fn zk_tampered_mask_column_is_rejected() {
    let offsets = fixed_offsets();
    let (airs, mut traces, pvs) = tiny_batch(&offsets);
    let hint = &mut traces[HINT];
    let col = hint.width() - TERMINAL_MASK_WIDTH;
    hint.values[col] += Val::ONE;
    assert_ne!(p3_batch_stark::read_offset::<Val, Challenge>(hint), offsets[HINT]);

    let (cert, _) = prove_zk_batch(&airs, &traces, &pvs, 13);
    let err = verify(&cert).expect_err("tampered mask must be rejected");
    assert!(
        matches!(err, BatchVerificationError::Lookup(LookupError::TerminalSumNonZero)),
        "{err:?}"
    );
}
