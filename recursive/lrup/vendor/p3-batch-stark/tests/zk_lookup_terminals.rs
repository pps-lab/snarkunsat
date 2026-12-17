//! Fork tests: LogUp terminal masking under a hiding PCS (backport of Plonky3 PR #2591,
//! fixing issue #2590, restricted to hiding configurations).

#[path = "common/config.rs"]
#[allow(dead_code)]
mod config;

use config::{Challenge, MyConfig, MyHidingConfig, Val, make_config, make_config_zk};
use p3_air::{Air, AirBuilder, BaseAir, PermutationAirBuilder, WindowAccess};
use p3_batch_stark::config::Commitment;
use p3_batch_stark::{
    BatchProof, BatchShape, BatchVerificationError, BatchVerifierTranscript, ProverData,
    StarkGenericConfig, StarkInstance, prove_batch, verify_batch,
};
use p3_field::PrimeCharacteristicRing;
use p3_lookup::{Count, InteractionBuilder, LogUpGadget, Lookup, LookupProtocol};
use p3_matrix::dense::RowMajorMatrix;

const LOG_HEIGHT: usize = 8;
const HEIGHT: usize = 1 << LOG_HEIGHT;

/// Non-hiding proof of `byte_bus_statement(0x5a)` under `make_config(1)`, written by the
/// unmodified rc.2 crate (before the masking backport). Regenerate only from pristine rc.2:
/// `cargo test --release --test zk_lookup_terminals -- --ignored`.
const NON_HIDING_FIXTURE: &str = "tests/fixtures/zk_lookup_terminals_non_hiding_rc2.postcard";

// Two AIRs sharing the global bus `byte` (upstream's test AIR from PR #2591).
//
//     Sender  columns [x, g]  sends (x) counted by g, with g boolean
//     Table   columns [v, m]  provides (v) counted by -m
#[derive(Clone, Copy, Debug)]
enum ByteBusAir {
    Sender,
    Table,
}

impl<F> BaseAir<F> for ByteBusAir {
    fn width(&self) -> usize {
        2
    }

    fn main_next_row_columns(&self) -> Vec<usize> {
        vec![]
    }
}

impl<AB> Air<AB> for ByteBusAir
where
    AB: AirBuilder + PermutationAirBuilder + InteractionBuilder,
{
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.current_slice();
        let (value, count) = (local[0], local[1]);
        match self {
            Self::Sender => {
                builder.assert_bool(count);
                builder.push_interaction("byte", [value.into()], Count::bounded(count.into(), 1));
            }
            Self::Table => {
                let count: AB::Expr = count.into();
                builder.push_interaction("byte", [value.into()], Count::provided(-count));
            }
        }
    }
}

/// The sender looks up one secret byte on its first row; every other row is padding.
fn sender_trace(secret: u8) -> RowMajorMatrix<Val> {
    let mut values = Val::zero_vec(HEIGHT * 2);
    values[0] = Val::from_u8(secret);
    values[1] = Val::ONE;
    RowMajorMatrix::new(values, 2)
}

/// The table lists every byte once, with multiplicity one on the secret.
fn table_trace(secret: u8) -> RowMajorMatrix<Val> {
    let mut values = Val::zero_vec(HEIGHT * 2);
    for row in 0..HEIGHT {
        values[2 * row] = Val::from_usize(row);
    }
    values[2 * usize::from(secret) + 1] = Val::ONE;
    RowMajorMatrix::new(values, 2)
}

const AIRS: [ByteBusAir; 2] = [ByteBusAir::Sender, ByteBusAir::Table];

fn no_public_values() -> Vec<Vec<Val>> {
    vec![vec![], vec![]]
}

fn prove_non_hiding(secret: u8) -> (BatchProof<MyConfig>, ProverData<MyConfig>, MyConfig) {
    let config = make_config(1);
    let prover_data =
        ProverData::<MyConfig>::from_airs_and_degrees(&config, &AIRS, &[LOG_HEIGHT, LOG_HEIGHT])
            .unwrap();
    let sender = sender_trace(secret);
    let table = table_trace(secret);
    let traces = [&sender, &table];
    let public_values = no_public_values();
    let instances = StarkInstance::new_multiple(&AIRS, &traces, &public_values);
    let proof = prove_batch(&config, &instances, &prover_data).unwrap();
    (proof, prover_data, config)
}

#[test]
#[ignore]
fn generate_non_hiding_fixture() {
    let (proof, _, _) = prove_non_hiding(0x5a);
    let bytes = postcard::to_allocvec(&proof).unwrap();
    std::fs::write(NON_HIDING_FIXTURE, bytes).unwrap();
}

#[test]
fn non_hiding_proofs_are_byte_identical_to_rc2() {
    // Fixture state: a proof written by the unmodified rc.2 crate.
    //
    // Invariant: without a hiding PCS the masking is off, so the prover reproduces it bit for bit
    // (same transcript, same constraints, same terminals), and it still verifies.
    let expected = std::fs::read(NON_HIDING_FIXTURE).expect("missing fixture");
    let (proof, prover_data, config) = prove_non_hiding(0x5a);
    assert_eq!(postcard::to_allocvec(&proof).unwrap(), expected);
    verify_batch(
        &config,
        &AIRS,
        &proof,
        &no_public_values(),
        &prover_data.common,
    )
    .unwrap();

    let decoded: BatchProof<MyConfig> = postcard::from_bytes(&expected).unwrap();
    verify_batch(
        &config,
        &AIRS,
        &decoded,
        &no_public_values(),
        &prover_data.common,
    )
    .unwrap();
}

// ---------------------------------------------------------------------------------------------
// Hiding PCS: the terminals are masked.
// ---------------------------------------------------------------------------------------------

struct Hiding {
    config: MyHidingConfig,
    prover_data: ProverData<MyHidingConfig>,
}

impl Hiding {
    fn new() -> Self {
        let config = make_config_zk(1);
        let degree_bits = LOG_HEIGHT + config.is_zk();
        let prover_data = ProverData::<MyHidingConfig>::from_airs_and_degrees(
            &config,
            &AIRS,
            &[degree_bits, degree_bits],
        )
        .unwrap();
        Self {
            config,
            prover_data,
        }
    }

    fn prove(&self, secret: u8) -> BatchProof<MyHidingConfig> {
        let sender = sender_trace(secret);
        let table = table_trace(secret);
        let traces = [&sender, &table];
        let public_values = no_public_values();
        let instances = StarkInstance::new_multiple(&AIRS, &traces, &public_values);
        prove_batch(&self.config, &instances, &self.prover_data).unwrap()
    }

    fn verify(
        &self,
        proof: &BatchProof<MyHidingConfig>,
    ) -> Result<(), BatchVerificationError<p3_batch_stark::PcsError<MyHidingConfig>>> {
        verify_batch(
            &self.config,
            &AIRS,
            proof,
            &no_public_values(),
            &self.prover_data.common,
        )
    }

    /// Replay the public transcript up to the lookup challenges, as any verifier can.
    fn lookup_challenges(&self, proof: &BatchProof<MyHidingConfig>) -> Vec<Vec<Challenge>> {
        let all_lookups = self.lookups();
        let shape = BatchShape {
            trace_widths: vec![2, 2],
            public_value_counts: vec![0, 0],
            preprocessed_widths: vec![0, 0],
            has_preprocessed_commitment: false,
            num_lookup_instances: 2,
            lookup_pow_bits: self.config.lookup_proof_of_work_bits(),
            has_randomization_commitment: true,
            ood_pow_bits: self.config.ood_proof_of_work_bits(),
        };
        assert!(shape.masks_terminals());
        let mut challenger = self.config.initialise_challenger();
        let mut transcript = BatchVerifierTranscript::<
            <MyHidingConfig as StarkGenericConfig>::Challenger,
            Val,
            Challenge,
            Commitment<MyHidingConfig>,
        >::new(&mut challenger, shape);
        transcript.instance_bindings(&proof.degree_bits);
        transcript.main_phase(proof.commitments.main.clone(), &no_public_values());
        transcript.preprocessed_phase(None);
        let challenges = transcript
            .lookup_phase(&all_lookups, &LogUpGadget::new(), proof.lookup_pow_witness)
            .unwrap();
        transcript.abort();
        challenges
    }

    fn lookups(&self) -> Vec<&[Lookup<Val>]> {
        self.prover_data
            .common
            .lookups
            .iter()
            .map(|l| &**l)
            .collect()
    }

    /// The unmasked LogUp sum of the sender's trace for `candidate`, under the proof's pair:
    /// what rc.2 published as the sender's terminal.
    fn unmasked_sender_terminal(
        &self,
        proof: &BatchProof<MyHidingConfig>,
        candidate: u8,
    ) -> Challenge {
        let challenges = self.lookup_challenges(proof);
        let (_, terminal) = LogUpGadget::new().generate_permutation::<Val, Challenge>(
            &sender_trace(candidate),
            &None,
            &[],
            self.lookups()[0],
            &challenges[0],
        );
        terminal.unwrap().0
    }
}

/// `BatchProof` is not `Clone`; copy it through its wire encoding.
fn copy(proof: &BatchProof<MyHidingConfig>) -> BatchProof<MyHidingConfig> {
    postcard::from_bytes(&postcard::to_allocvec(proof).unwrap()).unwrap()
}

fn terminals(proof: &BatchProof<MyHidingConfig>) -> Vec<Challenge> {
    proof
        .lookup_terminals
        .iter()
        .map(|t| t.unwrap().0)
        .collect()
}

/// Every candidate byte whose unmasked LogUp sum equals the sender's published terminal.
///
/// Only the proof, the AIRs, the common data and the configuration are read after proving:
/// everything a verifier holds. (Ported from upstream PR #2591.)
fn candidates_matching_published_terminal(secret: u8) -> Vec<u8> {
    let hiding = Hiding::new();
    let proof = hiding.prove(secret);
    hiding.verify(&proof).unwrap();
    let published = terminals(&proof)[0];
    (0..=u8::MAX)
        .filter(|&candidate| hiding.unmasked_sender_terminal(&proof, candidate) == published)
        .collect()
}

#[test]
fn hiding_terminals_do_not_reveal_a_looked_up_secret() {
    // Fixture state: one secret byte crosses the bus between two AIRs.
    //
    //     published terminal  T_sender
    //     unmasked LogUp sum  1 / (prefix - candidate)   per candidate byte
    //
    // Invariant: under a hiding PCS no candidate's unmasked sum equals the published terminal.
    // An unmasked terminal matches exactly the secret, so a verifier recovers it by enumeration.
    for secret in [0x00, 0x5a, 0xff] {
        let matches = candidates_matching_published_terminal(secret);
        assert!(
            matches.is_empty(),
            "secret {secret:#04x}: the published terminal matches candidates {matches:?}"
        );
    }
}

#[test]
fn hiding_proofs_verify_and_their_terminals_are_fresh_and_balanced() {
    // Same witness, same seeded configuration (so the same PCS randomness): only the
    // accumulator offsets differ between the two runs.
    let hiding = Hiding::new();
    let first = hiding.prove(0x5a);
    let second = hiding.prove(0x5a);
    hiding.verify(&first).unwrap();
    hiding.verify(&second).unwrap();

    let (t1, t2) = (terminals(&first), terminals(&second));
    assert_eq!(t1.len(), 2);
    for t in [&t1, &t2] {
        // Balanced: the cross-AIR sum is still zero.
        assert_eq!(t[0] + t[1], Challenge::ZERO);
        // Masked: an unmasked balanced terminal pair is (bus, -bus) with bus != 0 here, and a
        // masked one is uniform, so zero would only show up with probability 1/|EF|.
        assert_ne!(t[0], Challenge::ZERO);
    }
    assert_ne!(t1, t2, "the terminals must be re-randomized on every proof");

    // And neither is the unmasked bus sum of the true witness.
    for proof in [&first, &second] {
        assert_ne!(
            terminals(proof)[0],
            hiding.unmasked_sender_terminal(proof, 0x5a)
        );
    }
}

#[test]
fn hiding_rejects_a_tampered_terminal() {
    let hiding = Hiding::new();
    let proof = hiding.prove(0x5a);
    hiding.verify(&proof).unwrap();

    // One terminal moved: the cross-AIR sum (and the binding) breaks.
    let mut tampered = copy(&proof);
    let t = tampered.lookup_terminals[0].as_mut().unwrap();
    t.0 += Challenge::ONE;
    assert!(hiding.verify(&tampered).is_err());

    // An offset moved between the AIRs: the sum still balances, but each terminal is bound to
    // its own committed accumulator by the last-row constraint (and to the transcript).
    let mut shifted = copy(&proof);
    let delta = Challenge::from_u32(0xdead);
    shifted.lookup_terminals[0].as_mut().unwrap().0 += delta;
    shifted.lookup_terminals[1].as_mut().unwrap().0 -= delta;
    assert_eq!(
        terminals(&shifted)[0] + terminals(&shifted)[1],
        Challenge::ZERO
    );
    assert!(hiding.verify(&shifted).is_err());

    // The unmasked terminals of the same witness (what rc.2 would publish) are rejected too:
    // they balance, but do not satisfy the masked last-row binding.
    let mut unmasked = proof;
    let bus = hiding.unmasked_sender_terminal(&unmasked, 0x5a);
    unmasked.lookup_terminals[0].as_mut().unwrap().0 = bus;
    unmasked.lookup_terminals[1].as_mut().unwrap().0 = -bus;
    assert!(hiding.verify(&unmasked).is_err());
}
