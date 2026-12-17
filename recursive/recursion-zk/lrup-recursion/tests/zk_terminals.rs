//! LogUp terminals under the fork's salted hiding config (`goldilocks_d3_w12_zk`), through the
//! vendored p3-batch-stark that this crate patches in.
//!
//! Plonky3 0.9.0-rc.2 publishes each AIR's LogUp terminal unmasked (Plonky3 issue #2590). The
//! vendored p3-batch-stark backports the masking of PR #2591 for hiding configurations only
//! (lrup/vendor/p3-batch-stark/FORK.md), so these hiding proofs carry masked terminals while every
//! non-hiding proof (the inner proofs and recursion layers, golden vectors and fixtures) stays
//! byte-identical to rc.2.
//!
//! - `circuit_proofs_verify_with_masked_terminals`: a small circuit proved by the fork's
//!   `BatchStarkProver` under the hiding config (every circuit table is on the global witness
//!   bus) verifies natively, its terminals still sum to zero, and a terminal pair shifted by
//!   `(+delta, -delta)` is rejected.
//! - `terminals_are_not_the_unmasked_bus_sums`: a two-AIR batch proved directly under the hiding
//!   config: the published terminal is not the LogUp sum a verifier recomputes from the true
//!   witness under the transcript's `(alpha, beta)`.

use lrup_recursion::config::{EF, F};
use p3_air::{Air, AirBuilder, BaseAir, PermutationAirBuilder, WindowAccess};
use p3_batch_stark::config::Commitment;
use p3_batch_stark::{
    BatchProof, BatchShape, BatchVerifierTranscript, ProverData, StarkGenericConfig, StarkInstance,
    prove_batch, verify_batch,
};
use p3_circuit::CircuitBuilder;
use p3_circuit_prover::config::{
    GoldilocksD3W12ZkConfig, GoldilocksD3W12ZkParams, goldilocks_d3_w12_zk,
};
use p3_circuit_prover::{BatchStarkProver, ConstraintProfile, TablePacking};
use p3_field::PrimeCharacteristicRing;
use p3_lookup::{Count, InteractionBuilder, LogUpGadget, Lookup, LookupProtocol};
use p3_matrix::dense::RowMajorMatrix;
use rand::rngs::SysRng;

type ZkConfig = GoldilocksD3W12ZkConfig;

fn zk_config() -> ZkConfig {
    goldilocks_d3_w12_zk(GoldilocksD3W12ZkParams::test(), &mut SysRng)
        .expect("the hiding config builds")
}

fn terminals(proof: &BatchProof<ZkConfig>) -> Vec<EF> {
    proof
        .lookup_terminals
        .iter()
        .flatten()
        .map(|t| t.0)
        .collect()
}

#[test]
fn circuit_proofs_verify_with_masked_terminals() {
    // x * x == 49 with x private: two valid witnesses, 7 and -7.
    let mut builder = CircuitBuilder::<F>::new();
    let x = builder.alloc_private_input("x");
    let square = builder.mul(x, x);
    let expected = builder.define_const(F::from_u64(49));
    builder.connect(square, expected);
    let circuit = builder.build().unwrap();

    let params = GoldilocksD3W12ZkParams::test();
    let packing = params
        .pad_table_packing(TablePacking::new(2, 4))
        .expect("the hiding budget fits");
    let prepared = BatchStarkProver::new(zk_config())
        .with_table_packing(packing)
        .prepare_circuit::<F, 1>(&circuit, &[], &[], ConstraintProfile::Standard)
        .unwrap();
    let verifier = prepared.verifier();

    for witness in [F::from_u64(7), -F::from_u64(7)] {
        let mut runner = circuit.runner();
        runner.set_private_inputs(&[witness]).unwrap();
        let traces = runner.run().unwrap();

        let proof = prepared.prove(&traces).unwrap();
        verifier.verify(&proof, &[]).unwrap();
        let t = terminals(&proof.proof);
        assert!(t.len() >= 2, "the circuit tables share the witness bus");
        assert_eq!(t.iter().copied().sum::<EF>(), EF::ZERO);

        // Moving an offset between two tables keeps the sum at zero, but each terminal is bound
        // to its own committed accumulator: rejected.
        let mut shifted = prepared.prove(&traces).unwrap();
        let delta = EF::from_u64(0xdead_beef);
        let mut present = shifted.proof.lookup_terminals.iter_mut().flatten().take(2);
        present.next().unwrap().0 += delta;
        present.next().unwrap().0 -= delta;
        assert_eq!(
            terminals(&shifted.proof).iter().copied().sum::<EF>(),
            EF::ZERO
        );
        assert!(verifier.verify(&shifted, &[]).is_err());
    }
}

// Two AIRs on the global bus `byte`: the sender looks up one secret byte on its first row, the
// table lists every byte with multiplicity one on the secret.
#[derive(Clone, Copy, Debug)]
enum ByteBusAir {
    Sender,
    Table,
}

impl<Fl> BaseAir<Fl> for ByteBusAir {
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

const HEIGHT: usize = 256;

fn sender_trace(secret: u8) -> RowMajorMatrix<F> {
    let mut values = F::zero_vec(HEIGHT * 2);
    values[0] = F::from_u8(secret);
    values[1] = F::ONE;
    RowMajorMatrix::new(values, 2)
}

fn table_trace(secret: u8) -> RowMajorMatrix<F> {
    let mut values = F::zero_vec(HEIGHT * 2);
    for row in 0..HEIGHT {
        values[2 * row] = F::from_usize(row);
    }
    values[2 * usize::from(secret) + 1] = F::ONE;
    RowMajorMatrix::new(values, 2)
}

#[test]
fn terminals_are_not_the_unmasked_bus_sums() {
    let config = zk_config();
    let airs = [ByteBusAir::Sender, ByteBusAir::Table];
    let degree_bits = HEIGHT.trailing_zeros() as usize + config.is_zk();
    let prover_data =
        ProverData::<ZkConfig>::from_airs_and_degrees(&config, &airs, &[degree_bits; 2]).unwrap();
    let common = &prover_data.common;
    let public_values: Vec<Vec<F>> = vec![vec![], vec![]];
    let all_lookups: Vec<&[Lookup<F>]> = common.lookups.iter().map(|l| &**l).collect();

    for secret in [0x00, 0x5a, 0xff] {
        let (sender, table) = (sender_trace(secret), table_trace(secret));
        let traces = [&sender, &table];
        let instances = StarkInstance::new_multiple(&airs, &traces, &public_values);
        let proof = prove_batch(&config, &instances, &prover_data).unwrap();
        verify_batch(&config, &airs, &proof, &public_values, common).unwrap();
        let published = terminals(&proof);
        assert_eq!(published[0] + published[1], EF::ZERO);

        // Replay the public transcript to the lookup challenges, as any verifier can.
        let shape = BatchShape {
            trace_widths: vec![2, 2],
            public_value_counts: vec![0, 0],
            preprocessed_widths: vec![0, 0],
            has_preprocessed_commitment: false,
            num_lookup_instances: 2,
            lookup_pow_bits: config.lookup_proof_of_work_bits(),
            has_randomization_commitment: true,
            ood_pow_bits: config.ood_proof_of_work_bits(),
        };
        let mut challenger = config.initialise_challenger();
        let mut transcript = BatchVerifierTranscript::<
            <ZkConfig as StarkGenericConfig>::Challenger,
            F,
            EF,
            Commitment<ZkConfig>,
        >::new(&mut challenger, shape);
        transcript.instance_bindings(&proof.degree_bits);
        transcript.main_phase(proof.commitments.main.clone(), &public_values);
        transcript.preprocessed_phase(None);
        let challenges = transcript
            .lookup_phase(&all_lookups, &LogUpGadget::new(), proof.lookup_pow_witness)
            .unwrap();
        transcript.abort();

        // No candidate byte's unmasked LogUp sum is the published terminal (rc.2 matched exactly
        // the secret).
        let matches: Vec<u8> = (0..=u8::MAX)
            .filter(|&candidate| {
                let (_, sum) = LogUpGadget::new().generate_permutation::<F, EF>(
                    &sender_trace(candidate),
                    &None,
                    &[],
                    all_lookups[0],
                    &challenges[0],
                );
                sum.unwrap().0 == published[0]
            })
            .collect();
        assert!(
            matches.is_empty(),
            "secret {secret:#04x}: matches {matches:?}"
        );
    }
}
