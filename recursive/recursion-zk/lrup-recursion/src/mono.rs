//! In-circuit verification of a monolithic (standard, non-shard) lrup batch proof, and proving
//! a verifier circuit as a recursion layer. The shard leaf ([`crate::shard`]) replaces the
//! standard transcript with the shared-lookup one.
//!
//! Only the batch proof is verified in-circuit. `lrup_backend_p3::verify` checks more, and a
//! caller of this circuit must still check it (or a later leaf must add it):
//! 1. `check_input_id_end`: the verifier input's `id_end` equals the certificate's claim.
//! 2. `check_id_end`: `id_end < MAX_ID = 2^29` and `id_end >= id_start` (the circuit takes the
//!    public values as inputs and bounds neither).
//! 3. `caps::check_cap_sizes`: exactly one root per commitment, before anything is absorbed.
//!    The circuit allocates its commitment targets from the proof's shape.
//! 4. `check_degree_bits`: the instance count, the PCS height bounds, and the fixed heights of
//!    the preprocessed tables (T_input at its skeleton's height, T_range at 2^RANGE_BITS). The
//!    circuit takes every degree bit from the proof as a constant.
//! 5. The statement itself: `id_start` from the clause list, `is_final = 1`, and the public
//!    values built from them; and the transparent preprocessed commitment recomputed from the
//!    formula (`from_airs_and_degrees`). The circuit receives the public values and the
//!    preprocessed commitment as public inputs; nothing in it ties them to a CNF.

use std::time::{Duration, Instant};

use lrup_backend_p3::LrupProofAir;
use p3_batch_stark::{BatchProof, CommonData};
use p3_circuit::tables::Traces;
use p3_circuit::{Circuit, CircuitBuilder, CircuitError, NonPrimitiveOpId};
use p3_circuit_prover::batch_stark_prover::{
    StatementAirBuilder, StatementPreprocessor, StatementProver,
};
use p3_circuit_prover::{
    BatchStarkProof, BatchStarkProver, CircuitVerifier, ConstraintProfile, PreparedCircuitProver,
    TablePacking,
};
use p3_lookup::logup::LogUpGadget;
use p3_recursion::pcs::{FriQueryPaths, set_fri_mmcs_private_data};
use p3_recursion::{
    BatchOnly, BatchStarkVerifierInputsBuilder, FriRecursionConfig, PcsRecursionBackend,
    Poseidon2Config, VerificationError, replay_batch_stark_transcript, verify_batch_circuit,
};

use crate::config::{
    Commitment, D, D3Config, DIGEST, EF, F, InputProof, OpeningProof, PERM, RATE, WIDTH, backend,
};

/// The verifier circuit of one batch proof, with its packed inputs.
pub struct VerifierCircuit {
    pub circuit: Circuit<EF>,
    pub mmcs_op_ids: Vec<NonPrimitiveOpId>,
    pub public_inputs: Vec<EF>,
    pub private_inputs: Vec<EF>,
}

/// Build the in-circuit verifier of `proof` (a proof of `airs` under `config` with public
/// values `public_values`), and pack its inputs. The circuit's shape (degree bits, opened
/// widths, quotient chunks) is taken from `proof`.
pub fn verifier_circuit(
    config: &D3Config,
    airs: &[LrupProofAir],
    public_values: &[Vec<F>],
    proof: &BatchProof<D3Config>,
    common: &CommonData<D3Config>,
) -> Result<VerifierCircuit, VerificationError> {
    let mut builder = CircuitBuilder::<EF>::new();
    config.prepare_circuit_for_verification(&mut builder)?;
    let counts: Vec<usize> = public_values.iter().map(Vec::len).collect();
    let inputs = BatchStarkVerifierInputsBuilder::<D3Config, Commitment, OpeningProof>::allocate(
        &mut builder,
        proof,
        common,
        &counts,
    )?;
    let mmcs_op_ids = verify_batch_circuit::<
        LrupProofAir,
        D3Config,
        Commitment,
        InputProof,
        OpeningProof,
        LogUpGadget,
        Poseidon2Config,
        WIDTH,
        RATE,
    >(
        config,
        airs,
        &mut builder,
        &inputs.proof_targets,
        &inputs.air_public_targets,
        config.pcs_verifier_params(),
        &inputs.common_data,
        &LogUpGadget,
        PERM,
    )?;
    let circuit = builder.build()?;
    let (public_inputs, private_inputs) = inputs.pack_values(public_values, proof, common);
    Ok(VerifierCircuit {
        circuit,
        mmcs_op_ids,
        public_inputs,
        private_inputs,
    })
}

/// The per-query FRI Merkle paths of `proof`, from the native transcript replayed up to the
/// PCS (this checks the query proof of work and the folding on the way).
pub fn query_paths(
    config: &D3Config,
    airs: &[LrupProofAir],
    public_values: &[Vec<F>],
    proof: &BatchProof<D3Config>,
    common: &CommonData<D3Config>,
) -> Result<Vec<FriQueryPaths<F, DIGEST>>, String> {
    let (transcript, _) =
        replay_batch_stark_transcript(airs, config, proof, public_values, common, &LogUpGadget)
            .map_err(|e| format!("native transcript replay: {e:?}"))?;
    config.try_query_paths(&proof.opening_proof, transcript)
}

impl VerifierCircuit {
    /// Execute the circuit with its packed inputs and the FRI query paths.
    pub fn run(&self, query_paths: &[FriQueryPaths<F, DIGEST>]) -> Result<Traces<EF>, RunError> {
        let mut runner = self.circuit.runner();
        runner.set_public_inputs(&self.public_inputs)?;
        runner.set_private_inputs(&self.private_inputs)?;
        set_fri_mmcs_private_data::<F, EF, DIGEST>(
            &mut runner,
            &self.mmcs_op_ids,
            query_paths,
            PERM,
        )
        .map_err(RunError::PrivateData)?;
        Ok(runner.run()?)
    }
}

/// Why a verifier circuit did not execute.
#[derive(Debug)]
pub enum RunError {
    /// The query paths do not fit the circuit's MMCS operations.
    PrivateData(&'static str),
    /// Setting the inputs, or execution (a failed check is a witness conflict).
    Circuit(CircuitError),
}

impl From<CircuitError> for RunError {
    fn from(e: CircuitError) -> Self {
        Self::Circuit(e)
    }
}

impl std::fmt::Display for RunError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PrivateData(e) => write!(f, "private data: {e}"),
            Self::Circuit(e) => write!(f, "circuit: {e}"),
        }
    }
}

/// A recursion-layer proof with the verifier of its relation and the time each stage took.
pub struct ProvedLayer {
    pub proof: BatchStarkProof<D3Config>,
    pub verifier: CircuitVerifier<D3Config>,
    /// Preprocessing and committing the circuit relation.
    pub prepare: Duration,
    /// Proving the execution traces.
    pub prove: Duration,
    /// Native verification of the proof.
    pub verify: Duration,
}

/// Table packing of the layer prover (as the fork's D3 tests; untuned).
pub const TABLE_PACKING: (usize, usize) = (2, 4);

/// Prove a D3 verifier circuit under `config` with the D3 backend's tables, and verify the
/// proof natively. The circuit must have no Statement exports (else see
/// [`prove_layer_with_statement`]).
pub fn prove_layer(
    config: &D3Config,
    circuit: &Circuit<EF>,
    traces: &Traces<EF>,
) -> Result<ProvedLayer, String> {
    prove_layer_with_statement(config, circuit, traces, &[])
}

/// Prepare `circuit` as a recursion layer under `config` with the D3 backend's tables (and the
/// Statement table, as `p3-recursion`'s `prepare_prover_with_statement` registers it): the
/// relation is fixed and the preprocessing committed, so the result's verifier is the layer's
/// verifying key. Deterministic for a non-hiding `config`: no proof is needed.
pub fn prepare_layer(
    config: &D3Config,
    circuit: &Circuit<EF>,
) -> Result<PreparedCircuitProver<D3Config>, String> {
    let backend = backend();
    let mut preprocessors =
        PcsRecursionBackend::<D3Config, BatchOnly, D>::non_primitive_preprocessors(&backend);
    let mut air_builders =
        PcsRecursionBackend::<D3Config, BatchOnly, D>::non_primitive_air_builders(&backend);
    let mut prover = BatchStarkProver::new(config.clone())
        .with_table_packing(TablePacking::new(TABLE_PACKING.0, TABLE_PACKING.1));
    for table in PcsRecursionBackend::<D3Config, BatchOnly, D>::non_primitive_provers(&backend, D) {
        prover.register_table_prover(table);
    }
    if let Some(schema) = circuit.statement_schema()
        && schema.base_len() != 0
    {
        preprocessors.push(Box::new(StatementPreprocessor::new(schema.clone())));
        air_builders.push(Box::new(StatementAirBuilder::<D>::new(schema.clone())));
        prover.register_table_prover(Box::new(StatementProver::<D>::new(schema.clone())));
    }
    prover
        .prepare_circuit::<EF, D>(
            circuit,
            &preprocessors,
            &air_builders,
            ConstraintProfile::Standard,
        )
        .map_err(|e| format!("prepare: {e:?}"))
}

/// The verifying key of `circuit` proved as a layer under `config` ([`prepare_layer`]), without
/// proving it: the same verifier [`prove_layer_with_statement`] returns.
pub fn layer_verifier(
    config: &D3Config,
    circuit: &Circuit<EF>,
) -> Result<CircuitVerifier<D3Config>, String> {
    Ok(prepare_layer(config, circuit)?.verifier())
}

/// [`prove_layer`] for a circuit with Statement exports (its public outputs): the Statement
/// table is proved with the backend's, and the proof is verified natively against `statement`,
/// the expected output values.
pub fn prove_layer_with_statement(
    config: &D3Config,
    circuit: &Circuit<EF>,
    traces: &Traces<EF>,
    statement: &[F],
) -> Result<ProvedLayer, String> {
    let start = Instant::now();
    let prepared = prepare_layer(config, circuit)?;
    let prepare = start.elapsed();
    let start = Instant::now();
    let proof = prepared
        .prove(traces)
        .map_err(|e| format!("prove: {e:?}"))?;
    let prove = start.elapsed();
    if proof.ext_degree != D || !proof.alu_quintic_trinomial {
        return Err("the layer proof is not a D3 cubic-trinomial proof".into());
    }
    let verifier = prepared.verifier();
    let start = Instant::now();
    verifier
        .verify(&proof, statement)
        .map_err(|e| format!("native verify: {e:?}"))?;
    let verify = start.elapsed();
    Ok(ProvedLayer {
        proof,
        verifier,
        prepare,
        prove,
        verify,
    })
}
