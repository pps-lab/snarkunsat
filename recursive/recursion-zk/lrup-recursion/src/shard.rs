//! In-circuit verification of ONE shard proof in shard mode:
//! [`verify_batch_shared_circuit`], the in-circuit counterpart of the vendored
//! `p3_batch_stark::verify_batch_shared`.
//!
//! # Provenance
//!
//! Adapted from Plonky3-recursion (fork `The-Ashwin-Karthikeyan/Plonky3-recursion`),
//! MIT OR Apache-2.0:
//! - `recursion/src/verifier/batch_stark.rs`: `verify_batch_circuit` (this module's
//!   [`verify_batch_shared_circuit`]), `get_perm_challenges` ([`lay_out_shared_challenges`]),
//!   `collect_opened_values_circuit` and `observe_claims_circuit` (inlined);
//! - `recursion/src/types/proof.rs`: `BatchProofTargets::new` and
//!   `BatchStarkVerifierInputsBuilder::{allocate, pack_values}` ([`ShardProofTargets`]);
//! - `recursion/src/pcs/mmcs.rs`: `add_hash_base_coeffs_overwrite`, coefficient-bound path only
//!   ([`hash_base_elements`]).
//!
//! The library keeps the per-instance opened-value targets (`BatchProofTargets::
//! opened_values_targets`), the common data's preprocessed targets
//! (`CommonDataTargets::preprocessed`), the opening-layout planner
//! (`input_contract::stark_layout`) and those three helpers crate-private, and
//! `verify_batch_circuit` has no hook for the transcript seed, the lookup pair or the terminal
//! sum, so the verifier cannot be reached through the public API. It is copied here instead,
//! specialised to lrup's config ([`D3Config`]: Goldilocks D3, Poseidon2 W12, non-hiding FRI).
//!
//! # Differences from `verify_batch_circuit`
//!
//! 1. **Shard transcript.** The challenger is seeded from
//!    `BatchShape::shared_domain_separator` instead of `domain_separator`, then replays the
//!    shard binding in the native fork's order (degree bits as extension elements, main
//!    commitment, public values per instance, preprocessed commitment).
//! 2. **The shared pair is an input.** `(alpha, beta)` are circuit inputs (public inputs, after
//!    the library's), observed with `observe_ext` in place of `get_perm_challenges`' two
//!    samples. The native shard transcript absorbs their coefficients as public scalars, which
//!    puts the same elements into the sponge. They are observed whether or not the shard
//!    declares a lookup, as natively. No lookup grind is replayed (it lives in the cross-shard
//!    transcript).
//! 3. **The terminal sum is an output.** The sum of the shard's terminals is returned, not
//!    asserted to be zero.
//! 4. **Buses by sorted name.** Bus `i` is the `i`-th name of the statement's
//!    [`BusLayout`] (`copy` = 0, `mem` = 1, `range` = 2), and the bus-offset power is the
//!    layout's widest payload, as the native `BusLayout::lay_out`; not the order of first
//!    appearance within the batch. A local bus, a bus missing from the layout or a width that
//!    disagrees with it is refused at build time.
//!
//! Beyond the four, the circuit computes the shard's **binding digest**
//! `H(ShardBinding::to_field_elements)` (`H` = `MyHash`, the Poseidon2 W12 padding-free sponge;
//! commitments as their cap roots, lrup-backend-p3 `binding_tree::cap_elements`) from the same
//! targets the transcript absorbs, and returns it with `alpha`, `beta` and the terminal sum
//! ([`ShardOutputs`]). This module exposes nothing as a public output; the leaf circuit
//! ([`crate::leaf`]) exports them.
//!
//! Everything else is `verify_batch_circuit` unchanged: the proof-shape checks, the opening
//! claims in native order, the FRI verifier and its in-circuit query PoW check, and the
//! constraint check at `zeta` for every AIR. As there, the degree bits are circuit constants:
//! [`shard_verifier_circuit`] takes them from the proof it verifies, while the leaf circuit fixes
//! them in its [`crate::leaf::LeafShape`]. Only non-hiding PCSs with zero
//! out-of-domain grinding are accepted.

use lrup_backend_p3::LrupProofAir;
use p3_batch_stark::{BatchProof, BatchShape, BusLayout, CommonData, SharedLookupChallenges};
use p3_circuit::ops::{PermCall, PermConfig};
use p3_circuit::symbolic::ColumnsTargets;
use p3_circuit::tables::Traces;
use p3_circuit::{Circuit, CircuitBuilder, CircuitBuilderError, NonPrimitiveOpId};
use p3_commit::{Pcs, PolynomialSpace, UnivariateStarkPcs};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64};
use p3_lookup::logup::LogUpGadget;
use p3_lookup::{Kind, Lookup};
use p3_recursion::generation::OpeningTranscript;
use p3_recursion::pcs::{FriQueryPaths, set_fri_mmcs_private_data};
use p3_recursion::traits::{LookupMetadata, Recursive, RecursiveChallenger, RecursivePcs};
use p3_recursion::transcript::domain_separator_seed;
use p3_recursion::types::{CommitmentTargets, OpenedValuesTargets, OpenedValuesTargetsWithLookups};
use p3_recursion::verifier::recompose_quotient_from_chunks_circuit;
use p3_recursion::{
    CircuitChallenger, FriRecursionConfig, ObservableCommitment, Poseidon2Config, RecursiveAir,
    Target, VerificationError,
};
use p3_uni_stark::StarkGenericConfig;

use crate::config::{
    Challenger, Commitment, D3Config, DIGEST, EF, F, InputProof, NativePcs, OpeningProof, PERM,
    RATE, WIDTH,
};
use crate::mono::RunError;

/// The circuit challenger (Poseidon2 W12).
type Ch = CircuitChallenger<WIDTH, RATE, Poseidon2Config>;

/// The PCS domain type.
type Domain = TwoAdicMultiplicativeCoset<F>;

/// The AIRs as the recursive verifier sees them (disambiguates `width` and friends from
/// `BaseAir`).
fn rec(air: &LrupProofAir) -> &dyn RecursiveAir<F, EF, LogUpGadget> {
    air
}

/// Fully qualified PCS calls: lrup's PCS implements `Pcs` and `RecursivePcs` for every
/// compatible challenger and config.
fn natural_domain(pcs: &NativePcs, degree: usize) -> Domain {
    <NativePcs as Pcs<EF, Challenger>>::natural_domain_for_degree(pcs, degree)
}

fn first_point(pcs: &NativePcs, domain: &Domain) -> EF {
    <NativePcs as RecursivePcs<D3Config, InputProof, OpeningProof, Commitment, Domain>>::first_point(
        pcs, domain,
    )
}

fn size(pcs: &NativePcs, domain: &Domain) -> usize {
    <NativePcs as RecursivePcs<D3Config, InputProof, OpeningProof, Commitment, Domain>>::size(
        pcs, domain,
    )
}

/// The shared LogUp pair as circuit inputs.
#[derive(Clone, Copy, Debug)]
pub struct SharedPairTargets {
    pub alpha: Target,
    pub beta: Target,
}

/// Every input target of one shard's verifier circuit.
///
/// Allocated in exactly the order of `BatchStarkVerifierInputsBuilder::allocate` (AIR public
/// values; the batch proof's commitments, opened values, opening proof and terminals; the
/// preprocessed commitment), then the shared pair. [`Self::pack_values`] packs the values in
/// the same order.
pub struct ShardProofTargets {
    /// Per-instance AIR public values (public inputs).
    pub air_public_targets: Vec<Vec<Target>>,
    pub commitments: CommitmentTargets<EF, Commitment>,
    /// Per-instance opened values (private inputs).
    pub instances: Vec<OpenedValuesTargetsWithLookups<D3Config>>,
    /// The same targets aggregated across instances, as the PCS's challenge derivation takes
    /// them (`BatchProofTargets::flattened_opened_values_targets`).
    pub flattened: OpenedValuesTargetsWithLookups<D3Config>,
    pub opening_proof: OpeningProof,
    /// Per-AIR LogUp terminal (public inputs), `Some` iff the AIR declares lookups.
    pub lookup_terminals: Vec<Option<Target>>,
    /// The degree bits: circuit constants (the leaf's [`crate::leaf::LeafShape`] fixes them).
    pub degree_bits: Vec<usize>,
    /// The common data's preprocessed commitment (public inputs).
    pub preprocessed_commitment: Option<Commitment>,
    /// The shared pair (public inputs).
    pub shared: SharedPairTargets,
}

impl ShardProofTargets {
    /// Allocate the targets for a proof shaped like `proof`.
    pub fn allocate(
        circuit: &mut CircuitBuilder<EF>,
        proof: &BatchProof<D3Config>,
        common: &CommonData<D3Config>,
        air_public_counts: &[usize],
    ) -> Result<Self, VerificationError> {
        let n = proof.opened_values.instances.len();
        if n == 0
            || air_public_counts.len() != n
            || proof.degree_bits.len() != n
            || proof.lookup_terminals.len() != n
        {
            return Err(VerificationError::InvalidProofShape(
                "shard allocation: instance counts disagree".into(),
            ));
        }
        let air_public_targets = air_public_counts
            .iter()
            .map(|&count| (0..count).map(|_| circuit.public_input()).collect())
            .collect();

        // `BatchProofTargets::new`.
        let commitments = CommitmentTargets::<EF, Commitment>::new(circuit, &proof.commitments);
        let instances: Vec<OpenedValuesTargetsWithLookups<D3Config>> = proof
            .opened_values
            .instances
            .iter()
            .map(|instance| OpenedValuesTargetsWithLookups::new(circuit, instance))
            .collect();
        let opening_proof = OpeningProof::new(circuit, &proof.opening_proof);
        let lookup_terminals = proof
            .lookup_terminals
            .iter()
            .map(|t| {
                t.as_ref()
                    .map(|_| circuit.alloc_public_input("lookup terminal"))
            })
            .collect();
        let flattened = flatten(&instances);

        // `CommonDataTargets::new`.
        let preprocessed_commitment = common
            .preprocessed
            .as_ref()
            .map(|p| Commitment::new(circuit, &p.commitment));

        let shared = SharedPairTargets {
            alpha: circuit.alloc_public_input("shared lookup alpha"),
            beta: circuit.alloc_public_input("shared lookup beta"),
        };

        Ok(Self {
            air_public_targets,
            commitments,
            instances,
            flattened,
            opening_proof,
            lookup_terminals,
            degree_bits: proof.degree_bits.clone(),
            preprocessed_commitment,
            shared,
        })
    }

    /// The (public, private) input values, in allocation order.
    pub fn pack_values(
        public_values: &[Vec<F>],
        proof: &BatchProof<D3Config>,
        common: &CommonData<D3Config>,
        shared: (EF, EF),
    ) -> (Vec<EF>, Vec<EF>) {
        let mut public: Vec<EF> = public_values
            .iter()
            .flatten()
            .map(|&v| EF::from(v))
            .collect();
        public.extend(CommitmentTargets::<EF, Commitment>::get_values(
            &proof.commitments,
        ));
        public.extend(OpeningProof::get_values(&proof.opening_proof));
        public.extend(proof.lookup_terminals.iter().flatten().map(|t| t.0));
        if let Some(p) = &common.preprocessed {
            public.extend(<Commitment as Recursive<EF>>::get_values(&p.commitment));
        }
        public.extend([shared.0, shared.1]);

        let mut private = Vec::new();
        for instance in &proof.opened_values.instances {
            private
                .extend(OpenedValuesTargetsWithLookups::<D3Config>::get_private_values(instance));
        }
        private.extend(OpeningProof::get_private_values(&proof.opening_proof));
        (public, private)
    }
}

/// `BatchProofTargets::new`'s aggregation of the per-instance opened values.
pub(crate) fn flatten(
    instances: &[OpenedValuesTargetsWithLookups<D3Config>],
) -> OpenedValuesTargetsWithLookups<D3Config> {
    let mut trace_local = Vec::new();
    let mut trace_next = Vec::new();
    let mut prep_local = Vec::new();
    let mut prep_next = Vec::new();
    let mut perm_local = Vec::new();
    let mut perm_next = Vec::new();
    let mut quotient = Vec::new();
    let mut random = Vec::new();
    for instance in instances {
        let base = &instance.opened_values_no_lookups;
        trace_local.extend(&base.trace_local_targets);
        trace_next.extend(&base.trace_next_targets);
        if let Some(p) = &base.preprocessed_local_targets {
            prep_local.extend(p);
        }
        if let Some(p) = &base.preprocessed_next_targets {
            prep_next.extend(p);
        }
        perm_local.extend(&instance.permutation_local_targets);
        perm_next.extend(&instance.permutation_next_targets);
        quotient.extend(base.quotient_chunks_targets.iter().cloned());
        if let Some(r) = &base.random_targets {
            random.extend(r);
        }
    }
    let nonempty = |v: Vec<Target>| (!v.is_empty()).then_some(v);
    OpenedValuesTargetsWithLookups {
        opened_values_no_lookups: OpenedValuesTargets {
            trace_local_targets: trace_local,
            trace_next_targets: trace_next,
            preprocessed_local_targets: nonempty(prep_local),
            preprocessed_next_targets: nonempty(prep_next),
            quotient_chunks_targets: quotient,
            random_targets: nonempty(random),
            _phantom: core::marker::PhantomData,
        },
        permutation_local_targets: perm_local,
        permutation_next_targets: perm_next,
    }
}

/// What [`verify_batch_shared_circuit`] returns: the shard's values for the leaf's public
/// outputs, plus transcript values for tests.
#[derive(Clone, Debug)]
pub struct ShardOutputs {
    /// `H(binding)`, six base-field elements (lifted).
    pub binding_digest: [Target; DIGEST],
    /// The shared pair, as observed.
    pub alpha: Target,
    pub beta: Target,
    /// The sum of the shard's lookup terminals (zero targets summed when none).
    pub terminal_sum: Target,
    /// The constraint-folding challenge.
    pub constraint_challenge: Target,
    pub zeta: Target,
    /// The FRI batching challenge, then one folding challenge per commit round.
    pub fri_alpha: Target,
    pub fri_betas: Vec<Target>,
    /// Operations needing FRI Merkle private data.
    pub mmcs_op_ids: Vec<NonPrimitiveOpId>,
}

/// Lay the shared pair out per instance by `layout` (difference 4): for each lookup,
/// `[bus_prefix[bus], beta]` with `bus` its name's position in sorted order and
/// `bus_prefix[i] = alpha + (i + 1) * beta^W`, `W` the layout's widest payload; the native
/// `BusLayout::lay_out` / `Challenges::new`.
pub fn lay_out_shared_challenges(
    circuit: &mut CircuitBuilder<EF>,
    layout: &BusLayout,
    all_lookups: &[Vec<Lookup<F>>],
    alpha: Target,
    beta: Target,
) -> Result<Vec<Vec<Target>>, VerificationError> {
    let buses: Vec<(&str, usize)> = layout.buses().collect();
    let mut bus_ids = Vec::with_capacity(all_lookups.len());
    for lookups in all_lookups {
        let mut ids = Vec::with_capacity(lookups.len());
        for lookup in lookups {
            let Kind::Global(name) = &lookup.kind else {
                return Err(VerificationError::InvalidProofShape(
                    "shared lookup challenges support global buses only".into(),
                ));
            };
            let bus = buses
                .binary_search_by(|(n, _)| (*n).cmp(name.as_str()))
                .map_err(|_| {
                    VerificationError::InvalidProofShape(format!(
                        "bus {name:?} is not in the shared layout"
                    ))
                })?;
            if lookup.elements.iter().any(|t| t.len() != buses[bus].1) {
                return Err(VerificationError::InvalidProofShape(format!(
                    "bus {name:?}: payload width differs from the shared layout"
                )));
            }
            ids.push(bus);
        }
        bus_ids.push(ids);
    }

    // gamma = beta^W, one power above every payload term.
    let mut gamma = beta;
    for _ in 1..layout.max_message_width() {
        gamma = circuit.mul(gamma, beta);
    }
    let mut prefix = alpha;
    let bus_prefix: Vec<Target> = (0..layout.num_buses())
        .map(|_| {
            prefix = circuit.add(prefix, gamma);
            prefix
        })
        .collect();
    Ok(bus_ids
        .iter()
        .map(|ids| {
            ids.iter()
                .flat_map(|&bus| [bus_prefix[bus], beta])
                .collect()
        })
        .collect())
}

/// `MyHash` (`PaddingFreeSponge<Poseidon2, 12, 6, 6>`) over base-field targets, in circuit:
/// overwrite-mode absorption of `rate` base elements per permutation, packed `D` per lane with
/// coefficient-bound recomposition; the digest is the first six state elements, unpacked the
/// same way. (`add_hash_base_coeffs_overwrite`, coefficient-bound path, no Merkle seed.)
pub fn hash_base_elements(
    circuit: &mut CircuitBuilder<EF>,
    perm: PermConfig,
    elements: &[Target],
) -> Result<[Target; DIGEST], CircuitBuilderError> {
    let d = <EF as BasedVectorSpace<F>>::DIMENSION;
    let rate = perm.rate();
    let rate_ext = perm.rate_ext();
    let width_ext = perm.width_ext();
    assert_eq!(rate, rate_ext * d, "a lane packs D base elements");
    assert_eq!(rate_ext * d, DIGEST, "the digest is the whole rate");
    if elements.is_empty() {
        // The native sponge returns the zero state without permuting.
        let zero = circuit.define_const(EF::ZERO);
        return Ok([zero; DIGEST]);
    }
    let num_chunks = elements.len().div_ceil(rate);
    let mut last_rate: Option<Vec<Target>> = None;
    let mut outputs: Vec<Option<Target>> = vec![None; width_ext];
    for (chunk_idx, chunk) in elements.chunks(rate).enumerate() {
        let is_first = chunk_idx == 0;
        let is_last = chunk_idx + 1 == num_chunks;
        let mut inputs: Vec<Option<Target>> = vec![None; width_ext];
        for (lane, input) in inputs.iter_mut().enumerate().take(rate_ext) {
            let start = lane * d;
            let present = d.min(chunk.len().saturating_sub(start));
            if present == 0 {
                // Overwrite mode: the lane keeps the previous output (zero at a chain start).
                continue;
            }
            let coeffs: Vec<Target> = if present == d {
                chunk[start..start + d].to_vec()
            } else {
                // A partly overwritten lane keeps the previous output's other coefficients.
                let previous = match &last_rate {
                    Some(prev) if !is_first => Some(
                        circuit.decompose_ext_to_base_coeffs_with_coeff_lookups::<F>(prev[lane])?,
                    ),
                    _ => None,
                };
                (0..d)
                    .map(|c| {
                        if c < present {
                            chunk[start + c]
                        } else if let Some(prev) = &previous {
                            prev[c]
                        } else {
                            circuit.define_const(EF::ZERO)
                        }
                    })
                    .collect()
            };
            *input = Some(circuit.recompose_base_coeffs_to_ext_with_coeff_lookups::<F>(&coeffs)?);
        }
        let (_, out) = circuit.add_perm(
            perm,
            &PermCall {
                new_start: is_first,
                merkle_path: false,
                mmcs_bit: None,
                mmcs_bit2: None,
                inputs,
                out_ctl: vec![true; rate_ext],
                return_all_outputs: false,
            },
        )?;
        if !is_last {
            last_rate = Some(
                out.iter()
                    .take(rate_ext)
                    .map(|o| o.ok_or(CircuitBuilderError::MissingOutput))
                    .collect::<Result<_, _>>()?,
            );
        }
        outputs = out;
    }
    let mut digest = Vec::with_capacity(DIGEST);
    for lane in outputs.into_iter().take(rate_ext) {
        let lane = lane.ok_or(CircuitBuilderError::MissingOutput)?;
        digest.extend(circuit.decompose_ext_to_base_coeffs_with_coeff_lookups::<F>(lane)?);
    }
    Ok(digest.try_into().expect("rate_ext * D = DIGEST"))
}

/// `ShardBinding::to_field_elements` over targets (vendored p3-batch-stark `shard.rs`):
/// integers become constants, commitments their cap roots, public values the input targets.
fn binding_elements(
    circuit: &mut CircuitBuilder<EF>,
    shape: &BatchShape,
    degree_bits: &[usize],
    main_commitment: &Commitment,
    public_values: &[Vec<Target>],
    preprocessed_commitment: Option<&Commitment>,
) -> Vec<Target> {
    fn int(circuit: &mut CircuitBuilder<EF>, out: &mut Vec<Target>, v: usize) {
        assert!(
            (v as u64) < F::ORDER_U64,
            "binding integer below the field order"
        );
        out.push(circuit.define_const(EF::from(F::from_usize(v))));
    }
    fn ints(circuit: &mut CircuitBuilder<EF>, out: &mut Vec<Target>, vs: &[usize]) {
        int(circuit, out, vs.len());
        for &v in vs {
            int(circuit, out, v);
        }
    }
    let mut out = Vec::new();
    int(
        circuit,
        &mut out,
        p3_batch_stark::shard::SHARD_BINDING_TAG as usize,
    );
    int(
        circuit,
        &mut out,
        p3_batch_stark::shard::SHARD_BINDING_VERSION as usize,
    );
    ints(circuit, &mut out, &shape.trace_widths);
    ints(circuit, &mut out, &shape.public_value_counts);
    ints(circuit, &mut out, &shape.preprocessed_widths);
    int(
        circuit,
        &mut out,
        usize::from(shape.has_preprocessed_commitment),
    );
    int(circuit, &mut out, shape.num_lookup_instances);
    int(circuit, &mut out, shape.lookup_pow_bits);
    int(
        circuit,
        &mut out,
        usize::from(shape.has_randomization_commitment),
    );
    int(circuit, &mut out, shape.ood_pow_bits);
    ints(circuit, &mut out, degree_bits);
    let main = main_commitment.to_observation_targets();
    int(circuit, &mut out, main.len());
    out.extend(main);
    int(circuit, &mut out, public_values.len());
    for values in public_values {
        int(circuit, &mut out, values.len());
        out.extend(values);
    }
    match preprocessed_commitment {
        None => int(circuit, &mut out, 0),
        Some(c) => {
            let elements = c.to_observation_targets();
            int(circuit, &mut out, 1);
            int(circuit, &mut out, elements.len());
            out.extend(elements);
        }
    }
    out
}

/// Verify one shard proof in shard mode inside `circuit` (module docs).
///
/// `common` is the verifier's own (rebuilt from the statement, as
/// `lrup_backend_p3::verify_sharded_parts` does): its lookups and preprocessed metadata are
/// trusted; its preprocessed commitment enters as the [`ShardProofTargets`] input. `layout`
/// is the statement's bus table ([`crate::statement::statement_bus_layout`]).
pub fn verify_batch_shared_circuit(
    config: &D3Config,
    airs: &[LrupProofAir],
    circuit: &mut CircuitBuilder<EF>,
    targets: &ShardProofTargets,
    common: &CommonData<D3Config>,
    layout: &BusLayout,
) -> Result<ShardOutputs, VerificationError> {
    let ShardProofTargets {
        air_public_targets: public_values,
        commitments,
        instances,
        flattened,
        opening_proof,
        lookup_terminals,
        degree_bits,
        preprocessed_commitment,
        shared,
    } = targets;
    let pcs = config.pcs();
    let pcs_params = config.pcs_verifier_params();
    let is_zk = config.is_zk();

    if airs.is_empty()
        || airs.len() != instances.len()
        || airs.len() != public_values.len()
        || airs.len() != degree_bits.len()
        || airs.len() != lookup_terminals.len()
        || airs.len() != common.lookups.len()
    {
        return Err(VerificationError::InvalidProofShape(
            "shard: instance counts disagree".into(),
        ));
    }
    if <NativePcs as UnivariateStarkPcs<EF, Challenger>>::ZK
        || is_zk != 0
        || commitments.random_commit.is_some()
    {
        return Err(VerificationError::RandomizationError);
    }
    // The out-of-domain grind is not replayed, so only its zero difficulty (at which the
    // native transcript absorbs nothing) is accepted. The lookup grind is not part of a shard
    // transcript at all.
    if config.ood_proof_of_work_bits() != 0 {
        return Err(VerificationError::InvalidProofShape(
            "shard verification requires zero out-of-domain proof of work".into(),
        ));
    }
    for (i, &db) in degree_bits.iter().enumerate() {
        p3_uni_stark::validate_degree_bits(
            Some(i),
            db,
            is_zk,
            <NativePcs as UnivariateStarkPcs<EF, Challenger>>::log_min_trace_height(pcs),
            <NativePcs as UnivariateStarkPcs<EF, Challenger>>::log_max_trace_height(pcs),
        )
        .map_err(|e| VerificationError::InvalidProofShape(e.to_string()))?;
    }
    for (air, pv) in airs.iter().zip(public_values) {
        if rec(air).expected_public_input_count() != Some(pv.len()) {
            return Err(VerificationError::InvalidProofShape(
                "shard: public value count disagrees with the AIR".into(),
            ));
        }
    }
    if preprocessed_commitment.is_some() != common.preprocessed.is_some() {
        return Err(VerificationError::InvalidProofShape(
            "shard: preprocessed commitment presence disagrees with the common data".into(),
        ));
    }
    let all_lookups: Vec<Vec<Lookup<F>>> = common.lookups.iter().map(|l| l.to_vec()).collect();

    // Per-instance shape: preprocessed widths, quotient degrees, permutation widths.
    let mut preprocessed_widths = Vec::with_capacity(airs.len());
    let mut log_quotient_degrees = Vec::with_capacity(airs.len());
    for (i, (air, instance)) in airs.iter().zip(instances).enumerate() {
        let air = rec(air);
        let base = &instance.opened_values_no_lookups;
        let pre_w = common
            .preprocessed
            .as_ref()
            .and_then(|g| g.instances[i].as_ref().map(|m| m.width))
            .unwrap_or(0);
        if let Some(global) = &common.preprocessed
            && let Some(meta) = &global.instances[i]
            && (meta.degree_bits != degree_bits[i]
                || global.matrix_to_instance.get(meta.matrix_index) != Some(&i))
        {
            return Err(VerificationError::InvalidProofShape(
                "shard: preprocessed metadata mismatch".into(),
            ));
        }
        preprocessed_widths.push(pre_w);
        let next_pre = if air.opens_preprocessed_next() {
            pre_w
        } else {
            0
        };
        if base.preprocessed_local_targets.as_ref().map_or(0, Vec::len) != pre_w
            || base.preprocessed_next_targets.as_ref().map_or(0, Vec::len) != next_pre
        {
            return Err(VerificationError::InvalidProofShape(
                "shard: preprocessed opening width".into(),
            ));
        }
        let next = if air.opens_trace_next() {
            air.width()
        } else {
            0
        };
        if base.trace_local_targets.len() != air.width() || base.trace_next_targets.len() != next {
            return Err(VerificationError::InvalidProofShape(
                "shard: trace opening width".into(),
            ));
        }
        let perm_width = if all_lookups[i].is_empty() {
            0
        } else {
            (all_lookups[i].len() + 1) * <EF as BasedVectorSpace<F>>::DIMENSION
        };
        if instance.permutation_local_targets.len() != perm_width
            || instance.permutation_next_targets.len() != perm_width
        {
            return Err(VerificationError::InvalidProofShape(
                "shard: permutation opening width".into(),
            ));
        }
        if lookup_terminals[i].is_some() != air.declares_interactions(pre_w) {
            return Err(VerificationError::InvalidProofShape(
                "shard: lookup terminal presence disagrees with the AIR".into(),
            ));
        }
        let log_qd = air.get_log_num_quotient_chunks(
            pre_w,
            1usize << (degree_bits[i] - is_zk),
            &all_lookups[i],
            is_zk,
            &LogUpGadget,
        );
        if base.quotient_chunks_targets.len() != 1 << log_qd
            || base
                .quotient_chunks_targets
                .iter()
                .any(|c| c.len() != <EF as BasedVectorSpace<F>>::DIMENSION)
        {
            return Err(VerificationError::InvalidProofShape(
                "shard: quotient chunks".into(),
            ));
        }
        log_quotient_degrees.push(log_qd);
    }
    let num_lookup_instances = all_lookups.iter().filter(|l| !l.is_empty()).count();
    if commitments.permutation_targets.is_some() != (num_lookup_instances > 0) {
        return Err(VerificationError::InvalidProofShape(
            "shard: permutation commitment presence".into(),
        ));
    }

    // The shard transcript (difference 1): the shared-lookup seed, then the binding in the
    // native fork's order.
    let shape = BatchShape {
        trace_widths: airs.iter().map(|a| rec(a).width()).collect(),
        public_value_counts: public_values.iter().map(Vec::len).collect(),
        preprocessed_widths: preprocessed_widths.clone(),
        has_preprocessed_commitment: common.preprocessed.is_some(),
        num_lookup_instances,
        lookup_pow_bits: config.lookup_proof_of_work_bits(),
        has_randomization_commitment: false,
        ood_pow_bits: config.ood_proof_of_work_bits(),
    };
    let mut challenger = Ch::new(PERM);
    <Ch as RecursiveChallenger<F, EF>>::observe_seed(
        &mut challenger,
        circuit,
        &domain_separator_seed(&shape.shared_domain_separator::<F, EF>()),
    );
    for &db in degree_bits {
        let t = circuit.alloc_const(EF::from_usize(db), "extended degree bits");
        <Ch as RecursiveChallenger<F, EF>>::observe_ext(&mut challenger, circuit, t);
    }
    <Ch as RecursiveChallenger<F, EF>>::observe_slice(
        &mut challenger,
        circuit,
        &commitments.trace_targets.to_observation_targets(),
    );
    for pv in public_values {
        <Ch as RecursiveChallenger<F, EF>>::observe_slice(&mut challenger, circuit, pv);
    }
    if let Some(c) = preprocessed_commitment {
        <Ch as RecursiveChallenger<F, EF>>::observe_slice(
            &mut challenger,
            circuit,
            &c.to_observation_targets(),
        );
    }

    // The shared pair (difference 2), absorbed whether or not the shard declares a lookup.
    <Ch as RecursiveChallenger<F, EF>>::observe_ext(&mut challenger, circuit, shared.alpha);
    <Ch as RecursiveChallenger<F, EF>>::observe_ext(&mut challenger, circuit, shared.beta);
    // Buses by sorted name (difference 4).
    let challenges_per_instance =
        lay_out_shared_challenges(circuit, layout, &all_lookups, shared.alpha, shared.beta)?;

    if let Some(c) = &commitments.permutation_targets {
        <Ch as RecursiveChallenger<F, EF>>::observe_slice(
            &mut challenger,
            circuit,
            &c.to_observation_targets(),
        );
    }
    for &t in lookup_terminals.iter().flatten() {
        <Ch as RecursiveChallenger<F, EF>>::observe_ext(&mut challenger, circuit, t);
    }
    let constraint_challenge =
        <Ch as RecursiveChallenger<F, EF>>::sample_ext(&mut challenger, circuit);
    <Ch as RecursiveChallenger<F, EF>>::observe_slice(
        &mut challenger,
        circuit,
        &commitments.quotient_chunks_targets.to_observation_targets(),
    );
    let zeta = <Ch as RecursiveChallenger<F, EF>>::sample_ext(&mut challenger, circuit);

    // The binding digest, from the targets the transcript absorbed.
    let elements = binding_elements(
        circuit,
        &shape,
        degree_bits,
        &commitments.trace_targets,
        public_values,
        preprocessed_commitment.as_ref(),
    );
    let binding_digest = hash_base_elements(circuit, PERM.into(), &elements)?;

    // Domains.
    let mut trace_domains = Vec::with_capacity(airs.len());
    let mut ext_trace_domains = Vec::with_capacity(airs.len());
    for &db in degree_bits {
        trace_domains.push(natural_domain(pcs, 1 << (db - is_zk)));
        ext_trace_domains.push(natural_domain(pcs, 1 << db));
    }
    let generator = |d: &Domain| -> Result<EF, VerificationError> {
        let first = first_point(pcs, d);
        let next = d.next_point(first).ok_or_else(|| {
            VerificationError::InvalidProofShape("trace domain has no next point".into())
        })?;
        Ok(next * first.inverse())
    };

    // Opening claims in native order (`commitments_with_opening_points`): trace, quotient,
    // preprocessed, permutation.
    type Round = Vec<(Domain, Vec<(Target, Vec<Target>)>)>;
    let mut coms_to_verify: Vec<(Commitment, Round)> = Vec::with_capacity(4);
    let mut trace_round = Vec::with_capacity(airs.len());
    for (i, air) in airs.iter().enumerate() {
        let base = &instances[i].opened_values_no_lookups;
        let mut points = vec![(zeta, base.trace_local_targets.clone())];
        if rec(air).opens_trace_next() {
            let g = circuit.define_const(generator(&trace_domains[i])?);
            let zeta_next = circuit.mul(zeta, g);
            points.push((zeta_next, base.trace_next_targets.clone()));
        }
        trace_round.push((ext_trace_domains[i], points));
    }
    coms_to_verify.push((commitments.trace_targets.clone(), trace_round));

    let quotient_domains: Vec<Vec<Domain>> = degree_bits
        .iter()
        .zip(&ext_trace_domains)
        .zip(&log_quotient_degrees)
        .map(|((&db, ext), &log_qd)| {
            ext.create_disjoint_domain(1 << (db - is_zk + log_qd + is_zk))
                .split_domains(1 << (log_qd + is_zk))
        })
        .collect();
    let mut quotient_round = Vec::new();
    for (i, domains) in quotient_domains.iter().enumerate() {
        let chunks = &instances[i]
            .opened_values_no_lookups
            .quotient_chunks_targets;
        for (domain, values) in domains.iter().zip(chunks) {
            let domain = natural_domain(pcs, size(pcs, domain) << is_zk);
            quotient_round.push((domain, vec![(zeta, values.clone())]));
        }
    }
    coms_to_verify.push((commitments.quotient_chunks_targets.clone(), quotient_round));

    if let (Some(global), Some(commitment)) = (&common.preprocessed, preprocessed_commitment) {
        let mut round = Vec::with_capacity(global.matrix_to_instance.len());
        for &i in &global.matrix_to_instance {
            let base = &instances[i].opened_values_no_lookups;
            let meta = global.instances[i].as_ref().ok_or_else(|| {
                VerificationError::InvalidProofShape("missing preprocessed metadata".into())
            })?;
            let local = base.preprocessed_local_targets.as_ref().ok_or_else(|| {
                VerificationError::InvalidProofShape("missing preprocessed opening".into())
            })?;
            let mut points = vec![(zeta, local.clone())];
            if rec(&airs[i]).opens_preprocessed_next() {
                let next = base.preprocessed_next_targets.as_ref().ok_or_else(|| {
                    VerificationError::InvalidProofShape("missing preprocessed next".into())
                })?;
                let g = circuit.define_const(generator(&trace_domains[i])?);
                let zeta_next = circuit.mul(zeta, g);
                points.push((zeta_next, next.clone()));
            }
            round.push((natural_domain(pcs, 1 << meta.degree_bits), points));
        }
        coms_to_verify.push((commitment.clone(), round));
    }

    if let Some(commitment) = &commitments.permutation_targets {
        let mut round = Vec::new();
        for (i, instance) in instances.iter().enumerate() {
            if instance.permutation_local_targets.is_empty() {
                continue;
            }
            let g = circuit.define_const(generator(&trace_domains[i])?);
            let zeta_next = circuit.mul(zeta, g);
            round.push((
                ext_trace_domains[i],
                vec![
                    (zeta, instance.permutation_local_targets.clone()),
                    (zeta_next, instance.permutation_next_targets.clone()),
                ],
            ));
        }
        coms_to_verify.push((commitment.clone(), round));
    }

    // The PCS: its claims transcript (seed, then every claimed value in native order), its
    // challenges, and the FRI verifier.
    let counts: Vec<Vec<Vec<usize>>> = coms_to_verify
        .iter()
        .map(|(_, round)| {
            round
                .iter()
                .map(|(_, points)| points.iter().map(|(_, v)| v.len()).collect())
                .collect()
        })
        .collect();
    let seed = <NativePcs as RecursivePcs<
        D3Config,
        InputProof,
        OpeningProof,
        Commitment,
        Domain,
    >>::claims_transcript_seed(pcs_params, counts);
    <Ch as RecursiveChallenger<F, EF>>::observe_seed(&mut challenger, circuit, &seed);
    for (_, round) in &coms_to_verify {
        for (_, points) in round {
            for (_, values) in points {
                <Ch as RecursiveChallenger<F, EF>>::observe_ext_slice(
                    &mut challenger,
                    circuit,
                    values,
                );
            }
        }
    }
    let pcs_challenges = <NativePcs as RecursivePcs<
        D3Config,
        InputProof,
        OpeningProof,
        Commitment,
        Domain,
    >>::get_challenges_circuit::<WIDTH, RATE, _>(
        circuit,
        &mut challenger,
        opening_proof,
        flattened,
        pcs_params,
    )?;
    let mmcs_op_ids = <NativePcs as RecursivePcs<
        D3Config,
        InputProof,
        OpeningProof,
        Commitment,
        Domain,
    >>::verify_circuit::<WIDTH, RATE, _>(
        pcs,
        circuit,
        &pcs_challenges,
        &mut challenger,
        &coms_to_verify,
        opening_proof,
        pcs_params,
    )?;

    // The constraints of every AIR at zeta.
    for (i, air) in airs.iter().enumerate() {
        let air = rec(air);
        let inst = &instances[i];
        let base = &inst.opened_values_no_lookups;
        let quotient = recompose_quotient_from_chunks_circuit::<
            D3Config,
            InputProof,
            OpeningProof,
            Commitment,
            Domain,
        >(
            circuit,
            &quotient_domains[i],
            &base.quotient_chunks_targets,
            zeta,
            pcs,
        );
        let aux_width = if all_lookups[i].is_empty() {
            0
        } else {
            all_lookups[i].len() + 1
        };
        let recompose = |circuit: &mut CircuitBuilder<EF>, flat: &[Target]| -> Vec<Target> {
            let d = <EF as BasedVectorSpace<F>>::DIMENSION;
            debug_assert_eq!(flat.len(), aux_width * d);
            flat.chunks_exact(d)
                .map(|coeffs| {
                    let mut sum = circuit.define_const(EF::ZERO);
                    for (j, &c) in coeffs.iter().enumerate() {
                        let e = circuit.define_const(
                            <EF as BasedVectorSpace<F>>::ith_basis_element(j)
                                .expect("basis element exists"),
                        );
                        sum = circuit.mul_add(c, e, sum);
                    }
                    sum
                })
                .collect()
        };
        let perm_local = recompose(circuit, &inst.permutation_local_targets);
        let perm_next = recompose(circuit, &inst.permutation_next_targets);
        let local_prep = base.preprocessed_local_targets.as_deref().unwrap_or(&[]);
        let next_prep = base.preprocessed_next_targets.as_deref().unwrap_or(&[]);
        let permutation_values: Vec<Target> = lookup_terminals[i].into_iter().collect();
        let sels = <NativePcs as RecursivePcs<
            D3Config,
            InputProof,
            OpeningProof,
            Commitment,
            Domain,
        >>::selectors_at_point_circuit(pcs, circuit, &trace_domains[i], &zeta);
        let periodic_columns = air.periodic_columns();
        let periodic_values = <NativePcs as RecursivePcs<
            D3Config,
            InputProof,
            OpeningProof,
            Commitment,
            Domain,
        >>::evaluate_periodic_columns_at_point_circuit(
            pcs,
            circuit,
            &trace_domains[i],
            &periodic_columns,
            zeta,
        )?;
        let columns = ColumnsTargets {
            challenges: &challenges_per_instance[i],
            public_values: &public_values[i],
            permutation_local_values: &perm_local,
            permutation_next_values: &perm_next,
            permutation_values: &permutation_values,
            local_prep_values: local_prep,
            next_prep_values: next_prep,
            periodic_values: &periodic_values,
            local_values: &base.trace_local_targets,
            next_values: &base.trace_next_targets,
        };
        let folded = air.eval_folded_circuit(
            circuit,
            &sels,
            &constraint_challenge,
            &LookupMetadata {
                contexts: &all_lookups[i],
            },
            columns,
            &LogUpGadget,
        );
        let folded_mul = circuit.mul(folded, sels.inv_vanishing);
        circuit.connect(folded_mul, quotient);
    }

    // The terminal sum is an output (difference 3).
    let mut terminal_sum = circuit.define_const(EF::ZERO);
    for &t in lookup_terminals.iter().flatten() {
        terminal_sum = circuit.add(terminal_sum, t);
    }

    let (&fri_alpha, fri_betas) = pcs_challenges
        .split_first()
        .ok_or_else(|| VerificationError::InvalidProofShape("no FRI challenges".into()))?;
    Ok(ShardOutputs {
        binding_digest,
        alpha: shared.alpha,
        beta: shared.beta,
        terminal_sum,
        constraint_challenge,
        zeta,
        fri_alpha,
        fri_betas: fri_betas.to_vec(),
        mmcs_op_ids,
    })
}

/// One shard's built verifier circuit and its packed inputs.
pub struct ShardVerifierCircuit {
    pub circuit: Circuit<EF>,
    pub outputs: ShardOutputs,
    pub public_inputs: Vec<EF>,
    pub private_inputs: Vec<EF>,
}

/// Build the shard-mode verifier circuit of `proof` (a shard of a statement with AIRs `airs`
/// and public values `public_values`, verifier common data `common`, bus table `layout`) and
/// pack its inputs, with `shared` as the `(alpha, beta)` input values. `constrain` may add
/// constraints on the outputs before the circuit is built (tests pin them to native values).
#[allow(clippy::too_many_arguments)]
pub fn shard_verifier_circuit(
    config: &D3Config,
    airs: &[LrupProofAir],
    public_values: &[Vec<F>],
    proof: &BatchProof<D3Config>,
    common: &CommonData<D3Config>,
    layout: &BusLayout,
    shared: (EF, EF),
    constrain: impl FnOnce(&mut CircuitBuilder<EF>, &ShardOutputs),
) -> Result<ShardVerifierCircuit, VerificationError> {
    let mut builder = CircuitBuilder::<EF>::new();
    config.prepare_circuit_for_verification(&mut builder)?;
    let counts: Vec<usize> = public_values.iter().map(Vec::len).collect();
    let targets = ShardProofTargets::allocate(&mut builder, proof, common, &counts)?;
    let outputs =
        verify_batch_shared_circuit(config, airs, &mut builder, &targets, common, layout)?;
    constrain(&mut builder, &outputs);
    let circuit = builder.build()?;
    let (public_inputs, private_inputs) =
        ShardProofTargets::pack_values(public_values, proof, common, shared);
    Ok(ShardVerifierCircuit {
        circuit,
        outputs,
        public_inputs,
        private_inputs,
    })
}

impl ShardVerifierCircuit {
    /// Execute with the packed inputs and the FRI query paths.
    pub fn run(&self, query_paths: &[FriQueryPaths<F, DIGEST>]) -> Result<Traces<EF>, RunError> {
        self.run_with(&self.public_inputs, query_paths)
    }

    /// Execute with other public inputs (same shape).
    pub fn run_with(
        &self,
        public_inputs: &[EF],
        query_paths: &[FriQueryPaths<F, DIGEST>],
    ) -> Result<Traces<EF>, RunError> {
        let mut runner = self.circuit.runner();
        runner.set_public_inputs(public_inputs)?;
        runner.set_private_inputs(&self.private_inputs)?;
        set_fri_mmcs_private_data::<F, EF, DIGEST>(
            &mut runner,
            &self.outputs.mmcs_op_ids,
            query_paths,
            PERM,
        )
        .map_err(RunError::PrivateData)?;
        Ok(runner.run()?)
    }
}

/// The per-query FRI Merkle paths of a shard proof: the native shard transcript (the vendored
/// `BatchVerifierTranscript::new_shared` driver and `commitments_with_opening_points`) replayed
/// to the PCS, then the paths restored from it (which re-checks the query PoW and folding).
pub fn shard_query_paths(
    config: &D3Config,
    airs: &[LrupProofAir],
    public_values: &[Vec<F>],
    proof: &BatchProof<D3Config>,
    common: &CommonData<D3Config>,
    shared: &SharedLookupChallenges<EF>,
) -> Result<Vec<FriQueryPaths<F, DIGEST>>, String> {
    use p3_batch_stark::BatchVerifierTranscript;
    use p3_batch_stark::verifier::commitments_with_opening_points;

    let binding = p3_batch_stark::shard_binding(config, airs, proof, public_values, common)
        .map_err(|e| format!("shard binding: {e:?}"))?;
    let is_zk = config.is_zk();
    let pre_widths: Vec<usize> = binding.shape.preprocessed_widths.clone();
    let log_qds: Vec<usize> = airs
        .iter()
        .enumerate()
        .map(|(i, air)| {
            rec(air).get_log_num_quotient_chunks(
                pre_widths[i],
                1 << (proof.degree_bits[i] - is_zk),
                &common.lookups[i],
                is_zk,
                &LogUpGadget,
            )
        })
        .collect();

    let mut challenger = config.initialise_challenger();
    let mut transcript =
        BatchVerifierTranscript::<Challenger, F, EF, lrup_backend_p3::Cap>::new_shared(
            &mut challenger,
            binding.shape.clone(),
        );
    transcript.instance_bindings(&binding.degree_bits);
    transcript.main_phase(binding.main_commitment.clone(), &binding.public_values);
    transcript.preprocessed_phase(binding.preprocessed_commitment.clone());
    transcript
        .shared_lookup_phase(
            shared,
            &common.lookups,
            &LogUpGadget,
            proof.lookup_pow_witness,
        )
        .map_err(|e| format!("shared lookup phase: {e:?}"))?;
    let terminals: Vec<EF> = proof
        .lookup_terminals
        .iter()
        .flatten()
        .map(|t| t.0)
        .collect();
    let _ = transcript.permutation_phase(proof.commitments.permutation.clone(), &terminals);
    transcript.quotient_phase(proof.commitments.quotient_chunks.clone(), None);
    let zeta = transcript
        .ood_phase(proof.ood_pow_witness)
        .map_err(|e| format!("ood phase: {e:?}"))?;
    let claims = match commitments_with_opening_points(
        config,
        airs,
        zeta,
        &proof.commitments,
        &proof.opened_values,
        common,
        &proof.degree_bits,
        &pre_widths,
        &log_qds,
    ) {
        Ok((claims, _, _)) => claims,
        Err(e) => {
            transcript.abort();
            return Err(format!("opening claims: {e:?}"));
        }
    };
    let pcs_challenger = transcript.delegate(|c| c.clone());
    transcript.finish();
    let commitments_with_opening_points = claims
        .into_iter()
        .map(|c| {
            (
                c.commitment,
                c.matrices
                    .into_iter()
                    .map(|m| {
                        (
                            m.domain,
                            m.points.into_iter().map(|p| (p.point, p.values)).collect(),
                        )
                    })
                    .collect(),
            )
        })
        .collect();
    config.try_query_paths(
        &proof.opening_proof,
        OpeningTranscript {
            challenger: pcs_challenger,
            commitments_with_opening_points,
        },
    )
}

#[cfg(test)]
mod tests {
    use lrup_backend_p3::{MyHash, poseidon_perm};
    use p3_symmetric::CryptographicHasher;

    use super::*;

    /// The in-circuit sponge equals `MyHash` for every length from 0 to 3 blocks + 1, so full
    /// blocks, partial blocks and partly overwritten lanes are all covered; and a wrong digest
    /// fails execution.
    #[test]
    fn circuit_sponge_matches_my_hash() {
        let native = MyHash::new(poseidon_perm());
        for len in 0..=19usize {
            let values: Vec<F> = (0..len)
                .map(|i| F::from_u64(0x9E37_79B9_7F4A_7C15u64.wrapping_mul(i as u64 + 1)))
                .collect();
            let expected = native.hash_iter(values.iter().copied());
            for wrong in [false, true] {
                let mut builder = CircuitBuilder::<EF>::new();
                D3Config::lrup_inner()
                    .prepare_circuit_for_verification(&mut builder)
                    .unwrap();
                let inputs: Vec<Target> = (0..len).map(|_| builder.public_input()).collect();
                let digest = hash_base_elements(&mut builder, PERM.into(), &inputs).unwrap();
                for (j, (&t, &v)) in digest.iter().zip(&expected).enumerate() {
                    let v = if wrong && j == len % DIGEST {
                        v + F::ONE
                    } else {
                        v
                    };
                    let c = builder.define_const(EF::from(v));
                    let d = builder.sub(t, c);
                    builder.assert_zero(d);
                }
                let circuit = builder.build().unwrap();
                let mut runner = circuit.runner();
                let public: Vec<EF> = values.iter().map(|&v| EF::from(v)).collect();
                runner.set_public_inputs(&public).unwrap();
                assert_eq!(runner.run().is_ok(), !wrong, "length {len}, wrong {wrong}");
            }
        }
    }
}
