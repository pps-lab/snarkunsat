//! Fork addition: one statement proved as several batch proofs ("shards") that share a
//! single LogUp challenge pair.
//!
//! # Protocol
//!
//! ```text
//!     phase 1, per shard i:   commit main traces            ->  binding_i     (commit_main)
//!     caller, per shard i:    digest_i = H(encode(binding_i))                  (ShardBinding::to_field_elements)
//!     caller:                 B = MerkleRoot(digest_1 .. digest_K)             (RFC 6962 left-balanced)
//!     once:                   (alpha, beta) = squeeze("SHRD" | K | B)          (sample_shared_lookup_challenges)
//!     phase 2, per shard i:   prove under (alpha, beta)     ->  proof_i       (prove_batch_shared)
//! ```
//!
//! The verifier recomputes every binding from its proof without PCS work
//! ([`crate::shard_binding`]), recomputes `B` and the pair
//! ([`replay_shared_lookup_challenges`]), checks every shard under it
//! ([`crate::verify_batch_shared`], which returns the shard's terminal sum instead of requiring
//! it to be zero), and requires the sum over all shards to be zero.
//!
//! The hash `H` and the tree are the caller's: they belong to the concrete sponge and
//! compression function, and the aggregation tree that later recomputes `B` must use the same.
//!
//! # Soundness
//!
//! - The pair is drawn after every shard's main commitment: `B` binds every binding, and each
//!   binding fixes its shard's transcript prefix (shape, degree bits, main commitment, public
//!   values, preprocessed commitment). No trace can adapt to the pair, as in a single batch.
//! - A grind at the configured lookup difficulty guards the draw, exactly once, here.
//!   A shard transcript grinds nothing for its lookup phase.
//! - Each shard transcript absorbs the pair right after its binding. Its constraint-folding
//!   challenge, `zeta`, and the opening argument's challenges are chained to the whole set.
//! - Shards may carry different AIR subsets, so buses are numbered by name ([`BusLayout`]),
//!   not by first appearance within a batch, and the bus-offset power is fixed over the layout.
//! - Local buses are rejected: a local bus would take the same offset in every shard, letting
//!   imbalances in different shards cancel each other.
//! - Multiplicities accumulate across shards, so the `sum w_i * h_i < p` bound must hold over
//!   all shards together ([`check_shared_multiplicity_height_bound`]), not just per batch.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::{self, Debug};

use p3_challenger::GrindingChallenger;
use p3_challenger::fs::{
    DomainSeparator, FieldToFieldCodec, FieldUnit, Hierarchy, Interaction, InteractionPattern,
    Kind, Length, ProverState, VerifierState,
};
use p3_field::{ExtensionField, Field, PrimeCharacteristicRing, PrimeField64};
use p3_lookup::{
    Challenges, Kind as LookupKind, Lookup, LookupError, LookupProtocol, Lookups,
    assert_uniform_tuple_width, check_multiplicity_height_bound,
};
use thiserror::Error;

use crate::config::{Challenge, Commitment, StarkGenericConfig as SGC, Val};
use crate::transcript::{BatchShape, BatchTranscriptFailure};

/// Version byte bound into the cross-shard transcript seed.
const SHARED_VERSION: u8 = 1;

/// Protocol name of the cross-shard transcript: the `"SHRD"` domain tag of the protocol.
///
/// Distinct from the batch transcript's name, so neither can replay the other.
const SHARED_NAME: &[u8] = b"p3-batch-stark/SHRD";

/// Step label of the shard count `K`.
const SHARD_COUNT: &str = "shard_count";

/// Step label of the Merkle root `B` over the shard binding digests.
const BINDINGS_ROOT: &str = "bindings_root";

/// Step label of the grinding step guarding the shared pair.
const LOOKUP_POW: &str = "lookup_pow";

/// Step label of the shared pair's base randomness.
const LOOKUP_ALPHA: &str = "lookup_alpha";

/// Step label of the shared pair's payload combiner.
const LOOKUP_BETA: &str = "lookup_beta";

/// First element of a [`ShardBinding`] encoding: `"SBND"` as a big-endian `u32`.
///
/// Below `2^31 - 1`, so it is canonical in every supported field.
pub const SHARD_BINDING_TAG: u32 = u32::from_be_bytes(*b"SBND");

/// Second element of a [`ShardBinding`] encoding.
pub const SHARD_BINDING_VERSION: u32 = 1;

/// Everything a shard transcript absorbs before its lookup phase, plus the shape that seeds it.
///
/// The shape fixes the shard transcript's domain separator ([`BatchShape::shared_domain_separator`]);
/// the other fields are the values its first steps absorb, in order:
///
/// ```text
///     per instance:  degree bits       (degree_bits)
///     main commitment                  (main_commitment)
///     per instance:  public values     (public_values)
///     preprocessed commitment          (preprocessed_commitment, when the shape has one)
/// ```
///
/// So a binding fixes the shard transcript up to the shared pair.
///
/// The prover gets it from [`crate::commit_main`]; the verifier recomputes it from a proof with
/// [`crate::shard_binding`].
pub struct ShardBinding<SC: SGC> {
    /// The shape the shard transcript is described with.
    pub shape: BatchShape,
    /// Per-instance `log2` of the extended trace domain, in batch order.
    pub degree_bits: Vec<usize>,
    /// The batch's main trace commitment.
    pub main_commitment: Commitment<SC>,
    /// Per-instance public values, in batch order.
    pub public_values: Vec<Vec<Val<SC>>>,
    /// The batch's global preprocessed commitment, if any.
    pub preprocessed_commitment: Option<Commitment<SC>>,
}

impl<SC: SGC> ShardBinding<SC> {
    /// Canonical field-element encoding of this binding: the preimage of `binding_digest`.
    ///
    /// Every list is preceded by its length, and every integer is a canonical field element,
    /// so the encoding parses back uniquely: it is injective as long as `commitment_elements`
    /// is injective on the commitments it is given (for a fixed-height Merkle cap, flattening
    /// the cap's digests is).
    ///
    /// ```text
    ///     SHARD_BINDING_TAG, SHARD_BINDING_VERSION
    ///     n, trace_widths[0..n]
    ///     n, public_value_counts[0..n]
    ///     n, preprocessed_widths[0..n]
    ///     has_preprocessed_commitment (0/1), num_lookup_instances, lookup_pow_bits,
    ///     has_randomization_commitment (0/1), ood_pow_bits
    ///     n, degree_bits[0..n]
    ///     m, commitment_elements(main_commitment)[0..m]
    ///     n, then per instance: len, public_values[i][0..len]
    ///     0                                                    (no preprocessed commitment)
    ///   | 1, m', commitment_elements(preprocessed)[0..m']      (preprocessed commitment)
    /// ```
    ///
    /// # Panics
    ///
    /// When an integer does not fit below the field's order.
    pub fn to_field_elements(
        &self,
        commitment_elements: impl Fn(&Commitment<SC>) -> Vec<Val<SC>>,
    ) -> Vec<Val<SC>> {
        let mut out = Vec::new();
        push_usize(&mut out, SHARD_BINDING_TAG as usize);
        push_usize(&mut out, SHARD_BINDING_VERSION as usize);

        let shape = &self.shape;
        push_usizes(&mut out, &shape.trace_widths);
        push_usizes(&mut out, &shape.public_value_counts);
        push_usizes(&mut out, &shape.preprocessed_widths);
        push_usize(&mut out, usize::from(shape.has_preprocessed_commitment));
        push_usize(&mut out, shape.num_lookup_instances);
        push_usize(&mut out, shape.lookup_pow_bits);
        push_usize(&mut out, usize::from(shape.has_randomization_commitment));
        push_usize(&mut out, shape.ood_pow_bits);

        push_usizes(&mut out, &self.degree_bits);
        push_elements(&mut out, &commitment_elements(&self.main_commitment));
        push_usize(&mut out, self.public_values.len());
        for values in &self.public_values {
            push_elements(&mut out, values);
        }
        match &self.preprocessed_commitment {
            None => push_usize(&mut out, 0),
            Some(commitment) => {
                push_usize(&mut out, 1);
                push_elements(&mut out, &commitment_elements(commitment));
            }
        }
        out
    }
}

/// Append one integer as a canonical field element.
fn push_usize<F: PrimeField64>(out: &mut Vec<F>, value: usize) {
    let value = value as u64;
    assert!(
        value < F::ORDER_U64,
        "shard binding integer {value} does not fit below the field order"
    );
    out.push(F::from_u64(value));
}

/// Append a list of integers, length first.
fn push_usizes<F: PrimeField64>(out: &mut Vec<F>, values: &[usize]) {
    push_usize(out, values.len());
    for &value in values {
        push_usize(out, value);
    }
}

/// Append a list of field elements, length first.
fn push_elements<F: PrimeField64>(out: &mut Vec<F>, values: &[F]) {
    push_usize(out, values.len());
    out.extend_from_slice(values);
}

impl<SC: SGC> Clone for ShardBinding<SC> {
    fn clone(&self) -> Self {
        Self {
            shape: self.shape.clone(),
            degree_bits: self.degree_bits.clone(),
            main_commitment: self.main_commitment.clone(),
            public_values: self.public_values.clone(),
            preprocessed_commitment: self.preprocessed_commitment.clone(),
        }
    }
}

impl<SC: SGC> PartialEq for ShardBinding<SC>
where
    Commitment<SC>: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.shape == other.shape
            && self.degree_bits == other.degree_bits
            && self.main_commitment == other.main_commitment
            && self.public_values == other.public_values
            && self.preprocessed_commitment == other.preprocessed_commitment
    }
}

impl<SC: SGC> Eq for ShardBinding<SC> where Commitment<SC>: Eq {}

impl<SC: SGC> Debug for ShardBinding<SC>
where
    Commitment<SC>: Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ShardBinding")
            .field("shape", &self.shape)
            .field("degree_bits", &self.degree_bits)
            .field("main_commitment", &self.main_commitment)
            .field("public_values", &self.public_values)
            .field("preprocessed_commitment", &self.preprocessed_commitment)
            .finish()
    }
}

/// A bus set that cannot be laid out for shared lookup challenges.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum BusLayoutError {
    /// A local lookup: it would take the same offset in every shard, so imbalances in
    /// different shards could cancel each other.
    #[error("shared lookup challenges support global buses only; found a local lookup")]
    LocalLookup,
    /// Two lookups on one bus declare different payload widths, so a shorter tuple could
    /// alias a longer one.
    #[error("bus {bus:?}: tuple widths {expected} and {actual} differ")]
    BusWidthMismatch {
        /// Name of the bus carrying both widths.
        bus: String,
        /// Width seen first on this bus.
        expected: usize,
        /// Width that disagrees with it.
        actual: usize,
    },
}

/// Name-keyed bus table shared by every shard of one statement.
///
/// Bus `i` is the `i`-th name in sorted order, and the bus-offset power is the widest payload
/// over the whole table, so a bus lands on the same offset in every shard, whatever subset of
/// AIRs the shard carries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BusLayout {
    /// Bus name to payload width.
    buses: BTreeMap<String, usize>,
}

impl BusLayout {
    /// Collect every bus used by any shard.
    ///
    /// # Errors
    ///
    /// - On a local lookup.
    /// - When two lookups on one bus disagree on payload width.
    ///
    /// # Panics
    ///
    /// When one lookup's own tuples disagree on width.
    pub fn from_lookups<'a, F: Field + 'a>(
        lookups: impl IntoIterator<Item = &'a Lookup<F>>,
    ) -> Result<Self, BusLayoutError> {
        let mut buses = BTreeMap::new();
        for lookup in lookups {
            let width = assert_uniform_tuple_width(&lookup.elements, "lookup");
            let LookupKind::Global(name) = &lookup.kind else {
                return Err(BusLayoutError::LocalLookup);
            };
            let expected = *buses.entry(name.clone()).or_insert(width);
            if expected != width {
                return Err(BusLayoutError::BusWidthMismatch {
                    bus: name.clone(),
                    expected,
                    actual: width,
                });
            }
        }
        Ok(Self { buses })
    }

    /// Every bus as `(name, payload width)`, in bus-index order.
    pub fn buses(&self) -> impl Iterator<Item = (&str, usize)> {
        self.buses
            .iter()
            .map(|(name, &width)| (name.as_str(), width))
    }

    /// Number of buses.
    #[must_use]
    pub fn num_buses(&self) -> usize {
        self.buses.len()
    }

    /// The widest payload on any bus, and at least one: it fixes the bus-offset power.
    #[must_use]
    pub fn max_message_width(&self) -> usize {
        self.buses.values().copied().max().unwrap_or(1).max(1)
    }

    /// Lay one pair out per instance, as upstream's `lay_out_lookup_challenges` does, but
    /// numbering buses by this table.
    ///
    /// # Panics
    ///
    /// When a lookup is local, names a bus missing from the table, or disagrees with the
    /// table's payload width.
    fn lay_out<F, EF, L>(&self, all_lookups: &[L], alpha: EF, beta: EF) -> Vec<Vec<EF>>
    where
        F: Field,
        EF: Field,
        L: AsRef<[Lookup<F>]>,
    {
        let names: Vec<&str> = self.buses.keys().map(String::as_str).collect();
        let challenges = Challenges::new(alpha, beta, self.max_message_width(), names.len());

        //     [ prefix[bus_0], beta, prefix[bus_1], beta, ... ]
        all_lookups
            .iter()
            .map(|lookups| {
                lookups
                    .as_ref()
                    .iter()
                    .flat_map(|lookup| {
                        let width = assert_uniform_tuple_width(&lookup.elements, "lookup");
                        let LookupKind::Global(name) = &lookup.kind else {
                            panic!("shared lookup challenges support global buses only");
                        };
                        let bus = names
                            .binary_search(&name.as_str())
                            .unwrap_or_else(|_| panic!("bus {name:?} is not in the shared layout"));
                        assert_eq!(
                            self.buses[name], width,
                            "bus {name:?}: payload width differs from the shared layout",
                        );
                        [challenges.bus_prefix[bus], beta]
                    })
                    .collect()
            })
            .collect()
    }
}

/// The one LogUp challenge pair every shard is proved under, with the bus layout that expands
/// it into per-lookup challenges.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SharedLookupChallenges<EF> {
    /// Base randomness shared by every bus.
    pub alpha: EF,
    /// Payload combiner.
    pub beta: EF,
    /// Bus numbering common to all shards.
    pub layout: BusLayout,
}

impl<EF: Field> SharedLookupChallenges<EF> {
    /// Lay the pair out per instance of one shard.
    ///
    /// # Panics
    ///
    /// - When the gadget does not read exactly two challenges per lookup.
    /// - When a lookup does not fit the layout ([`BusLayout`]).
    pub(crate) fn lay_out<F, LG, L>(&self, all_lookups: &[L], lookup_gadget: &LG) -> Vec<Vec<EF>>
    where
        F: Field,
        LG: LookupProtocol,
        L: AsRef<[Lookup<F>]>,
    {
        assert_eq!(
            lookup_gadget.num_challenges(),
            2,
            "single-pair domain separation expects a two-challenge gadget"
        );
        self.layout.lay_out(all_lookups, self.alpha, self.beta)
    }
}

/// The steps of the cross-shard transcript.
///
/// ```text
///     shard_count     public    one base element        K
///     bindings_root   public    fixed: root length      B
///     lookup_pow      pow       at the configured lookup difficulty
///     lookup_alpha    challenge one extension element
///     lookup_beta     challenge one extension element
/// ```
fn shared_lookup_pattern<F, EF>(
    bindings_root_len: usize,
    lookup_pow_bits: usize,
) -> InteractionPattern
where
    F: PrimeField64,
    EF: ExtensionField<F>,
{
    let mut steps = Vec::with_capacity(5);
    steps.push(Interaction::algebra::<F, F>(
        Hierarchy::Atomic,
        Kind::Public,
        SHARD_COUNT,
        Length::Scalar,
    ));
    steps.push(Interaction::algebra::<F, F>(
        Hierarchy::Atomic,
        Kind::Public,
        BINDINGS_ROOT,
        Length::Fixed(bindings_root_len),
    ));
    // Described at every difficulty, as upstream's lookup grind is whenever its phase runs.
    steps.push(Interaction::algebra::<F, F>(
        Hierarchy::Atomic,
        Kind::Pow,
        LOOKUP_POW,
        Length::Fixed(lookup_pow_bits),
    ));
    for label in [LOOKUP_ALPHA, LOOKUP_BETA] {
        steps.push(Interaction::algebra::<F, EF>(
            Hierarchy::Atomic,
            Kind::Challenge,
            label,
            Length::Scalar,
        ));
    }
    InteractionPattern::new(steps).expect("a flat pattern is always well formed")
}

/// The domain separator of the cross-shard transcript that draws the shared pair.
///
/// Its own protocol name, so it never shares a seed with a batch transcript. The root length
/// and the grinding difficulty are in the pattern; the bus layout (count, then every bus's name
/// and width, in bus order) is in the instance label, since it decides how the pair is used.
#[must_use]
pub fn shared_lookup_domain_separator<F, EF>(
    bindings_root_len: usize,
    lookup_pow_bits: usize,
    layout: &BusLayout,
) -> DomainSeparator<FieldUnit<F>>
where
    F: PrimeField64,
    EF: ExtensionField<F>,
{
    let mut separator = DomainSeparator::new(
        SHARED_VERSION,
        SHARED_NAME,
        shared_lookup_pattern::<F, EF>(bindings_root_len, lookup_pow_bits),
    );
    separator.instance(&(layout.num_buses() as u64).to_be_bytes());
    for (name, width) in layout.buses() {
        separator.instance(name.as_bytes());
        separator.instance(&(width as u64).to_be_bytes());
    }
    separator
}

/// Encode the shard count as a canonical field element.
fn shard_count_element<F: PrimeField64>(num_shards: usize) -> F {
    assert!(num_shards > 0, "a sharded statement has at least one shard");
    let mut out = Vec::with_capacity(1);
    push_usize(&mut out, num_shards);
    out[0]
}

/// Draw the shared lookup pair for `num_shards` shards whose binding digests have Merkle root
/// `bindings_root`.
///
/// Runs a fresh transcript ([`shared_lookup_domain_separator`]): absorb `K`, absorb the root,
/// grind at [`SGC::lookup_proof_of_work_bits`], draw `alpha`, draw `beta`.
///
/// # Returns
///
/// The pair with its layout, and the grinding witness. The witness travels with the shard
/// proofs, and the verifier replays it with [`replay_shared_lookup_challenges`]. It is zero at
/// a zero difficulty.
///
/// # Panics
///
/// When `num_shards` is zero or `bindings_root` is empty.
pub fn sample_shared_lookup_challenges<SC>(
    config: &SC,
    num_shards: usize,
    bindings_root: &[Val<SC>],
    layout: BusLayout,
) -> (SharedLookupChallenges<Challenge<SC>>, Val<SC>)
where
    SC: SGC,
    SC::Challenger: GrindingChallenger<Witness = Val<SC>>,
{
    assert!(!bindings_root.is_empty(), "the bindings root is not empty");
    let bits = config.lookup_proof_of_work_bits();
    let separator = shared_lookup_domain_separator::<Val<SC>, Challenge<SC>>(
        bindings_root.len(),
        bits,
        &layout,
    );

    let mut challenger = config.initialise_challenger();
    let mut state = ProverState::new(&mut challenger, &separator);
    state.add_public_scalar::<Val<SC>, FieldToFieldCodec<Val<SC>>>(
        SHARD_COUNT,
        &shard_count_element(num_shards),
    );
    state.add_public_scalars::<Val<SC>, FieldToFieldCodec<Val<SC>>>(BINDINGS_ROOT, bindings_root);
    let witness = state.observe_pow(LOOKUP_POW, bits);
    let alpha = state
        .challenge_extension::<Val<SC>, Challenge<SC>, FieldToFieldCodec<Val<SC>>>(LOOKUP_ALPHA)
        .into_inner();
    let beta = state
        .challenge_extension::<Val<SC>, Challenge<SC>, FieldToFieldCodec<Val<SC>>>(LOOKUP_BETA)
        .into_inner();
    assert!(
        state.finalize().is_empty(),
        "the cross-shard transcript writes nothing to the wire"
    );

    (
        SharedLookupChallenges {
            alpha,
            beta,
            layout,
        },
        witness,
    )
}

/// Verifier side of [`sample_shared_lookup_challenges`]: replay the cross-shard transcript
/// with the prover's grinding witness and redraw the pair.
///
/// # Errors
///
/// - The witness misses the configured difficulty.
/// - The difficulty is zero and the witness is not zero, the one value a free search returns.
///
/// # Panics
///
/// When `num_shards` is zero or `bindings_root` is empty.
pub fn replay_shared_lookup_challenges<SC>(
    config: &SC,
    num_shards: usize,
    bindings_root: &[Val<SC>],
    layout: BusLayout,
    pow_witness: Val<SC>,
) -> Result<SharedLookupChallenges<Challenge<SC>>, BatchTranscriptFailure>
where
    SC: SGC,
    SC::Challenger: GrindingChallenger<Witness = Val<SC>>,
{
    assert!(!bindings_root.is_empty(), "the bindings root is not empty");
    let bits = config.lookup_proof_of_work_bits();
    let separator = shared_lookup_domain_separator::<Val<SC>, Challenge<SC>>(
        bindings_root.len(),
        bits,
        &layout,
    );

    let mut challenger = config.initialise_challenger();
    let mut state = VerifierState::new(&mut challenger, &separator, &[]);
    state.observe_public_scalar::<Val<SC>, FieldToFieldCodec<Val<SC>>>(
        SHARD_COUNT,
        &shard_count_element(num_shards),
    );
    state.observe_public_scalars::<Val<SC>, FieldToFieldCodec<Val<SC>>>(
        BINDINGS_ROOT,
        bindings_root,
    );

    // A zero-difficulty step absorbs and compares nothing, so the value is pinned here.
    if bits == 0 && pow_witness != Val::<SC>::ZERO {
        state.abort();
        return Err(BatchTranscriptFailure::NonCanonicalSharedLookupPowWitness);
    }
    state
        .observe_pow(LOOKUP_POW, bits, pow_witness)
        .map_err(|_| BatchTranscriptFailure::SharedLookupPowWitness { bits })?;

    let alpha = state
        .challenge_extension::<Val<SC>, Challenge<SC>, FieldToFieldCodec<Val<SC>>>(LOOKUP_ALPHA)
        .into_inner();
    let beta = state
        .challenge_extension::<Val<SC>, Challenge<SC>, FieldToFieldCodec<Val<SC>>>(LOOKUP_BETA)
        .into_inner();
    state
        .finalize()
        .expect("the cross-shard transcript reads an empty wire");

    Ok(SharedLookupChallenges {
        alpha,
        beta,
        layout,
    })
}

/// The LogUp multiplicity bound `sum_i w_i * h_i < p` taken over every instance of every
/// shard: a tuple's multiplicity accumulates across shards, so per-batch checks alone do not
/// rule out wraparound.
///
/// Each item is one shard's per-instance lookups and (un-extended) trace heights.
///
/// # Errors
///
/// When the weighted sum reaches the field characteristic.
///
/// # Panics
///
/// When a shard's lookups and heights are not aligned per AIR.
pub fn check_shared_multiplicity_height_bound<'a, F: Field + 'a>(
    shards: impl IntoIterator<Item = (&'a [Lookups<F>], &'a [usize])>,
) -> Result<(), LookupError> {
    let mut all_lookups = Vec::new();
    let mut all_heights = Vec::new();
    for (lookups, heights) in shards {
        assert_eq!(
            lookups.len(),
            heights.len(),
            "lookups and heights must be aligned per AIR"
        );
        all_lookups.extend_from_slice(lookups);
        all_heights.extend_from_slice(heights);
    }
    check_multiplicity_height_bound(&all_lookups, &all_heights)
}
