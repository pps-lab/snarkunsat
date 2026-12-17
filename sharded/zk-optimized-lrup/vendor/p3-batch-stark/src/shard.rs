//! Fork addition: one statement proved as several batch proofs ("shards")
//! that share a single LogUp challenge pair.
//!
//! # Protocol
//!
//! 1. Commit every shard's main traces ([`crate::commit_main`]) and keep only
//!    each shard's [`ShardBinding`].
//! 2. Squeeze one `(alpha, beta)` from a transcript that observes every
//!    binding ([`sample_shared_lookup_challenges`]); under a hiding PCS also
//!    the terminal-mask `gamma` (`terminal_mask.rs`).
//! 3. Prove each shard under that pair ([`crate::prove_batch_shared`]). The
//!    shard's own transcript replays its binding, then observes the pair, so
//!    its later challenges are chained to all shards.
//! 4. The verifier recomputes the bindings from the shard proofs
//!    ([`crate::shard_binding`]), re-derives the pair, checks each shard
//!    without the per-batch terminal-sum test
//!    ([`crate::verify_batch_shared`], which returns the shard's terminal sum
//!    instead), and requires the sum over all shards to be zero.
//!
//! # Soundness
//!
//! - The pair is squeezed after every shard's main commitment, so no trace
//!   can adapt to it — the same argument as the single-batch case.
//! - Shards may carry different AIR subsets, so buses are numbered by name
//!   ([`BusLayout`]), not by first appearance within a batch.
//! - Local buses are rejected: a local bus would take the same offset in every
//!   shard, letting imbalances in different shards cancel.
//! - Multiplicities accumulate across shards, so the `sum w_i * h_i < p` bound
//!   must hold over all shards together
//!   ([`check_shared_multiplicity_height_bound`]), not just per batch.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use hashbrown::HashMap;
use p3_challenger::FieldChallenger;
use p3_commit::Pcs;
use p3_field::{Field, PrimeField};
use p3_lookup::{
    Kind, Lookup, LookupError, Lookups, assert_uniform_tuple_width,
    check_multiplicity_height_bound,
};

use crate::config::{Challenge, Commitment, StarkGenericConfig as SGC, Val};
use crate::transcript::{BatchTranscript, BusAssignment};

/// Domain tag opening the cross-shard transcript ("SHRD"), so it can never
/// replay the opening of a single batch transcript.
const SHARD_TRANSCRIPT_TAG: usize = 0x5348_5244;

/// One instance's structural data, as the batch transcript observes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InstanceBinding {
    /// `log2` of the extended (ZK-blinded) trace domain.
    pub log_ext_degree: usize,
    /// `log2` of the trace height.
    pub log_degree: usize,
    /// Main trace width.
    pub width: usize,
    /// Quotient chunk count, including the ZK doubling.
    pub num_quotient_chunks: usize,
}

/// Everything a batch transcript observes before its lookup challenges.
///
/// The prover produces this from [`crate::commit_main`]; the verifier
/// recomputes it from a proof with [`crate::shard_binding`]. Both feed it to
/// [`sample_shared_lookup_challenges`].
pub struct ShardBinding<SC: SGC> {
    /// Per-instance structural data, in batch order.
    pub instances: Vec<InstanceBinding>,
    /// The batch's main trace commitment.
    pub main_commitment: Commitment<SC>,
    /// Per-instance public values, in batch order.
    pub public_values: Vec<Vec<Val<SC>>>,
    /// Per-instance preprocessed widths (0 when absent).
    pub preprocessed_widths: Vec<usize>,
    /// The batch's global preprocessed commitment, if any.
    pub preprocessed_commitment: Option<Commitment<SC>>,
}

impl<SC: SGC> ShardBinding<SC> {
    /// Replay the batch transcript up to (not including) its lookup challenges.
    pub(crate) fn observe(&self, transcript: &mut BatchTranscript<SC>) {
        transcript.observe_instance_count(self.instances.len());
        for inst in &self.instances {
            transcript.observe_instance_binding(
                inst.log_ext_degree,
                inst.log_degree,
                inst.width,
                inst.num_quotient_chunks,
            );
        }
        transcript.observe_main(&self.main_commitment, &self.public_values);
        transcript.observe_preprocessed_commitment(
            &self.preprocessed_widths,
            self.preprocessed_commitment.as_ref(),
        );
    }
}

/// Name-keyed bus table shared by every shard of one statement.
///
/// Bus `i` is the `i`-th name in sorted order, and the bus-offset power is the
/// widest payload over the whole table, so the layout is identical in every
/// shard whatever subset of AIRs it carries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BusLayout {
    /// Bus name to payload width.
    buses: BTreeMap<String, usize>,
}

impl BusLayout {
    /// Collect every bus used by any shard.
    ///
    /// # Panics
    ///
    /// - On a local lookup (see the module soundness notes).
    /// - When two lookups on one bus disagree on payload width.
    pub fn from_lookups<'a, F: Field + 'a>(
        lookups: impl IntoIterator<Item = &'a Lookup<F>>,
    ) -> Self {
        let mut buses = BTreeMap::new();
        for lookup in lookups {
            let width = assert_uniform_tuple_width(&lookup.elements, "lookup");
            match &lookup.kind {
                Kind::Global(name) => {
                    let expected = *buses.entry(name.clone()).or_insert(width);
                    assert_eq!(
                        expected, width,
                        "bus {name:?}: tuple widths {expected} and {width} differ; every \
                         interaction sharing a bus must use the same payload width",
                    );
                }
                Kind::Local => panic!(
                    "shared-challenge proving supports global buses only: a local bus \
                     would take the same offset in every shard, so imbalances in \
                     different shards could cancel"
                ),
            }
        }
        Self { buses }
    }

    /// Number each lookup of one batch against this table.
    ///
    /// # Panics
    ///
    /// When a lookup is local, names a bus missing from the table, or
    /// disagrees with the table's payload width.
    pub(crate) fn assign<F: Field, L: AsRef<[Lookup<F>]>>(&self, all_lookups: &[L]) -> BusAssignment {
        let index: HashMap<&str, usize> = self
            .buses
            .keys()
            .enumerate()
            .map(|(i, name)| (name.as_str(), i))
            .collect();
        let bus_ids = all_lookups
            .iter()
            .map(|lookups| {
                lookups
                    .as_ref()
                    .iter()
                    .map(|lookup| {
                        let width = assert_uniform_tuple_width(&lookup.elements, "lookup");
                        let Kind::Global(name) = &lookup.kind else {
                            panic!("shared-challenge proving supports global buses only");
                        };
                        let bus = *index
                            .get(name.as_str())
                            .unwrap_or_else(|| panic!("bus {name:?} is not in the shared layout"));
                        assert_eq!(
                            self.buses[name], width,
                            "bus {name:?}: payload width differs from the shared layout",
                        );
                        bus
                    })
                    .collect()
            })
            .collect();
        BusAssignment {
            bus_ids,
            num_buses: self.buses.len(),
            max_message_width: self.buses.values().copied().max().unwrap_or(1).max(1),
        }
    }
}

/// The one LogUp challenge pair every shard is proved under, with the bus
/// layout that expands it into per-lookup challenges.
#[derive(Clone, Debug)]
pub struct SharedLookupChallenges<EF> {
    /// Base randomness shared by every bus.
    pub alpha: EF,
    /// Payload combiner.
    pub beta: EF,
    /// Fork (terminal mask, hiding PCS only): the third shared challenge,
    /// `terminal_i = bus_sum_i + gamma * d_i` in every shard, with the offsets
    /// summing to zero over all shards' lookup AIRs (`terminal_mask.rs`).
    /// `None` for a PCS that does not hide.
    pub gamma: Option<EF>,
    /// Bus numbering common to all shards.
    pub layout: BusLayout,
}

/// Squeeze the shared lookup challenges from every shard's binding, in shard
/// order.
pub fn sample_shared_lookup_challenges<SC: SGC>(
    config: &SC,
    bindings: &[ShardBinding<SC>],
    layout: BusLayout,
) -> SharedLookupChallenges<Challenge<SC>> {
    let mut transcript = BatchTranscript::<SC>::new(config.initialise_challenger());
    transcript.observe_usize(SHARD_TRANSCRIPT_TAG);
    transcript.observe_usize(bindings.len());
    for binding in bindings {
        binding.observe(&mut transcript);
    }
    let alpha = transcript.challenger.sample_algebra_element();
    let beta = transcript.challenger.sample_algebra_element();
    // Fork (terminal mask): squeezed after every shard's main commitment,
    // which binds every shard's offsets.
    let gamma = SC::Pcs::ZK.then(|| transcript.challenger.sample_algebra_element());
    SharedLookupChallenges {
        alpha,
        beta,
        gamma,
        layout,
    }
}

/// The LogUp multiplicity bound `sum_i w_i * h_i < p` taken over every
/// instance of every shard: a tuple's multiplicity accumulates across shards,
/// so per-batch checks alone do not rule out wraparound.
///
/// Each item is one shard's per-instance lookups and trace heights.
pub fn check_shared_multiplicity_height_bound<'a, F: PrimeField + 'a>(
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

/// Which lookup challenges a batch proof is built (or checked) under.
#[derive(Clone, Copy)]
pub(crate) enum LookupChallengeSource<'a, EF> {
    /// Squeeze a fresh pair from the batch's own transcript (upstream).
    Sample,
    /// Observe a pair shared by every shard of one statement.
    Shared(&'a SharedLookupChallenges<EF>),
}
