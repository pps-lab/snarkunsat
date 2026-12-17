//! Shared Fiat-Shamir transcript operations for batch-STARK prover and verifier.

use alloc::vec::Vec;

use hashbrown::HashMap;
use p3_challenger::{CanObserve, FieldChallenger};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_lookup::{Challenges, Kind, Lookup, LookupTerminal, assert_uniform_tuple_width};

use crate::common::GlobalPreprocessed;
use crate::config::{Challenge, Commitment, StarkGenericConfig as SGC, Val};
use crate::shard::SharedLookupChallenges;
use crate::terminal_mask::BatchLookupProtocol;

/// Wrapper around a Fiat-Shamir challenger.
pub struct BatchTranscript<SC: SGC> {
    /// The underlying challenger.
    pub challenger: SC::Challenger,
}

impl<SC: SGC> BatchTranscript<SC> {
    /// Create a new transcript from a fresh challenger.
    pub const fn new(challenger: SC::Challenger) -> Self {
        Self { challenger }
    }

    /// Bind the instance count so the transcript cannot be reinterpreted
    /// with a different partitioning of opened values.
    pub fn observe_instance_count(&mut self, n: usize) {
        self.observe_usize(n);
    }

    /// Observe a single instance's structural binding data.
    pub fn observe_instance_binding(
        &mut self,
        log_ext_degree: usize,
        log_degree: usize,
        width: usize,
        num_quotient_chunks: usize,
    ) {
        self.observe_usize(log_ext_degree);
        self.observe_usize(log_degree);
        self.observe_usize(width);
        self.observe_usize(num_quotient_chunks);
    }

    /// Observe the main trace commitment and per-instance public values.
    pub fn observe_main<PV>(&mut self, main_commitment: &Commitment<SC>, public_values: &[PV])
    where
        PV: AsRef<[Val<SC>]>,
    {
        self.challenger.observe(main_commitment.clone());
        for pv in public_values {
            self.challenger.observe_slice(pv.as_ref());
        }
    }

    /// Observe preprocessed column widths and the optional global preprocessed commitment.
    pub fn observe_preprocessed(
        &mut self,
        preprocessed_widths: &[usize],
        preprocessed: Option<&GlobalPreprocessed<SC>>,
    ) {
        self.observe_preprocessed_commitment(
            preprocessed_widths,
            preprocessed.map(|global| &global.commitment),
        );
    }

    /// [`Self::observe_preprocessed`] over the bare commitment (fork: a
    /// [`crate::shard::ShardBinding`] keeps only the commitment).
    pub fn observe_preprocessed_commitment(
        &mut self,
        preprocessed_widths: &[usize],
        commitment: Option<&Commitment<SC>>,
    ) {
        for &w in preprocessed_widths {
            self.observe_usize(w);
        }
        if let Some(commitment) = commitment {
            self.challenger.observe(commitment.clone());
        }
    }

    /// Sample the batch's lookup challenges and lay them out per instance.
    ///
    /// # Overview
    ///
    /// - One pair is drawn for the whole batch, not one per bus.
    /// - Each bus is separated by an additive offset from that pair.
    /// - Local lookups get a unique bus, so they balance on their own.
    /// - Global lookups sharing a name get one bus, so sends and receives cancel.
    ///
    /// # Soundness
    ///
    /// - The pair is sampled after the main commitment, so the trace cannot adapt to it.
    /// - Distinct buses occupy distinct cosets, so any imbalance survives with overwhelming probability.
    ///
    /// # Returns
    ///
    /// - One challenge vector per instance.
    /// - Each lookup contributes a pair: its bus offset, then the shared combiner.
    /// - The gadget reads that pair exactly as it read its former per-lookup pair.
    /// - Fork: a masked gadget (hiding PCS, `terminal_mask.rs`) also draws the
    ///   terminal-mask challenge `gamma` right after the pair, and every AIR
    ///   with lookups gets it after its pairs.
    pub fn sample_perm_challenges<LG, L>(
        &mut self,
        all_lookups: &[L],
        lookup_gadget: &LG,
    ) -> Vec<Vec<SC::Challenge>>
    where
        LG: BatchLookupProtocol,
        L: AsRef<[Lookup<Val<SC>>]>,
    {
        // The gadget reads two challenges per lookup: a denominator base and a combiner.
        // The single-pair scheme below relies on exactly that width.
        assert_eq!(
            lookup_gadget.num_challenges(),
            2,
            "single-pair domain separation expects a two-challenge gadget"
        );

        // No lookups means no squeeze, matching a batch that never had lookups.
        let any_lookup = all_lookups.iter().any(|c| !c.as_ref().is_empty());
        if !any_lookup {
            return all_lookups.iter().map(|_| Vec::new()).collect();
        }

        // Draw the single (alpha, beta) pair for the whole batch.
        // This is the only lookup squeeze: two draws, not two per bus.
        let alpha: SC::Challenge = self.challenger.sample_algebra_element();
        let beta: SC::Challenge = self.challenger.sample_algebra_element();
        // Fork: the terminal-mask challenge, after the main commitment (which
        // binds the offsets) and before anything that depends on it.
        let gamma: Option<SC::Challenge> = lookup_gadget
            .is_masked()
            .then(|| self.challenger.sample_algebra_element());

        assign_buses_by_appearance(all_lookups).lay_out(alpha, beta, gamma)
    }

    /// Fork (sharding): bind lookup challenges squeezed outside this transcript.
    ///
    /// Takes the place of [`Self::sample_perm_challenges`] in a shard proof.
    /// The pair comes from [`crate::shard::sample_shared_lookup_challenges`],
    /// whose transcript observed every shard's pre-challenge binding, so no
    /// shard's trace can adapt to it. Observing the pair here chains this
    /// shard's later challenges (constraint folding, `zeta`, FRI) to that
    /// whole set of shards.
    ///
    /// Buses are laid out by the shared name-keyed [`crate::shard::BusLayout`],
    /// not by first appearance: shards may carry different AIR subsets, and a
    /// bus must land on the same offset in every one of them to cancel.
    ///
    /// Fork (terminal mask): a masked gadget requires the shared `gamma`
    /// (the third shared challenge) and observes it after the pair.
    pub fn observe_shared_perm_challenges<LG, L>(
        &mut self,
        shared: &SharedLookupChallenges<Challenge<SC>>,
        all_lookups: &[L],
        lookup_gadget: &LG,
    ) -> Vec<Vec<SC::Challenge>>
    where
        LG: BatchLookupProtocol,
        L: AsRef<[Lookup<Val<SC>>]>,
    {
        assert_eq!(
            lookup_gadget.num_challenges(),
            2,
            "single-pair domain separation expects a two-challenge gadget"
        );
        assert_eq!(
            shared.gamma.is_some(),
            lookup_gadget.is_masked(),
            "shared terminal-mask challenge present iff the terminals are masked"
        );
        self.challenger.observe_algebra_element(shared.alpha);
        self.challenger.observe_algebra_element(shared.beta);
        if let Some(gamma) = shared.gamma {
            self.challenger.observe_algebra_element(gamma);
        }
        shared
            .layout
            .assign(all_lookups)
            .lay_out(shared.alpha, shared.beta, shared.gamma)
    }

    /// Observe the permutation commitment and per-AIR lookup terminals,
    /// then sample the constraint-folding challenge alpha.
    pub fn observe_perm_and_sample_alpha(
        &mut self,
        perm_commitment: Option<&Commitment<SC>>,
        lookup_terminals: &[Option<LookupTerminal<Challenge<SC>>>],
    ) -> Challenge<SC> {
        if let Some(commit) = perm_commitment {
            self.challenger.observe(commit.clone());
            // Observe per-AIR lookup terminals so the verifier can check the cross-AIR sum.
            for terminal in lookup_terminals.iter().flatten() {
                self.challenger.observe_algebra_element(terminal.0);
            }
        }
        self.challenger.sample_algebra_element()
    }

    /// Observe the quotient chunks commitment.
    pub fn observe_quotient_commitment(&mut self, commitment: &Commitment<SC>) {
        self.challenger.observe(commitment.clone());
    }

    /// Observe the optional ZK randomization commitment.
    pub fn observe_random_commitment(&mut self, commitment: &Commitment<SC>) {
        self.challenger.observe(commitment.clone());
    }

    /// Sample the out-of-domain evaluation point zeta.
    pub fn sample_zeta(&mut self) -> Challenge<SC> {
        self.challenger.sample_algebra_element()
    }

    #[inline]
    pub(crate) fn observe_usize(&mut self, v: usize) {
        self.challenger
            .observe_base_as_algebra_element::<Challenge<SC>>(Val::<SC>::from_usize(v));
    }
}

/// Bus index of every lookup in a batch, and the widest payload on any bus.
pub(crate) struct BusAssignment {
    /// Per instance, per lookup: the bus that lookup sends on.
    pub(crate) bus_ids: Vec<Vec<usize>>,
    /// Number of distinct buses.
    pub(crate) num_buses: usize,
    /// Widest payload; fixes the bus-offset power.
    pub(crate) max_message_width: usize,
}

impl BusAssignment {
    /// Expand one sampled `(alpha, beta)` pair into per-instance challenges.
    ///
    /// Fork: with a terminal-mask challenge `gamma`, every instance with
    /// lookups gets it after its pairs (`terminal_mask.rs`).
    pub(crate) fn lay_out<EF: Field>(&self, alpha: EF, beta: EF, gamma: Option<EF>) -> Vec<Vec<EF>> {
        // Precompute every bus offset once from the sampled pair.
        let challenges = Challenges::new(alpha, beta, self.max_message_width, self.num_buses);

        // Lay the challenges out per instance, one pair per lookup.
        //
        //     [ prefix[bus_0], beta, prefix[bus_1], beta, ... ]
        //
        // The gadget computes `base - combined`.
        // Passing `prefix[bus]` as the base yields the domain-separated denominator.
        self.bus_ids
            .iter()
            .map(|instance_buses| {
                let mut instance: Vec<EF> = instance_buses
                    .iter()
                    .flat_map(|&bus| [challenges.bus_prefix[bus], beta])
                    .collect();
                if !instance_buses.is_empty() {
                    instance.extend(gamma);
                }
                instance
            })
            .collect()
    }
}

/// Upstream's batch-local bus assignment: global buses numbered by first
/// appearance, each local lookup on a fresh bus of its own.
fn assign_buses_by_appearance<F: Field, L: AsRef<[Lookup<F>]>>(all_lookups: &[L]) -> BusAssignment {
    // Assign each bus a global index and measure the widest payload.
    //
    // - Global buses share an index by name, so cross-instance messages cancel.
    // - Local buses take a fresh index each, so nothing else can cancel them.
    // - The widest payload fixes where the bus offset sits, one power above it.
    let mut global_index: HashMap<&str, usize> = HashMap::new();
    // Every tuple ever folded onto a given global bus must agree on width — see
    // `assert_uniform_tuple_width`'s doc for why a mismatch would let two
    // differently-shaped payloads fingerprint identically.
    let mut global_width: HashMap<&str, usize> = HashMap::new();
    let mut next_bus = 0usize;
    let mut max_message_width = 1usize;
    let bus_ids: Vec<Vec<usize>> = all_lookups
        .iter()
        .map(|contexts| {
            contexts
                .as_ref()
                .iter()
                .map(|ctx| {
                    // A lookup's own tuples must already agree on width, and its
                    // payload width feeds the bus-offset power below.
                    let ctx_width = assert_uniform_tuple_width(&ctx.elements, "lookup");
                    max_message_width = max_message_width.max(ctx_width);

                    match &ctx.kind {
                        Kind::Global(name) => {
                            let id = *global_index.entry(name).or_insert_with(|| {
                                let id = next_bus;
                                next_bus += 1;
                                id
                            });
                            let expected = *global_width.entry(name).or_insert(ctx_width);
                            assert_eq!(
                                expected, ctx_width,
                                "bus {name:?}: tuple widths {expected} and {ctx_width} \
                                 differ; every interaction sharing a bus must use the \
                                 same payload width, or a shorter tuple can alias a \
                                 longer one",
                            );
                            id
                        }
                        Kind::Local => {
                            let id = next_bus;
                            next_bus += 1;
                            id
                        }
                    }
                })
                .collect()
        })
        .collect();

    BusAssignment {
        bus_ids,
        num_buses: next_bus,
        max_message_width,
    }
}
