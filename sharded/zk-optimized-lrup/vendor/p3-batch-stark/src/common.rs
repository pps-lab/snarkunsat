//! Shared data between batch-STARK prover and verifier.
//!
//! This module is intended to store per-instance data that is common to both
//! proving and verification, such as lookup tables and preprocessed traces.
//!
//! The preprocessed support integrates with `p3-uni-stark`'s transparent
//! preprocessed columns API, but batches all preprocessed traces into a single
//! global commitment (one matrix per instance that uses preprocessed columns).

use alloc::vec;
use alloc::vec::Vec;

use p3_air::Air;
use p3_air::symbolic::{AirLayout, SymbolicExpressionExt};
use p3_commit::Pcs;
use p3_field::{Algebra, BasedVectorSpace};
use p3_lookup::{InteractionSymbolicBuilder, Lookups};
use p3_matrix::Matrix;
use p3_uni_stark::Val;
use p3_util::log2_strict_usize;

use crate::config::{Challenge, Commitment, Domain, StarkGenericConfig as SGC};
use crate::prover::StarkInstance;
use crate::symbolic::get_log_num_quotient_chunks;
use crate::terminal_mask::BatchLogUp;

/// Per-instance metadata for a preprocessed trace that lives inside a
/// global preprocessed commitment.
#[derive(Clone)]
pub struct PreprocessedInstanceMeta {
    /// Index of this instance's preprocessed matrix inside the global [`Pcs`]
    /// commitment / prover data.
    pub matrix_index: usize,
    /// Width (number of columns) of the preprocessed trace.
    pub width: usize,
    /// Log2 of the extended trace degree for this instance's preprocessed trace.
    ///
    /// This matches the log2 of the main trace degree (with ZK padding)
    /// for that instance.
    pub degree_bits: usize,
}

/// Global preprocessed data shared by all batch-STARK instances.
///
/// This batches all per-instance preprocessed traces into a single [`Pcs`]
/// commitment, while keeping a mapping from instance index to matrix index
/// and per-matrix metadata.
pub struct GlobalPreprocessed<SC: SGC> {
    /// Single [`Pcs`] commitment to all preprocessed traces (one matrix per
    /// instance that defines preprocessed columns).
    pub commitment: Commitment<SC>,
    /// For each STARK instance, optional metadata describing its preprocessed
    /// trace inside the global commitment.
    ///
    /// `instances[i] == None` means instance `i` has no preprocessed columns.
    pub instances: Vec<Option<PreprocessedInstanceMeta>>,
    /// Mapping from preprocessed matrix index to the corresponding instance index.
    ///
    /// This allows building per-matrix opening schedules and routing opened
    /// values back to instances.
    pub matrix_to_instance: Vec<usize>,
    /// Fork (prover-committed preprocessed round): `true` when the prover
    /// committed the preprocessed traces with the PCS's ordinary `commit`
    /// (under a hiding PCS: interleaved random rows, random codeword columns,
    /// salted leaves) instead of `commit_preprocessing`, and the verifier is
    /// given the root rather than recomputing it
    /// ([`ProverData::from_airs_and_degrees_committed`],
    /// [`CommonData::from_airs_and_degrees_committed`]). The round is then
    /// read and opened like a main trace: quotient evaluation truncates the
    /// random codewords, and the opening strips (and the proof carries) their
    /// values. `false` is upstream's transparent preprocessed round.
    pub hiding: bool,
}

/// Struct storing data common to both the prover and verifier.
// TODO: Optionally cache a single challenger seed for transparent
//       preprocessed data (per-instance widths + global root), so
//       prover and verifier don't have to recompute/rehash it each run.
pub struct CommonData<SC: SGC> {
    /// Optional global preprocessed commitment shared by all instances.
    ///
    /// When `None`, no instance uses preprocessed columns.
    pub preprocessed: Option<GlobalPreprocessed<SC>>,
    /// The lookups used by each STARK instance.
    /// There is one `Lookups<Val<SC>>` per STARK instance.
    /// They are stored in the same order as the STARK instance inputs provided to `new`.
    pub lookups: Vec<Lookups<Val<SC>>>,
}

/// Prover-exclusive data not shared with the verifier.
///
/// This contains the PCS prover data for preprocessed traces, which is only
/// needed during proving.
pub struct ProverOnlyData<SC: SGC> {
    /// PCS prover data for preprocessed traces.
    ///
    /// Present only when at least one instance has preprocessed columns.
    pub preprocessed_prover_data:
        Option<<SC::Pcs as Pcs<Challenge<SC>, SC::Challenger>>::ProverData>,
}

/// Combined prover data containing both common and prover-only data.
///
/// This is a convenience struct that bundles [`CommonData`] (shared with verifier)
/// and [`ProverOnlyData`] (prover-exclusive) together.
pub struct ProverData<SC: SGC> {
    /// Data shared between prover and verifier.
    pub common: CommonData<SC>,
    /// Prover-exclusive data.
    pub prover_only: ProverOnlyData<SC>,
}

impl<SC: SGC> CommonData<SC> {
    pub const fn new(
        preprocessed: Option<GlobalPreprocessed<SC>>,
        lookups: Vec<Lookups<Val<SC>>>,
    ) -> Self {
        Self {
            preprocessed,
            lookups,
        }
    }

    /// Create [`CommonData`] with no preprocessed columns or lookups.
    ///
    /// Use this when none of your [`Air`] implementations have preprocessed columns or lookups.
    pub fn empty(num_instances: usize) -> Self {
        let lookups = vec![Lookups::default(); num_instances];
        Self {
            preprocessed: None,
            lookups,
        }
    }
}

impl<SC: SGC> ProverOnlyData<SC> {
    /// Create empty [`ProverOnlyData`] with no preprocessed prover data.
    pub const fn empty() -> Self {
        Self {
            preprocessed_prover_data: None,
        }
    }
}

impl<SC: SGC> ProverData<SC> {
    /// Create [`ProverData`] with no preprocessed columns or lookups.
    ///
    /// Use this when none of your [`Air`] implementations have preprocessed columns or lookups.
    pub fn empty(num_instances: usize) -> Self {
        Self {
            common: CommonData::empty(num_instances),
            prover_only: ProverOnlyData::empty(),
        }
    }
}

impl<SC> ProverData<SC>
where
    SC: SGC,
    Challenge<SC>: BasedVectorSpace<Val<SC>>,
{
    /// Build [`ProverData`] directly from STARK instances.
    ///
    /// This automatically:
    /// - Derives trace degrees from trace heights
    /// - Computes extended degrees (base + ZK padding)
    /// - Sets up preprocessed columns for [`Air`] implementations that define them, committing
    ///   to them in a single global [`Pcs`] commitment.
    /// - Deduces symbolic lookups from the STARKs
    ///
    /// This is a convenience function mainly used for tests.
    pub fn from_instances<A>(config: &SC, instances: &[StarkInstance<'_, SC, A>]) -> Self
    where
        SymbolicExpressionExt<Val<SC>, SC::Challenge>: Algebra<SC::Challenge>,
        A: Air<InteractionSymbolicBuilder<Val<SC>, SC::Challenge>> + Clone,
    {
        let degrees: Vec<usize> = instances.iter().map(|i| i.trace.height()).collect();
        let log_ext_degrees: Vec<usize> = degrees
            .iter()
            .map(|&d| log2_strict_usize(d) + config.is_zk())
            .collect();
        let airs: Vec<A> = instances.iter().map(|i| i.air.clone()).collect();
        Self::from_airs_and_degrees(config, &airs, &log_ext_degrees)
    }

    /// Build [`ProverData`] from [`Air`] implementations and their extended trace degree bits.
    ///
    /// # Arguments
    ///
    /// * `trace_ext_degree_bits` - Log2 of extended trace degrees (including ZK padding)
    ///
    /// # Returns
    ///
    /// Prover data containing the global preprocessed commitment (if at least
    /// one [`Air`] defines preprocessed columns) and the PCS prover data.
    pub fn from_airs_and_degrees<A>(
        config: &SC,
        airs: &[A],
        trace_ext_degree_bits: &[usize],
    ) -> Self
    where
        SymbolicExpressionExt<Val<SC>, SC::Challenge>: Algebra<SC::Challenge>,
        A: Air<InteractionSymbolicBuilder<Val<SC>, SC::Challenge>>,
    {
        let (common, prover_only) =
            build_common(config, airs, trace_ext_degree_bits, PreprocessedSource::Transparent);
        Self {
            common,
            prover_only,
        }
    }

    /// Fork (prover-committed preprocessed round): [`Self::from_airs_and_degrees`],
    /// except that the preprocessed traces are committed by `commit_config`'s
    /// PCS with its ordinary `commit` — under a hiding PCS with interleaved
    /// random rows, random codeword columns and salted leaves drawn from
    /// `commit_config`'s own randomness — instead of `commit_preprocessing`
    /// ([`GlobalPreprocessed::hiding`]). The verifier is given the root
    /// ([`CommonData::from_airs_and_degrees_committed`]).
    ///
    /// `commit_config.pcs().commit` is called exactly once, so the root is a
    /// function of the preprocessed matrices, their degrees and
    /// `commit_config`'s randomness: rebuilding `commit_config` from the same
    /// seed reproduces it.
    pub fn from_airs_and_degrees_committed<A>(
        config: &SC,
        airs: &[A],
        trace_ext_degree_bits: &[usize],
        commit_config: &SC,
    ) -> Self
    where
        SymbolicExpressionExt<Val<SC>, SC::Challenge>: Algebra<SC::Challenge>,
        A: Air<InteractionSymbolicBuilder<Val<SC>, SC::Challenge>>,
    {
        let (common, prover_only) = build_common(
            config,
            airs,
            trace_ext_degree_bits,
            PreprocessedSource::Commit(commit_config),
        );
        Self {
            common,
            prover_only,
        }
    }
}

impl<SC> CommonData<SC>
where
    SC: SGC,
    Challenge<SC>: BasedVectorSpace<Val<SC>>,
{
    /// Fork (prover-committed preprocessed round), verifier side: the common
    /// data of [`ProverData::from_airs_and_degrees_committed`] without the
    /// prover's matrices. No preprocessed trace is read (the AIRs may return
    /// `None`): every AIR with a nonzero `BaseAir::preprocessed_width` gets a
    /// matrix at its `trace_ext_degree_bits` entry, and the commitment is
    /// `root`, supplied by the caller (the statement), never recomputed.
    pub fn from_airs_and_degrees_committed<A>(
        config: &SC,
        airs: &[A],
        trace_ext_degree_bits: &[usize],
        root: Commitment<SC>,
    ) -> Self
    where
        SymbolicExpressionExt<Val<SC>, SC::Challenge>: Algebra<SC::Challenge>,
        A: Air<InteractionSymbolicBuilder<Val<SC>, SC::Challenge>>,
    {
        build_common(
            config,
            airs,
            trace_ext_degree_bits,
            PreprocessedSource::Root(root),
        )
        .0
    }
}

/// How the preprocessed round is committed (fork).
enum PreprocessedSource<'a, SC: SGC> {
    /// Upstream: `commit_preprocessing`, recomputed by the verifier.
    Transparent,
    /// Prover: `commit` under this config's PCS.
    Commit(&'a SC),
    /// Verifier: the root is given; no trace is read.
    Root(Commitment<SC>),
}

/// Upstream's `from_airs_and_degrees` body, with the committed variants (fork).
fn build_common<SC, A>(
    config: &SC,
    airs: &[A],
    trace_ext_degree_bits: &[usize],
    source: PreprocessedSource<'_, SC>,
) -> (CommonData<SC>, ProverOnlyData<SC>)
where
    SC: SGC,
    Challenge<SC>: BasedVectorSpace<Val<SC>>,
    SymbolicExpressionExt<Val<SC>, SC::Challenge>: Algebra<SC::Challenge>,
    A: Air<InteractionSymbolicBuilder<Val<SC>, SC::Challenge>>,
{
    assert_eq!(
        airs.len(),
        trace_ext_degree_bits.len(),
        "airs and trace_ext_degree_bits must have the same length"
    );

    let pcs = config.pcs();
    let is_zk = config.is_zk();

    let mut instances_meta: Vec<Option<PreprocessedInstanceMeta>> =
        Vec::with_capacity(airs.len());
    let mut matrix_to_instance: Vec<usize> = Vec::new();
    let mut domains_and_traces: Vec<(Domain<SC>, _)> = Vec::new();

    for (i, (air, &ext_db)) in airs.iter().zip(trace_ext_degree_bits.iter()).enumerate() {
        // Derive base trace degree bits from extended degree bits.
        let base_db = ext_db - is_zk;
        let degree = 1 << base_db;
        let ext_degree = 1 << ext_db;
        let domain = pcs.natural_domain_for_degree(ext_degree);
        let matrix_index = matrix_to_instance.len();

        // Fork: the verifier of a committed round reads widths only.
        let width = if let PreprocessedSource::Root(_) = source {
            let width = air.preprocessed_width();
            if width == 0 {
                instances_meta.push(None);
                continue;
            }
            width
        } else {
            let maybe_prep = air.preprocessed_trace();

            let Some(preprocessed) = maybe_prep else {
                instances_meta.push(None);
                continue;
            };

            let width = preprocessed.width();
            if width == 0 {
                instances_meta.push(None);
                continue;
            }

            assert_eq!(
                preprocessed.height(),
                degree,
                "preprocessed trace height must equal trace degree for instance {}",
                i
            );
            domains_and_traces.push((domain, preprocessed));
            width
        };
        matrix_to_instance.push(i);

        instances_meta.push(Some(PreprocessedInstanceMeta {
            matrix_index,
            width,
            degree_bits: ext_db,
        }));
    }

    let (preprocessed, preprocessed_prover_data) = if matrix_to_instance.is_empty() {
        (None, None)
    } else {
        // Fork: upstream's transparent commitment, the prover's hiding
        // commit, or (verifier of a committed round) the given root.
        let (commitment, prover_data, hiding) = match source {
            PreprocessedSource::Transparent => {
                let (c, d) = pcs.commit_preprocessing(domains_and_traces);
                (c, Some(d), false)
            }
            PreprocessedSource::Commit(commit_config) => {
                let (c, d) = commit_config.pcs().commit(domains_and_traces);
                (c, Some(d), true)
            }
            PreprocessedSource::Root(root) => (root, None, true),
        };
        (
            Some(GlobalPreprocessed {
                commitment,
                instances: instances_meta,
                matrix_to_instance,
                hiding,
            }),
            prover_data,
        )
    };

    // Build each AIR's lookups, then fold same-bus globals into shared columns.
    //
    // The budget is the largest fraction-pin degree that keeps the quotient
    // chunk count fixed, so folding only removes columns, never adds work.
    // An AIR with no spare degree gets a budget that folds nothing.
    // Prover and verifier fold deterministically, so the layout needs no exchange.
    // Fork: the masked gadget under a hiding PCS (terminal_mask.rs). Its
    // constraint degrees equal LogUpGadget's, so packing is unchanged.
    let lookup_gadget = BatchLogUp::new(SC::Pcs::ZK);
    let lookups: Vec<Lookups<Val<SC>>> = airs
        .iter()
        .map(|air| {
            let unpacked = Lookups::<Val<SC>>::from_air::<SC::Challenge, A>(air);

            // `log_chunks` fixes the quotient bucket: n_chunks = 2^log_chunks.
            let log_chunks =
                get_log_num_quotient_chunks::<Val<SC>, SC::Challenge, A, BatchLogUp>(
                    air,
                    AirLayout::from_air(air),
                    &unpacked,
                    is_zk,
                    &lookup_gadget,
                );

            // Largest fraction-pin degree still inside that bucket.
            //
            //     log2_ceil((d + is_zk).max(2) - 1) <= log_chunks
            //  => d <= 2^log_chunks + 1 - is_zk
            let budget = (1usize << log_chunks) + 1 - is_zk;
            let packed = unpacked.pack_same_bus(&lookup_gadget, budget);

            // The fold must not have moved the quotient bucket.
            debug_assert_eq!(
                get_log_num_quotient_chunks::<Val<SC>, SC::Challenge, A, BatchLogUp>(
                    air,
                    AirLayout::from_air(air),
                    &packed,
                    is_zk,
                    &lookup_gadget,
                ),
                log_chunks,
                "same-bus packing must preserve the quotient chunk count"
            );

            packed
        })
        .collect();

    (
        CommonData {
            preprocessed,
            lookups,
        },
        ProverOnlyData {
            preprocessed_prover_data,
        },
    )
}
