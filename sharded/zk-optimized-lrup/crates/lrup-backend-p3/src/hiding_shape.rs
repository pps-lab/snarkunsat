//! Hidden openings of the hiding PCS: every opened point must carry exactly
//! `NUM_RANDOM_CODEWORDS` hidden values (none in the preprocessed round).
//!
//! Under `HidingFriPcs` the opening proof is `(hidden, fri)`: `hidden` holds,
//! per round, per matrix, per point, the evaluations of the random codewords
//! that the prover stripped from the public opened values. p3 0.6.3's
//! `HidingFriPcs::verify` checks that the round, matrix and point *counts*
//! of `hidden` match the openings the verifier builds, then appends every
//! hidden vector to its public one whatever its *length*.
//! `TwoAdicFriPcs::verify` absorbs each merged vector into the challenger
//! (`observe_algebra_slice`, no length prefix) before FRI's batching
//! challenge and only then derives the matrix widths from the merged
//! lengths. So the prover chooses how many field elements each opening
//! contributes to the transcript: as with extra Merkle-cap roots
//! (`caps.rs`), the transcript no longer fixes message boundaries. Nothing
//! else pins the count: a finished certificate edited after the fact
//! changes every later challenge and fails the query proof-of-work, but
//! the MMCS only checks the merged widths against what the prover itself
//! committed, so a prover committing another number of random codewords
//! is bound by nothing on the verifier's side (only the preprocessed
//! commitment, which the verifier recomputes, would catch it there).
//!
//! [`check_hidden_openings`] fixes the whole nesting from the verifier's own
//! data (AIRs and `CommonData`, never the proof), in the order
//! `verify_batch_inner` builds its opening rounds:
//!
//! | round | matrices | points per matrix | hidden values per point |
//! |---|---|---|---|
//! | random | one per instance | 1 (`zeta`) | `NUM_RANDOM_CODEWORDS` |
//! | main | one per instance | 2 if the AIR reads the next row, else 1 | `NUM_RANDOM_CODEWORDS` |
//! | quotient | `2^(log_num_quotient_chunks + 1)` per instance | 1 | `NUM_RANDOM_CODEWORDS` |
//! | preprocessed (if any instance has one) | one per preprocessed instance | 2 if the AIR reads preprocessed next row, else 1 | `NUM_RANDOM_CODEWORDS` (prover-committed, ZK) or 0 (transparent) |
//! | permutation (if any instance has lookups) | one per instance with lookups | 2 | `NUM_RANDOM_CODEWORDS` |
//!
//! In ZK mode the preprocessed round is T_input's skeleton, committed by the
//! prover like a main trace (`com_F`; the fork's
//! `GlobalPreprocessed::hiding`), so it carries `NUM_RANDOM_CODEWORDS`
//! hidden values per point like every other round. A transparent
//! preprocessed round (`hiding = false`, `commit_preprocessing`) would carry
//! none: `open_with_preprocessing` strips nothing from round
//! `PREPROCESSED_TRACE_IDX` (3 under ZK) then. ZK shards without T_input
//! have no preprocessed round.
//!
//! Errors use p3's own vocabulary, wrapped as `verify_batch` would report a
//! PCS failure (`VerificationError::InvalidOpeningArgument`): the three
//! `HidingRandomOpening*CountMismatch` variants for counts (what
//! `HidingFriPcs::verify` itself would say), and
//! `PointEvaluationCountMismatch { batch: round, matrix, point, expected, got }`
//! for a hidden vector of the wrong length, with `expected` the hidden
//! count (`NUM_RANDOM_CODEWORDS`, or 0); the late FRI-side error of the
//! same name reports the full row width instead.

use p3_air::Air;
use p3_air::symbolic::AirLayout;
use p3_batch_stark::symbolic::get_log_num_quotient_chunks;
use p3_batch_stark::{BatchLogUp, CommonData, VerificationError};
use p3_fri::verifier::FriError;
use p3_lookup::InteractionSymbolicBuilder;

use crate::ZkProveVerifyError;
use crate::config::{Challenge, Val};
use crate::zk_config::{NUM_RANDOM_CODEWORDS, ZkConfig};

/// One opening round as the verifier builds it.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct HiddenRound {
    /// Hidden values per opened point.
    pub values_per_point: usize,
    /// Opening points of each matrix, in commit order.
    pub points: Vec<usize>,
}

/// The nesting of the hidden openings the verifier expects for a batch over
/// `airs` (module docs).
pub(crate) fn expected_hidden_shape<A>(
    airs: &[A],
    common: &CommonData<ZkConfig>,
) -> Vec<HiddenRound>
where
    A: Air<InteractionSymbolicBuilder<Val, Challenge>>,
{
    let gadget = BatchLogUp::new(true);
    let preprocessed_width = |i: usize| {
        common
            .preprocessed
            .as_ref()
            .and_then(|g| g.instances[i].as_ref().map(|m| m.width))
            .unwrap_or(0)
    };
    let next_row = |reads_next: bool| if reads_next { 2 } else { 1 };
    let random = |points| HiddenRound {
        values_per_point: NUM_RANDOM_CODEWORDS,
        points,
    };

    let mut rounds = vec![
        random(vec![1; airs.len()]),
        random(
            airs.iter()
                .map(|air| next_row(!air.main_next_row_columns().is_empty()))
                .collect(),
        ),
    ];

    // Same derivation as `check_shape` (is_zk = 1 doubles the chunk count).
    let mut quotient = Vec::new();
    for (i, air) in airs.iter().enumerate() {
        let layout = AirLayout {
            preprocessed_width: preprocessed_width(i),
            main_width: air.width(),
            num_public_values: air.num_public_values(),
            num_periodic_columns: air.num_periodic_columns(),
            ..Default::default()
        };
        let log_chunks = get_log_num_quotient_chunks::<Val, Challenge, A, BatchLogUp>(
            air,
            layout,
            &common.lookups[i],
            1,
            &gadget,
        );
        quotient.extend(std::iter::repeat_n(1, 1 << (log_chunks + 1)));
    }
    rounds.push(random(quotient));

    if let Some(global) = &common.preprocessed {
        rounds.push(HiddenRound {
            values_per_point: if global.hiding { NUM_RANDOM_CODEWORDS } else { 0 },
            points: global
                .matrix_to_instance
                .iter()
                .map(|&i| next_row(!airs[i].preprocessed_next_row_columns().is_empty()))
                .collect(),
        });
    }

    let with_lookups = common.lookups.iter().filter(|l| !l.is_empty()).count();
    if with_lookups > 0 {
        rounds.push(random(vec![2; with_lookups]));
    }
    rounds
}

/// Reject unless `hidden` (the first half of a ZK opening proof) nests
/// exactly as [`expected_hidden_shape`] says: round, matrix and point
/// counts, and the number of hidden values at every point. Call before any
/// transcript work.
pub(crate) fn check_hidden_openings<A>(
    airs: &[A],
    common: &CommonData<ZkConfig>,
    hidden: &[Vec<Vec<Vec<Challenge>>>],
) -> Result<(), ZkProveVerifyError>
where
    A: Air<InteractionSymbolicBuilder<Val, Challenge>>,
{
    if crate::test_hooks::hidden_check_disabled() {
        return Ok(());
    }
    let reject = |e| Err(VerificationError::InvalidOpeningArgument(e).into());
    let expected = expected_hidden_shape(airs, common);
    if hidden.len() != expected.len() {
        return reject(FriError::HidingRandomOpeningRoundCountMismatch {
            expected: expected.len(),
            got: hidden.len(),
        });
    }
    for (round, (want, got)) in expected.iter().zip(hidden).enumerate() {
        if got.len() != want.points.len() {
            return reject(FriError::HidingRandomOpeningMatrixCountMismatch {
                round,
                expected: want.points.len(),
                got: got.len(),
            });
        }
        for (matrix, (&points, got)) in want.points.iter().zip(got).enumerate() {
            if got.len() != points {
                return reject(FriError::HidingRandomOpeningPointCountMismatch {
                    round,
                    matrix,
                    expected: points,
                    got: got.len(),
                });
            }
            for (point, values) in got.iter().enumerate() {
                if values.len() != want.values_per_point {
                    return reject(FriError::PointEvaluationCountMismatch {
                        batch: round,
                        matrix,
                        point,
                        expected: want.values_per_point,
                        got: values.len(),
                    });
                }
            }
        }
    }
    Ok(())
}
