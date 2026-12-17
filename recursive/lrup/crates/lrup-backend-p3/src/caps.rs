//! Merkle cap sizes: every commitment must carry exactly `CAP_ROOTS` roots.
//!
//! The gap (p3 0.6.3): `MerkleCap` derives `Deserialize` (skipping `new`'s
//! assertion), `MerkleTreeMmcs::verify_batch` only compared the opened path
//! against `commit[cap_index]`, and `DuplexChallenger` absorbs every root of
//! a cap with no length prefix. Extra roots were therefore absorbed into the
//! transcript but bound by nothing else, so the transcript no longer fixed
//! where one commitment ends and the next begins: a prover could pick message
//! boundaries after seeing challenges (in the FRI commit phase each `beta` is
//! squeezed exactly at a rate-block boundary), turning round-by-round
//! soundness `T * eps` into roughly `T^2 * eps`.
//!
//! p3 0.9.0-rc.2 closes the gap itself, but only at query time.
//! `MerkleTreeMmcs::check_cap_size` (p3-merkle-tree `src/mmcs/mod.rs:250`)
//! rejects a cap whose root count differs from what the opened dimensions
//! and cap height produce (`MerkleTreeError::WrongCapSize`). Both MMCS entry
//! points run it before any hashing: `verify_batch` (`mmcs/batch.rs:178`)
//! and `verify_batch_pruned` (`mmcs/mod.rs:941`), which is what
//! `verify_multi_batch` calls (`mmcs/batch.rs:298`). The hiding MMCS
//! delegates to the inner tree (`hiding_mmcs.rs:215, 306`). Every commitment
//! this module checks reaches it on every accepting path:
//!
//! - main, permutation, quotient and the ZK randomization commitment are
//!   rounds of the PCS opening argument (p3-batch-stark
//!   `verifier/mod.rs::commitments_with_opening_points`), and `open_inputs`
//!   (p3-fri `verifier.rs:1093`) requires one opening per round (`:1113`) and
//!   calls the input MMCS's `verify_multi_batch` for every round (`:1210`);
//! - every FRI commit-phase commitment: their count is pinned to the fold
//!   schedule (p3-fri `transcript.rs:479`), and `verify_fri` calls the FRI
//!   MMCS's `verify_multi_batch` for every round (`verifier.rs:792-819`).
//!
//! Those calls come after the transcript has absorbed the commitment (the
//! batch transcript absorbs main/permutation/quotient/random before `zeta`,
//! and `commit_rounds` absorbs each FRI commitment before its `beta`). A
//! wrong root count is still always rejected, so no accepted proof has one,
//! but this module keeps the stronger property of rejecting before anything
//! is absorbed: a padded main cap would otherwise also enter a shard binding,
//! the binding tree and the cross-shard transcript before its shard fails.
//!
//! The certificate carries no preprocessed commitment: the verifier
//! recomputes it from the public AIRs, so it is honest by construction.

use p3_batch_stark::BatchCommitments;
use p3_fri::FriProof;
use p3_fri::verifier::FriError;
use p3_merkle_tree::MerkleTreeError;
use p3_uni_stark::VerificationError;

use crate::config::{CAP_ROOTS, Cap};

type CapError = VerificationError<FriError<MerkleTreeError, MerkleTreeError>>;

/// Reject unless every commitment of one batch proof — main, permutation,
/// quotient, random (ZK), and every FRI commit-phase commitment — has exactly
/// `CAP_ROOTS` roots.
///
/// A wrong count is reported as `MerkleTreeError::CapMismatch` wrapped the
/// way the verifier reports a cap failure: as an input-MMCS error for the
/// batch commitments, a commit-phase-MMCS error for the FRI ones.
pub(crate) fn check_cap_sizes<M, W, I>(
    commitments: &BatchCommitments<Cap>,
    fri: &FriProof<crate::Challenge, M, W, I>,
) -> Result<(), CapError>
where
    M: p3_commit::Mmcs<crate::Challenge, Commitment = Cap>,
{
    if crate::test_hooks::cap_check_disabled() {
        return Ok(());
    }
    let reject = |e| Err(VerificationError::InvalidOpeningArgument(e));
    let batch = [
        Some(&commitments.main),
        commitments.permutation.as_ref(),
        Some(&commitments.quotient_chunks),
        commitments.random.as_ref(),
    ];
    if batch.into_iter().flatten().any(|c| c.num_roots() != CAP_ROOTS) {
        return reject(FriError::InputError(MerkleTreeError::CapMismatch));
    }
    if fri.commit_phase_commits.iter().any(|c| c.num_roots() != CAP_ROOTS) {
        return reject(FriError::CommitPhaseMmcsError(MerkleTreeError::CapMismatch));
    }
    Ok(())
}
