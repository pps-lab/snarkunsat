//! Merkle cap sizes: every commitment must carry exactly `CAP_ROOTS` roots.
//!
//! p3 0.6.3 leaves the root count of a `MerkleCap` unchecked on the verifier
//! side: `MerkleCap` derives `Deserialize` (skipping `new`'s assertion),
//! `MerkleTreeMmcs::verify_batch` only compares the opened path against
//! `commit[cap_index]`, and `DuplexChallenger` absorbs every root of a cap
//! with no length prefix. Extra roots are therefore absorbed into the
//! transcript but bound by nothing else, so the transcript no longer fixes
//! where one commitment ends and the next begins: a prover can pick message
//! boundaries after seeing challenges (in the FRI commit phase each `beta` is
//! squeezed exactly at a rate-block boundary), turning round-by-round
//! soundness `T * eps` into roughly `T^2 * eps`.
//!
//! Upstream Plonky3 added the same check (`check_cap_size` in `verify_batch`,
//! error `WrongCapSize`) in 0.9.0-rc.1; no stable release has it.
//!
//! The certificate carries no preprocessed commitment: the verifier
//! recomputes it from the public AIRs, so it is honest by construction.

use p3_batch_stark::{BatchCommitments, BatchVerificationError, VerificationError};
use p3_fri::FriProof;
use p3_fri::verifier::FriError;
use p3_merkle_tree::MerkleTreeError;

use crate::config::{CAP_ROOTS, Cap};

type CapError = BatchVerificationError<FriError<MerkleTreeError, MerkleTreeError>>;

/// Reject unless every commitment of one batch proof — main, permutation,
/// quotient, random (ZK), and every FRI commit-phase commitment — has exactly
/// `CAP_ROOTS` roots.
///
/// A wrong count is reported as `MerkleTreeError::CapMismatch` wrapped the
/// way `verify_batch` would report a cap failure: as an input-MMCS error for
/// the batch commitments, a commit-phase-MMCS error for the FRI ones.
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
    let reject = |e| Err(VerificationError::InvalidOpeningArgument(e).into());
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
