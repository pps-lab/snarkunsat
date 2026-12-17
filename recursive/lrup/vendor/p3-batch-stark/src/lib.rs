#![doc = include_str!("../README.md")]
#![no_std]

extern crate alloc;

#[cfg(any(debug_assertions, test))]
mod check_constraints;
pub mod common;
pub mod config;
pub mod error;
pub mod folder;
pub mod proof;
pub mod prover;
pub mod security;
pub mod shard;
pub mod symbolic;
pub mod terminal_mask;
pub(crate) mod transcript;
pub mod verifier;

// Re-export main types and functions for convenience
pub use common::{CommonData, ProverData, ProverOnlyData};
pub use config::{
    Challenge, Commitment, Domain, PackedChallenge, PackedVal, PcsError, PcsProof,
    StarkGenericConfig, Val,
};
pub use error::BatchVerificationError;
pub use p3_uni_stark::{OpenedValues, ProvingError, VerificationError};
pub use proof::{BatchCommitments, BatchOpenedValues, BatchProof};
pub use prover::{StarkInstance, commit_main, prove_batch, prove_batch_shared};
pub use security::num_batched_openings;
pub use shard::{
    BusLayout, BusLayoutError, ShardBinding, SharedLookupChallenges,
    check_shared_multiplicity_height_bound, replay_shared_lookup_challenges,
    sample_shared_lookup_challenges, shared_lookup_domain_separator,
};
pub use transcript::{
    BatchProverTranscript, BatchShape, BatchTranscriptFailure, BatchVerifierTranscript,
};
pub use verifier::{VerifierData, shard_binding, verify_batch, verify_batch_shared};
