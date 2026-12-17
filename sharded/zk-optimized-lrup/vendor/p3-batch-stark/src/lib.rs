#![doc = include_str!("../README.md")]
#![no_std]

extern crate alloc;

#[cfg(debug_assertions)]
mod check_constraints;
pub mod common;
pub mod config;
pub mod error;
pub mod proof;
pub mod prover;
pub mod symbolic;
pub mod shard;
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
pub use p3_uni_stark::{OpenedValues, VerificationError};
pub use proof::{BatchCommitments, BatchOpenedValues, BatchProof};
pub use prover::{StarkInstance, commit_main, prove_batch, prove_batch_shared};
pub use transcript::BatchTranscript;
pub use shard::{
    BusLayout, InstanceBinding, ShardBinding, SharedLookupChallenges,
    check_shared_multiplicity_height_bound, sample_shared_lookup_challenges,
};
pub use terminal_mask::{
    BatchLogUp, BatchLookupProtocol, MaskedAir, mask_columns, mask_width, read_offset,
    with_offset_columns, zero_sum_offsets,
};
pub use verifier::{VerifierData, shard_binding, verify_batch, verify_batch_shared};
