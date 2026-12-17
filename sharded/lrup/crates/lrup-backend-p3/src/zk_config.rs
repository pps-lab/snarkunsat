//! Hiding STARK configuration (`--zk`).
//!
//! Same field, permutation, and challenger as `config`, but every Merkle leaf
//! is salted (`MerkleTreeHidingMmcs`) and the FRI batch carries random
//! codewords plus a blinding polynomial per instance (`HidingFriPcs`), so
//! query openings and out-of-domain values reveal nothing about the witness.
//!
//! This alone is not zero-knowledge: each table's LogUp terminal is still
//! published unmasked (Plonky3 issue #2590; spec §1). `zk-optimized-lrup`
//! masks the terminals.
//!
//! Two RNG streams with opposite requirements:
//! - witness salts / blinding must come from OS entropy (`make_zk_config`);
//! - the preprocessed commitment is recomputed transparently by the verifier,
//!   so its salts must be a fixed public stream (`make_zk_commit_config`).

use p3_commit::ExtensionMmcs;
use p3_field::Field;
use p3_fri::{FriParameters, HidingFriPcs};
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_uni_stark::StarkConfig;
use rand::rngs::{SmallRng, SysRng};
use rand::SeedableRng;

use crate::config::{
    CAP_HEIGHT, DIGEST_ELEMS, poseidon_perm, Challenge, Challenger, Dft, MyCompress, MyHash, Val,
};

const SALT_ELEMS: usize = 4; 
const NUM_RANDOM_CODEWORDS: usize = 4;

type HidingMmcs = MerkleTreeHidingMmcs<
    <Val as Field>::Packing,
    <Val as Field>::Packing,
    MyHash,
    MyCompress,
    SmallRng,
    2,
    DIGEST_ELEMS,
    SALT_ELEMS,
>;
#[cfg(not(feature = "test-hooks"))]
type ZkValMmcs = HidingMmcs;
#[cfg(feature = "test-hooks")]
type ZkValMmcs = crate::test_hooks::CapPadMmcs<HidingMmcs>;
type ZkChallengeMmcs = ExtensionMmcs<Val, Challenge, ZkValMmcs>;
type ZkPcs = HidingFriPcs<Val, Dft, ZkValMmcs, ZkChallengeMmcs, SmallRng>;

pub type ZkConfig = StarkConfig<ZkPcs, Challenge, Challenger>;
pub type ZkPcsError = <ZkPcs as p3_commit::Pcs<Challenge, Challenger>>::Error;

fn make_zk_config_with(salt_rng: SmallRng, blind_rng: SmallRng) -> ZkConfig {
    let perm = poseidon_perm();
    let hash = MyHash::new(perm.clone());
    let compress = MyCompress::new(perm.clone());
    let val_mmcs =
        crate::test_hooks::wrap(HidingMmcs::new(hash, compress, CAP_HEIGHT, salt_rng));
    let challenge_mmcs = ZkChallengeMmcs::new(val_mmcs.clone());
    let dft = Dft::default();
    // log_blowup must be >= 2 in ZK mode: the randomization doubles the trace
    // degree, and at blowup 1 the quotient aliases on the LDE — the prover
    // then silently emits an unverifiable proof (p3-batch-stark 0.6.3 never
    // checks this). Queries drop 256 -> 128 to keep the same security level,
    // since each query now contributes log_blowup = 2 bits.
    let fri_params = FriParameters {
        log_blowup: 2,
        log_final_poly_len: 0,
        max_log_arity: 3,
        num_queries: 128,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 16,
        mmcs: challenge_mmcs,
    };
    let pcs = ZkPcs::new(dft, val_mmcs, fri_params, NUM_RANDOM_CODEWORDS, blind_rng);
    let challenger = Challenger::new(perm);
    StarkConfig::new(pcs, challenger)
}

/// Proving config: leaf salts and blinding polynomials come from OS entropy.
/// A predictable seed here would void the hiding entirely.
pub fn make_zk_config() -> ZkConfig {
    let salt_rng = SmallRng::try_from_rng(&mut SysRng).expect("OS entropy unavailable");
    let blind_rng = SmallRng::try_from_rng(&mut SysRng).expect("OS entropy unavailable");
    make_zk_config_with(salt_rng, blind_rng)
}

/// Commitment config for the preprocessed round only. The preprocessed data
/// (input-clause skeleton, range table) is public and `HidingFriPcs` pads it
/// with zero rows rather than random ones, so deterministic salts hide
/// nothing — and anything else would break the verifier's transparent
/// recomputation of the commitment.
pub fn make_zk_commit_config() -> ZkConfig {
    make_zk_config_with(
        SmallRng::seed_from_u64(0x4C525550),
        SmallRng::seed_from_u64(0x4C525550),
    )
}
