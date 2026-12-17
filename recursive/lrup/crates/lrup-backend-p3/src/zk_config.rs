//! Zero-knowledge STARK configuration.
//!
//! Same field, permutation, and challenger as `config`, but every Merkle leaf
//! is salted (`MerkleTreeHidingMmcs`) and the FRI batch carries random
//! codewords plus a blinding polynomial per instance (`HidingFriPcs`), so
//! query openings and out-of-domain values reveal nothing about the witness.
//!
//! Not proven-128: its FRI parameters below have not
//! been re-derived for the hiding rate, and the recursion pipeline does not
//! use this config (its zero knowledge comes from the outer wrap).
//!
//! Two RNG streams with opposite requirements:
//! - witness salts / blinding must come from OS entropy (`make_zk_config`);
//! - the preprocessed commitment is recomputed transparently by the verifier,
//!   so its salts must be a fixed public stream (`make_zk_commit_config`).
//!
//! Both are ChaCha20 (`chacha20::ChaCha20Rng`): p3 0.9 bounds the hiding
//! MMCS's and PCS's generators by `CryptoRng`, which `SmallRng` is not. The
//! portable ChaCha20 stream (not `StdRng`, whose algorithm rand may change)
//! keeps the deterministic preprocessed commitment stable across rand
//! releases.

use chacha20::ChaCha20Rng;
use p3_commit::ExtensionMmcs;
use p3_field::Field;
use p3_fri::{FriParameters, HidingFriPcs};
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_uni_stark::StarkConfig;
use rand::SeedableRng;
use rand::rngs::SysRng;

use crate::config::{
    CAP_HEIGHT, Challenge, Challenger, DIGEST_ELEMS, Dft, MyCompress, MyHash, Val, poseidon_perm,
};

const SALT_ELEMS: usize = 4;
/// At least the extension degree (3), which `HidingFriPcs` checks.
const NUM_RANDOM_CODEWORDS: usize = 4;

type ZkRng = ChaCha20Rng;

/// FRI queries of the ZK config.
const ZK_NUM_QUERIES: usize = 128;

/// The shortest table the ZK config can commit. p3 0.9's `HidingFriPcs`
/// refuses any matrix whose mask height is below its hiding budget
/// `2 * (num_queries + D * points)` (p3-fri `hiding_pcs.rs`,
/// `hiding_budget`), with at most 2 opening points per matrix (`zeta` and
/// its next-row shift) here: `2 * (128 + 3 * 2) = 268`, so 512 rows.
pub(crate) const ZK_MIN_HEIGHT: usize = (2
    * (ZK_NUM_QUERIES + <Challenge as p3_field::BasedVectorSpace<Val>>::DIMENSION * 2))
    .next_power_of_two();

type HidingMmcs = MerkleTreeHidingMmcs<
    <Val as Field>::Packing,
    <Val as Field>::Packing,
    MyHash,
    MyCompress,
    ZkRng,
    2,
    DIGEST_ELEMS,
    SALT_ELEMS,
>;
#[cfg(not(feature = "test-hooks"))]
type ZkValMmcs = HidingMmcs;
#[cfg(feature = "test-hooks")]
type ZkValMmcs = crate::test_hooks::CapPadMmcs<HidingMmcs>;
type ZkChallengeMmcs = ExtensionMmcs<Val, Challenge, ZkValMmcs>;
type ZkPcs = HidingFriPcs<Val, Dft, ZkValMmcs, ZkChallengeMmcs, ZkRng>;

pub type ZkConfig = StarkConfig<ZkPcs, Challenge, Challenger>;
pub type ZkPcsError = <ZkPcs as p3_commit::Pcs<Challenge, Challenger>>::Error;

fn make_zk_config_with(salt_rng: ZkRng, blind_rng: ZkRng) -> ZkConfig {
    let perm = poseidon_perm();
    let hash = MyHash::new(perm.clone());
    let compress = MyCompress::new(perm.clone());
    let val_mmcs =
        crate::test_hooks::wrap(HidingMmcs::new(hash, compress, CAP_HEIGHT, salt_rng));
    // Cloning a hiding MMCS forks its generator (a fresh seed drawn from it),
    // so the FRI MMCS never reuses the input MMCS's salt stream.
    let challenge_mmcs = ZkChallengeMmcs::new(val_mmcs.clone());
    let dft = Dft::default();
    // log_blowup must be >= 2 in ZK mode: the randomization doubles the trace
    // degree, and at blowup 1 the quotient aliases on the LDE. 128
    // queries, since each query contributes more bits at the higher blowup.
    let fri_params = FriParameters {
        log_blowup: 2,
        log_final_poly_len: 0,
        max_log_arity: 3,
        num_queries: ZK_NUM_QUERIES,
        batch_proof_of_work_bits: 0,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 16,
        mmcs: challenge_mmcs,
    };
    let pcs = ZkPcs::new(dft, val_mmcs, fri_params, NUM_RANDOM_CODEWORDS, blind_rng);
    let challenger = Challenger::new(perm);
    StarkConfig::new(pcs, challenger)
        .with_lookup_proof_of_work_bits(0)
        .with_ood_proof_of_work_bits(0)
}

/// Proving config: leaf salts and blinding polynomials come from OS entropy.
/// A predictable seed here would void the hiding entirely.
pub fn make_zk_config() -> ZkConfig {
    let salt_rng = ZkRng::try_from_rng(&mut SysRng).expect("OS entropy unavailable");
    let blind_rng = ZkRng::try_from_rng(&mut SysRng).expect("OS entropy unavailable");
    make_zk_config_with(salt_rng, blind_rng)
}

/// Commitment config for the preprocessed round only. The preprocessed data
/// (input-clause skeleton, range table) is public and `HidingFriPcs` pads it
/// with zero rows rather than random ones, so deterministic salts hide
/// nothing — and anything else would break the verifier's transparent
/// recomputation of the commitment.
pub fn make_zk_commit_config() -> ZkConfig {
    make_zk_config_with(
        ZkRng::seed_from_u64(0x4C525550),
        ZkRng::seed_from_u64(0x4C525550),
    )
}
