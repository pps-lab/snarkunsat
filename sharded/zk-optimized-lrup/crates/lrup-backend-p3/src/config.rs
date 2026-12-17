use p3_challenger::DuplexChallenger;
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_field::Field;
use p3_field::extension::CubicTrinomialExtensionField;
use p3_fri::{FriParameters, TwoAdicFriPcs};
use p3_goldilocks::{Goldilocks, Poseidon2Goldilocks};
use p3_merkle_tree::MerkleTreeMmcs;
use p3_symmetric::{PaddingFreeSponge, TruncatedPermutation};
use p3_uni_stark::StarkConfig;
use rand::rngs::SmallRng;
use rand::SeedableRng;

pub type Val = Goldilocks;
/// Degree-3 trinomial extension F_p[x]/(x^3 - x - 1), |K| = p^3 ~ 2^192
/// (spec-v4.1 §1). LogUp running sums, FRI folding, DEEP and OOD challenges
/// live here. Shared with `zk_config`. Under unique decoding every
/// field-size soundness term stays below 2^-148 (spec-v4.1 §1); the degree-5
/// binomial extension (x^5 - 3) would buy nothing at 128 bits and cost 5/3
/// the width of every LogUp column.
pub type Challenge = CubicTrinomialExtensionField<Val>;
/// Poseidon2 width 12: a 6-element rate and a 6-element capacity, so a
/// digest is 6 Goldilocks elements (~384 bits).
pub(crate) type Perm = Poseidon2Goldilocks<12>;
/// Digest length in Goldilocks elements, shared by every MMCS built on
/// `MyHash`/`MyCompress` (including the ZK one).
pub(crate) const DIGEST_ELEMS: usize = 6;
pub(crate) type MyHash = PaddingFreeSponge<Perm, 12, 6, DIGEST_ELEMS>;
pub(crate) type MyCompress = TruncatedPermutation<Perm, 2, DIGEST_ELEMS, 12>;

/// Merkle cap height of every MMCS (trace, quotient, FRI commit phase, and
/// the ZK hiding MMCS): each commitment is a single root. The verifier
/// enforces exactly [`CAP_ROOTS`] roots per commitment (`caps.rs`).
pub(crate) const CAP_HEIGHT: usize = 0;
/// Roots in an honest commitment. Equal to `1 << CAP_HEIGHT` because every
/// committed tree has at least `2^CAP_HEIGHT` leaves (trivially at height 0).
pub(crate) const CAP_ROOTS: usize = 1 << CAP_HEIGHT;

/// One Merkle commitment: a cap of `CAP_ROOTS` digests.
pub(crate) type Cap = p3_symmetric::MerkleCap<Val, [Val; DIGEST_ELEMS]>;

type MerkleMmcs = MerkleTreeMmcs<
    <Val as Field>::Packing,
    <Val as Field>::Packing,
    MyHash,
    MyCompress,
    2,
    DIGEST_ELEMS,
>;
#[cfg(not(feature = "test-hooks"))]
type ValMmcs = MerkleMmcs;
#[cfg(feature = "test-hooks")]
type ValMmcs = crate::test_hooks::CapPadMmcs<MerkleMmcs>;
type ChallengeMmcs = ExtensionMmcs<Val, Challenge, ValMmcs>;
pub(crate) type Challenger = DuplexChallenger<Val, Perm, 12, 6>;
pub(crate) type Dft = Radix2DitParallel<Val>;
type MyPcs = TwoAdicFriPcs<Val, Dft, ValMmcs, ChallengeMmcs>;

pub type MyConfig = StarkConfig<MyPcs, Challenge, Challenger>;
pub type PcsError = <MyPcs as p3_commit::Pcs<Challenge, Challenger>>::Error;

/// The Poseidon2 permutation is a protocol constant: prover and verifier must
/// derive bit-identical round constants, so its seed is fixed and public
/// ("LRUP" in ASCII) — the standard nothing-up-my-sleeve construction.
pub(crate) fn poseidon_perm() -> Perm {
    let mut rng = SmallRng::seed_from_u64(0x4C525550);
    Perm::new_from_rng_128(&mut rng)
}

pub fn make_config() -> MyConfig {
    let perm = poseidon_perm();
    let hash = MyHash::new(perm.clone());
    let compress = MyCompress::new(perm.clone());
    let val_mmcs = crate::test_hooks::wrap(MerkleMmcs::new(hash, compress, CAP_HEIGHT));
    let challenge_mmcs = ChallengeMmcs::new(val_mmcs.clone());
    let dft = Dft::default();
    // Proven-128 point (spec-v4.1 §1, §7): at rate 1/2 each query gives
    // ~0.415 proven bits under unique decoding, so 256 queries + 22 bits of
    // query grinding ~ 128.2 bits. The final polynomial is a constant
    // (log_final_poly_len 0), which the Lean FRI soundness proof assumes.
    let fri_params = FriParameters {
        log_blowup: 1,
        log_final_poly_len: 0,
        max_log_arity: 3,
        num_queries: 256,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 22,
        mmcs: challenge_mmcs,
    };
    let pcs = MyPcs::new(dft, val_mmcs, fri_params);
    let challenger = Challenger::new(perm);
    StarkConfig::new(pcs, challenger)
}
