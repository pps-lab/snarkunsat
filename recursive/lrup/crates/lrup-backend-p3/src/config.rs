use p3_challenger::DuplexChallenger;
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_field::Field;
use p3_field::extension::CubicTrinomialExtensionField;
use p3_fri::{FriParameters, TwoAdicFriPcs};
use p3_goldilocks::{Goldilocks, Poseidon2Goldilocks, default_goldilocks_poseidon2_12};
use p3_merkle_tree::MerkleTreeMmcs;
use p3_symmetric::{PaddingFreeSponge, TruncatedPermutation};
use p3_uni_stark::StarkConfig;

pub type Val = Goldilocks;
/// Degree-3 trinomial extension F_p[x]/(x^3 - x - 1), |K| = p^3 ~ 2^192
/// (spec-v4 §1). LogUp running sums, FRI folding,
/// DEEP and OOD challenges live here. At the largest shapes planned the
/// field-size terms are about 2^-159 (FRI batching), 2^-164 (DEEP/ALI) and
/// 2^-151.4 (LogUp over all shards: N (W + 2) / |K| with N ~ 2^38 fractions
/// and W = 4, spec-v4 §1), so none of them is ground.
pub type Challenge = CubicTrinomialExtensionField<Val>;
/// Poseidon2 width 12: a 6-element rate and a 6-element capacity, so a
/// digest is 6 Goldilocks elements (~384 bits).
pub type Perm = Poseidon2Goldilocks<12>;
/// Digest length in Goldilocks elements, shared by every MMCS built on
/// `MyHash`/`MyCompress` (including the ZK one) and by the binding tree.
pub const DIGEST_ELEMS: usize = 6;
/// One digest: a Merkle root, a shard binding digest, a binding-tree node.
pub type Digest = [Val; DIGEST_ELEMS];
/// Leaf hash of every Merkle tree, and the binding hash `H` (`binding_tree`).
pub type MyHash = PaddingFreeSponge<Perm, 12, 6, DIGEST_ELEMS>;
/// 2-to-1 node compression of every Merkle tree and of the binding tree.
pub type MyCompress = TruncatedPermutation<Perm, 2, DIGEST_ELEMS, 12>;

/// Merkle cap height of every MMCS (trace, quotient, FRI commit phase, and
/// the ZK hiding MMCS): each commitment is a single root. The verifier
/// enforces exactly [`CAP_ROOTS`] roots per commitment (`caps.rs`).
pub(crate) const CAP_HEIGHT: usize = 0;
/// Roots in an honest commitment. Equal to `1 << CAP_HEIGHT` because every
/// committed tree has at least `2^CAP_HEIGHT` leaves (trivially at height 0).
pub const CAP_ROOTS: usize = 1 << CAP_HEIGHT;

/// One Merkle commitment: a cap of `CAP_ROOTS` digests.
pub type Cap = p3_symmetric::MerkleCap<Val, Digest>;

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
/// use bit-identical round constants. These are p3-goldilocks' reference
/// constants (`default_goldilocks_poseidon2_12`): the Grain-LFSR constants of
/// Poseidon2's `generate_constants.py`, with R_F = 8 full and R_P = 22 partial
/// rounds. They are the standard nothing-up-my-sleeve constants, identical on
/// every platform, and the recursion library uses the same ones, so the
/// Plonky3-recursion fork needs no project-specific constants. Constants
/// drawn from a seeded `rand` stream (`Perm::new_from_rng_128`) are avoided:
/// `rand` does not promise to keep that stream portable.
/// `tests::poseidon_perm_known_answer` pins the choice.
pub fn poseidon_perm() -> Perm {
    default_goldilocks_poseidon2_12()
}

pub fn make_config() -> MyConfig {
    let perm = poseidon_perm();
    let hash = MyHash::new(perm.clone());
    let compress = MyCompress::new(perm.clone());
    let val_mmcs = crate::test_hooks::wrap(MerkleMmcs::new(hash, compress, CAP_HEIGHT));
    let challenge_mmcs = ChallengeMmcs::new(val_mmcs.clone());
    let dft = Dft::default();
    // Proven-140 point (spec-v4 §1, §7): at rate 1/2 each query gives
    // -log2(3/4) ~ 0.415 proven bits under unique decoding, so 285 queries +
    // 22 bits of query grinding ~ 140.29 bits (128 + log2 of up to 2^10
    // proofs per certificate under a union bound, + 2 bits of headroom).
    // The final polynomial is a constant (log_final_poly_len 0).
    // No grinding before the batching or folding challenges: over the
    // degree-3 field those terms are already ~2^-159 or smaller.
    let fri_params = FriParameters {
        log_blowup: 1,
        log_final_poly_len: 0,
        max_log_arity: 3,
        num_queries: 285,
        batch_proof_of_work_bits: 0,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 22,
        mmcs: challenge_mmcs,
    };
    let pcs = MyPcs::new(dft, val_mmcs, fri_params);
    let challenger = Challenger::new(perm);
    // No grinding before the LogUp pair or the DEEP point: the recursive
    // verifier requires both at zero, and at D = 3 the LogUp term is ~2^-151.4
    // and DEEP/ALI ~2^-164 without it (spec-v4 §1).
    StarkConfig::new(pcs, challenger)
        .with_lookup_proof_of_work_bits(0)
        .with_ood_proof_of_work_bits(0)
}

#[cfg(test)]
mod tests {
    use p3_symmetric::Permutation;

    use super::*;

    fn permute(perm: &Perm, input: [u64; 12]) -> [Val; 12] {
        let mut state = Val::new_array(input);
        perm.permute_mut(&mut state);
        state
    }

    /// Known-answer test for the protocol permutation. Any change to the round
    /// constants, round numbers, S-box or linear layers changes every
    /// commitment, so it must fail here first.
    #[test]
    fn poseidon_perm_known_answer() {
        let perm = poseidon_perm();
        let reference = default_goldilocks_poseidon2_12();
        let p_minus_1 = 0xFFFF_FFFF_0000_0000u64;
        let inputs: [[u64; 12]; 4] = [
            [0; 12],
            [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
            [p_minus_1; 12],
            [
                0x4C52_5550,
                0x0123_4567_89AB_CDEF,
                0xFEDC_BA98_7654_3210,
                1,
                p_minus_1,
                2,
                0xDEAD_BEEF,
                0x8000_0000_0000_0000,
                0x0000_0001_0000_0000,
                0xFFFF_FFFE_FFFF_FFFF,
                7,
                0x5555_5555_5555_5555,
            ],
        ];
        for input in inputs {
            assert_eq!(
                permute(&perm, input),
                permute(&reference, input),
                "input {input:x?}"
            );
        }

        // Hard-coded outputs, independent of p3-goldilocks: a silent change
        // upstream (or a switch to seeded constants) fails here.
        // The [0, 1, ..., 11] vector is the one in p3-goldilocks' own
        // `test_default_goldilocks_poseidon2_width_12`.
        assert_eq!(
            permute(&perm, inputs[1]),
            Val::new_array([
                0xf292ab67c0f14b03,
                0x0a32f1b37656544c,
                0x053c61ab895498de,
                0x02ff92e55b196ffb,
                0x58176e8f6f58cab2,
                0xb0aa1206e7aec0f8,
                0xe90c13f3dce83ca4,
                0xf4da15333edf39c2,
                0x23b701c053c2ca6c,
                0xd233d593dcdfbf58,
                0x4effa5f9516fb52e,
                0x0aaf4489f1f40166,
            ])
        );
        // The all-zero state, recorded from this permutation.
        assert_eq!(
            permute(&perm, inputs[0]),
            Val::new_array([
                0x5b31a8b9799ff836,
                0xe385174fe60f4b08,
                0xe82c6be88d50767c,
                0x2778f3b6a18981e2,
                0xdeebf402c2a98074,
                0x7c963653f27a1734,
                0x0f46bb6190c980e7,
                0x49828ccc24482bf3,
                0xd73a07cf7eda8691,
                0xab9ca371bae24a24,
                0x75f7223257cb0b1d,
                0x9703d4dc4a9dcbf6,
            ])
        );
    }
}
