//! The tree-shaped cross-shard transcript (spec §9).
//!
//! The shared LogUp pair is drawn from the shard count `K` and a Merkle root
//! `B` over the shards' binding digests, so that a 2-to-1 aggregation tree
//! can recompute `B` from its children:
//!
//! ```text
//!     binding_digest_i = H(encode(binding_i))          H = MyHash (Poseidon2 W12 sponge)
//!     B                = MTH(binding_digest_0 .. binding_digest_{K-1})
//!     (alpha, beta)    = squeeze("SHRD" | K | B)       p3_batch_stark::sample_shared_lookup_challenges
//! ```
//!
//! - `encode` is `ShardBinding::to_field_elements` with each commitment
//!   mapped to its cap's roots, flattened in order ([`cap_elements`]). The
//!   encoding is length-prefixed throughout (vendored p3-batch-stark
//!   `FORK.md`), so it is injective, and `H` is a padding-free sponge over
//!   it with a 6-element (384-bit) output.
//! - `MTH` is the RFC 6962 Merkle tree hash with the binding digests as its
//!   leaves and `MyCompress` (the Poseidon2 W12 2-to-1 compression every
//!   Merkle tree here uses) as its node function:
//!
//!   ```text
//!       MTH([d])    = d
//!       MTH(D[0:n]) = compress(MTH(D[0:k]), MTH(D[k:n])),   k = largest power of two < n
//!   ```
//!
//!   The tree is left-balanced: every left subtree is perfect, and the
//!   shape depends on `K` alone.
//! - **No leaf or node prefixes.** RFC 6962 hashes a leaf as `H(0x00 | x)`
//!   and a node as `H(0x01 | l | r)` so that a root cannot be opened to lists
//!   of different lengths. Here `K` is absorbed into the cross-shard
//!   transcript before `B`, so the shape is fixed: two leaf lists of the same
//!   length with the same root differ at some leaf, and the first node on
//!   their paths where they agree again is a collision of `MyCompress` (or the
//!   leaves themselves collide under `H`). The digests enter as leaves
//!   verbatim, without rehashing.
//!
//! **The aggregation tree must match this exactly:** the same
//! split (`k` = largest power of two below the subtree's leaf count, left
//! child first), `MyCompress` on `[left, right]`, no prefixes, a single-leaf
//! tree's root is its leaf, and `K` bound separately by the root node.

use p3_batch_stark::ShardBinding;
use p3_symmetric::{CryptographicHasher, PseudoCompressionFunction};

use crate::config::{Cap, Digest, MyCompress, MyConfig, MyHash, Val, poseidon_perm};

/// A commitment as field elements: its cap's roots, flattened in order.
///
/// Injective on caps of one height (and the binding encoding prefixes it
/// with its length anyway).
pub fn cap_elements(cap: &Cap) -> Vec<Val> {
    cap.roots().iter().flatten().copied().collect()
}

/// The preimage of a shard's binding digest: the fork's canonical encoding
/// with commitments as [`cap_elements`].
pub fn binding_elements(binding: &ShardBinding<MyConfig>) -> Vec<Val> {
    binding.to_field_elements(cap_elements)
}

/// The binding hash `H` and the node compression, built once.
#[derive(Clone)]
pub struct BindingHasher {
    hash: MyHash,
    compress: MyCompress,
}

impl Default for BindingHasher {
    fn default() -> Self {
        Self::new()
    }
}

impl BindingHasher {
    pub fn new() -> Self {
        let perm = poseidon_perm();
        Self {
            hash: MyHash::new(perm.clone()),
            compress: MyCompress::new(perm),
        }
    }

    /// `binding_digest = H(binding_elements(binding))`.
    pub fn binding_digest(&self, binding: &ShardBinding<MyConfig>) -> Digest {
        self.hash.hash_iter(binding_elements(binding))
    }

    /// One tree node: `compress(left, right)`.
    pub fn node(&self, left: Digest, right: Digest) -> Digest {
        self.compress.compress([left, right])
    }

    /// The RFC 6962 root `MTH(digests)` (module docs). `None` for no leaves.
    pub fn root(&self, digests: &[Digest]) -> Option<Digest> {
        match digests.len() {
            0 => None,
            1 => Some(digests[0]),
            n => {
                let k = split_point(n);
                let left = self.root(&digests[..k])?;
                let right = self.root(&digests[k..])?;
                Some(self.node(left, right))
            }
        }
    }
}

/// Where RFC 6962 splits `n >= 2` leaves: the largest power of two `< n`.
///
/// # Panics
///
/// When `n < 2`.
pub fn split_point(n: usize) -> usize {
    assert!(n >= 2, "a tree of {n} leaves has no split");
    1 << (usize::BITS - 1 - (n - 1).leading_zeros())
}

/// `H(binding_elements(binding))` (builds the hasher; prefer
/// [`BindingHasher`] in a loop).
pub fn binding_digest(binding: &ShardBinding<MyConfig>) -> Digest {
    BindingHasher::new().binding_digest(binding)
}

/// `MTH(digests)` (builds the hasher; prefer [`BindingHasher`] in a loop).
/// `None` for no leaves.
pub fn bindings_root(digests: &[Digest]) -> Option<Digest> {
    BindingHasher::new().root(digests)
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeCharacteristicRing;

    use super::*;

    fn leaves(n: usize) -> Vec<Digest> {
        (0..n)
            .map(|i| core::array::from_fn(|j| Val::from_usize(100 * i + j + 1)))
            .collect()
    }

    #[test]
    fn split_points() {
        let got: Vec<usize> = (2..=9).map(split_point).collect();
        assert_eq!(got, [1,2, 2, 4, 4, 4, 4, 8]);
        assert_eq!(split_point(1 << 20), 1 << 19);
        assert_eq!(split_point((1 << 20) + 1), 1 << 20);
    }

    /// The recursive definition against hand-written trees for K = 1..=5,
    /// including the unbalanced 3 and 5.
    #[test]
    fn root_matches_explicit_trees() {
        let h = BindingHasher::new();
        let c = |l, r| h.node(l, r);
        let d = leaves(5);
        assert_eq!(h.root(&[]), None);
        assert_eq!(h.root(&d[..1]), Some(d[0]));
        assert_eq!(h.root(&d[..2]), Some(c(d[0], d[1])));
        assert_eq!(h.root(&d[..3]), Some(c(c(d[0], d[1]), d[2])));
        assert_eq!(h.root(&d[..4]), Some(c(c(d[0], d[1]), c(d[2], d[3]))));
        assert_eq!(
            h.root(&d[..5]),
            Some(c(c(c(d[0], d[1]), c(d[2], d[3])), d[4]))
        );
    }

    /// The node function is the Merkle trees' own compression.
    #[test]
    fn node_is_truncated_poseidon2() {
        use p3_symmetric::Permutation;
        let h = BindingHasher::new();
        let d = leaves(2);
        let mut state = [Val::ZERO; 12];
        state[..6].copy_from_slice(&d[0]);
        state[6..].copy_from_slice(&d[1]);
        poseidon_perm().permute_mut(&mut state);
        assert_eq!(h.node(d[0], d[1]), core::array::from_fn(|i| state[i]));
    }

    /// Order, length and every leaf reach the root.
    #[test]
    fn root_binds_order_and_contents() {
        let h = BindingHasher::new();
        let d = leaves(5);
        let root = h.root(&d).unwrap();
        let mut swapped = d.clone();
        swapped.swap(1, 3);
        assert_ne!(h.root(&swapped).unwrap(), root);
        assert_ne!(h.root(&d[..4]).unwrap(), root);
        let mut dup = d.clone();
        dup[4] = dup[3];
        assert_ne!(h.root(&dup).unwrap(), root);
        for i in 0..5 {
            let mut t = d.clone();
            t[i][2] += Val::ONE;
            assert_ne!(h.root(&t).unwrap(), root, "leaf {i}");
        }
    }
}
