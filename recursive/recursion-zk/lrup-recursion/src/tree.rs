//! The aggregation tree's shape: the RFC 6962 left-balanced tree of lrup's binding
//! tree (`lrup_backend_p3::binding_tree`), for any shard count `K`.
//!
//! ```text
//!     MTH([d])    = d
//!     MTH(D[0:n]) = compress(MTH(D[0:k]), MTH(D[k:n])),   k = largest power of two < n
//! ```
//!
//! The split is lrup's own [`split_point`], so the two trees cannot drift apart; the tests check
//! the fold of [`Tree::rfc6962`] against `BindingHasher::root` for `K = 1..=33`. Every left
//! subtree is perfect (a power of two of leaves), the shape depends on `K` alone, and odd counts
//! need no pass-through node: the right subtree of `n` leaves simply has `n - k`.
//!
//! An aggregation node's circuit verifies its children against fixed verifying keys (see
//! [`crate::node`]), so the circuits of one tree are determined by its shape and the leaf
//! variants: two subtrees share a node circuit exactly when they have the same shape and the
//! same leaf variants in the same places. [`Tree::kind`] names that class.

use lrup_backend_p3::binding_tree::split_point;

/// An RFC 6962 tree over shards `start..start + len`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tree {
    /// One shard: its leaf proof.
    Leaf { index: usize },
    /// `compress(left, right)`; the left subtree is perfect.
    Node {
        start: usize,
        len: usize,
        left: Box<Tree>,
        right: Box<Tree>,
    },
}

impl Tree {
    /// The tree over `k` shards, or `None` for `k == 0`.
    pub fn rfc6962(k: usize) -> Option<Self> {
        (k > 0).then(|| Self::over(0, k))
    }

    fn over(start: usize, len: usize) -> Self {
        if len == 1 {
            return Self::Leaf { index: start };
        }
        let k = split_point(len);
        Self::Node {
            start,
            len,
            left: Box::new(Self::over(start, k)),
            right: Box::new(Self::over(start + k, len - k)),
        }
    }

    /// The first shard under this subtree.
    pub fn start(&self) -> usize {
        match self {
            Self::Leaf { index } => *index,
            Self::Node { start, .. } => *start,
        }
    }

    /// The number of shards under this subtree.
    pub fn len(&self) -> usize {
        match self {
            Self::Leaf { .. } => 1,
            Self::Node { len, .. } => *len,
        }
    }

    /// Never true: a tree has at least one leaf.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// The number of node levels above the deepest leaf (`ceil(log2 K)`).
    pub fn depth(&self) -> usize {
        match self {
            Self::Leaf { .. } => 0,
            Self::Node { left, right, .. } => 1 + left.depth().max(right.depth()),
        }
    }

    /// The number of aggregation nodes (`K - 1`).
    pub fn num_nodes(&self) -> usize {
        self.len() - 1
    }

    /// Fold bottom-up: `leaf(index)` at every shard, `node(left, right)` at every node.
    pub fn fold<T>(
        &self,
        leaf: &mut impl FnMut(usize) -> T,
        node: &mut impl FnMut(&Tree, T, T) -> T,
    ) -> T {
        match self {
            Self::Leaf { index } => leaf(*index),
            Self::Node { left, right, .. } => {
                let l = left.fold(leaf, node);
                let r = right.fold(leaf, node);
                node(self, l, r)
            }
        }
    }

    /// The circuit class of this subtree when shard `i`'s leaf variant is `variant(i)`: its
    /// shape and leaf variants, in a canonical string (`L<v>` for a leaf, `N(<left>,<right>)`).
    /// Two subtrees share a node circuit exactly when their kinds are equal.
    pub fn kind(&self, variant: &impl Fn(usize) -> usize) -> String {
        match self {
            Self::Leaf { index } => format!("L{}", variant(*index)),
            Self::Node { left, right, .. } => {
                format!("N({},{})", left.kind(variant), right.kind(variant))
            }
        }
    }

    /// The distinct node circuits of this tree (by [`Self::kind`]), bottom-up.
    pub fn node_kinds(&self, variant: &impl Fn(usize) -> usize) -> Vec<String> {
        let mut kinds: Vec<String> = Vec::new();
        self.fold(&mut |_| (), &mut |t, (), ()| {
            let k = t.kind(variant);
            if !kinds.contains(&k) {
                kinds.push(k);
            }
        });
        kinds
    }
}

#[cfg(test)]
mod tests {
    use lrup_backend_p3::binding_tree::BindingHasher;
    use lrup_backend_p3::{Digest, Val};
    use p3_field::PrimeCharacteristicRing;

    use super::*;

    fn digests(n: usize) -> Vec<Digest> {
        (0..n)
            .map(|i| core::array::from_fn(|j| Val::from_usize(1000 * i + j + 7)))
            .collect()
    }

    /// The fold of the tree with lrup's node function is lrup's binding root, for K = 1..=33.
    #[test]
    fn matches_the_native_binding_tree() {
        let h = BindingHasher::new();
        assert!(Tree::rfc6962(0).is_none());
        for k in 1..=33 {
            let d = digests(k);
            let tree = Tree::rfc6962(k).unwrap();
            let root = tree.fold(&mut |i| d[i], &mut |_, l, r| h.node(l, r));
            assert_eq!(Some(root), h.root(&d), "K = {k}");
            assert_eq!(tree.len(), k);
            assert_eq!(tree.num_nodes(), k - 1);
            assert_eq!(
                tree.depth(),
                k.next_power_of_two().trailing_zeros() as usize
            );
            // Leaves in order, every left subtree perfect.
            let mut leaves = Vec::new();
            tree.fold(&mut |i| leaves.push(i), &mut |t, (), ()| {
                let Tree::Node { left, right, .. } = t else {
                    unreachable!()
                };
                assert!(left.len().is_power_of_two(), "K = {k}");
                assert_eq!(left.len() + right.len(), t.len());
                assert_eq!(right.start(), left.start() + left.len());
            });
            assert_eq!(leaves, (0..k).collect::<Vec<_>>());
        }
    }

    /// K = 5 is `((0,1),(2,3)),4`; with shard 0 its own variant it needs four node circuits.
    #[test]
    fn k5_shape_and_kinds() {
        let tree = Tree::rfc6962(5).unwrap();
        let variant = |i: usize| usize::from(i != 0);
        assert_eq!(tree.kind(&variant), "N(N(N(L0,L1),N(L1,L1)),L1)");
        assert_eq!(
            tree.node_kinds(&variant),
            [
                "N(L0,L1)",
                "N(L1,L1)",
                "N(N(L0,L1),N(L1,L1))",
                "N(N(N(L0,L1),N(L1,L1)),L1)"
            ]
        );
        assert_eq!(Tree::rfc6962(2).unwrap().kind(&variant), "N(L0,L1)");
    }

    /// The node circuits a K needs, with one shard-0 variant and one middle variant: perfect
    /// all-middle subtrees are shared, so the count grows like log K, not K.
    #[test]
    fn node_circuits_grow_logarithmically() {
        let variant = |i: usize| usize::from(i != 0);
        for k in [2usize, 3, 5, 8, 33, 1000, 8191] {
            let tree = Tree::rfc6962(k).unwrap();
            let kinds = tree.node_kinds(&variant).len();
            let log = tree.depth();
            assert!(kinds <= 3 * log, "K = {k}: {kinds} circuits, depth {log}");
        }
    }
}
