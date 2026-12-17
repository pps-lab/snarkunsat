//! The id layout of sharded ZK with private shard boundaries
//!.
//!
//! A sharded ZK certificate carries no `id_end`s. Every shard's first derived
//! id (its *base*) is a function of the declared table heights alone:
//!
//! - shard 0 starts at `n + 1` (private; its line tables are anchored to
//!   T_input by the ANCHOR bus), and every `id` / `line` of its tables, real
//!   or padding, is below `H_input + step_0`;
//! - shard `s ≥ 1` starts at `base_s = H_input + Σ_{t < s} step_t`, a public
//!   value of its line tables;
//!
//! with `step_t = max(H_derived, H_hint, H_conflict)` of shard `t` (true
//! heights). A line table's `id` / `line` column starts at the base and
//! steps by at most one per row, and its last row is padding, so every value
//! it holds lies in `[base_s, base_s + step_s)`: the shards' id ranges are
//! disjoint and increasing whatever the prover does. Where a shard's real
//! lines end inside its range is private.
//!
//! The prover renumbers its derived lines into these ranges ([`IdMap`]):
//! line ids stay increasing, so every citation still points backwards, and
//! the gaps between shards hold no clause.

use crate::sharded::{ShardSpec, ShardedVerifyError};

/// `log2` of the id space of a sharded ZK certificate: the shards' id ranges
/// must end at or below `2^40`.
///
/// The id-gap check `line − 1 − h = lo + 2^20·hi` (both limbs in
/// `[0, 2^20)`) accepts gaps below `2^40`, so an honest prover needs every id
/// below that; soundness needs `2^40 + (largest id) < p` (spec-v4.1 §1, P1),
/// which this bound gives with room to spare. It also keeps the verifier's
/// base arithmetic exact in 64 bits and every base a canonical field element.
pub const ZK_ID_SPACE_BITS: u32 = 40;

/// Where one shard of a sharded ZK certificate sits. Never serialized: both
/// sides derive it from the table heights with [`zk_shard_specs`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkShardSpec {
    /// The base: the first derived id of the shard, the public value
    /// `id_start` of its line tables. 0 in shard 0, whose first id `n + 1`
    /// is private (bound by the ANCHOR bus; the public value is not read).
    pub id_start: u64,
    /// Whether this is the last shard: its T_conflict ends one line after
    /// its T_derived, on the terminal ⊥.
    pub is_final: bool,
    /// Whether this shard also proves T_input (shard 0 only).
    pub with_input: bool,
}

/// The true heights `[T_derived, T_hint, T_conflict]` of a shard from its ZK
/// `degree_bits` (extended degrees, `log2(height) + 1`; batch order
/// `[input,] derived, hint, conflict, range`). The degree bits must already
/// be validated (`check_zk_degree_bits`: one per table, each at least 1 and
/// within the PCS's largest LDE).
pub(crate) fn line_table_heights(with_input: bool, degree_bits: &[usize]) -> [u64; 3] {
    let at = usize::from(with_input);
    [0, 1, 2].map(|i| 1u64 << (degree_bits[at + i] - 1))
}

/// Lay out the shards of a sharded ZK certificate from T_input's height and
/// each shard's line-table heights `[T_derived, T_hint, T_conflict]`.
///
/// Fails with [`ShardedVerifyError::IdSpaceExceeded`] when the ranges end
/// above `2^ZK_ID_SPACE_BITS`.
pub fn zk_shard_specs(
    input_height: u64,
    line_heights: &[[u64; 3]],
) -> Result<Vec<ZkShardSpec>, ShardedVerifyError> {
    let mut top = u128::from(input_height);
    let mut specs = Vec::with_capacity(line_heights.len());
    for (i, heights) in line_heights.iter().enumerate() {
        specs.push((i, top));
        top += u128::from(*heights.iter().max().unwrap());
    }
    if top > 1u128 << ZK_ID_SPACE_BITS {
        return Err(ShardedVerifyError::IdSpaceExceeded {
            top,
            max_bits: ZK_ID_SPACE_BITS,
        });
    }
    let n = specs.len();
    Ok(specs
        .into_iter()
        .map(|(i, base)| ZkShardSpec {
            id_start: if i == 0 { 0 } else { base as u64 },
            is_final: i + 1 == n,
            with_input: i == 0,
        })
        .collect())
}

/// The prover's renumbering of clause ids into the shards' id ranges: input
/// ids and shard 0's derived ids are kept; a derived id of shard `s ≥ 1` is
/// shifted by `base_s − (the shard's first original id)`.
#[derive(Clone, Debug)]
pub struct IdMap {
    /// `(first original id, shift)` of every shard `s ≥ 1`, ascending.
    shifts: Vec<(u32, u64)>,
}

impl IdMap {
    /// The renumbering that sends the prover's line ranges `shards`
    /// (original, contiguous ids) to the layout `zk` of the same shards.
    ///
    /// # Panics
    ///
    /// When the two disagree in length, or a base lies below the original id
    /// it replaces (the heights are too small for the lines before it).
    pub fn new(shards: &[ShardSpec], zk: &[ZkShardSpec]) -> Self {
        assert_eq!(shards.len(), zk.len(), "one layout entry per shard");
        let shifts = shards
            .iter()
            .zip(zk)
            .skip(1)
            .map(|(s, z)| {
                let shift = z.id_start.checked_sub(u64::from(s.id_start)).unwrap_or_else(|| {
                    panic!(
                        "shard base {} lies below its first original id {}",
                        z.id_start, s.id_start
                    )
                });
                (s.id_start, shift)
            })
            .collect::<Vec<_>>();
        assert!(
            shifts.windows(2).all(|w| w[0].0 < w[1].0 && w[0].1 <= w[1].1),
            "shard bases must keep the id order"
        );
        Self { shifts }
    }

    /// The new id of original id `id`.
    pub fn apply(&self, id: u32) -> u64 {
        let i = self.shifts.partition_point(|&(start, _)| start <= id);
        u64::from(id) + if i == 0 { 0 } else { self.shifts[i - 1].1 }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spec(id_start: u32, id_end: u32, i: usize, n: usize) -> ShardSpec {
        ShardSpec { id_start, id_end, is_final: i + 1 == n, with_input: i == 0 }
    }

    #[test]
    fn bases_step_by_the_tallest_line_table() {
        let specs = zk_shard_specs(1024, &[[1024, 4096, 2048], [2048, 1024, 1024], [1024; 3]]).unwrap();
        assert_eq!(
            specs.iter().map(|s| s.id_start).collect::<Vec<_>>(),
            [0, 1024 + 4096, 1024 + 4096 + 2048]
        );
        assert_eq!(specs.iter().map(|s| s.is_final).collect::<Vec<_>>(), [false, false, true]);
        assert_eq!(specs.iter().map(|s| s.with_input).collect::<Vec<_>>(), [true, false, false]);
    }

    #[test]
    fn id_space_is_capped() {
        let full = [1u64 << 30; 3];
        // 2^30 (T_input) + 1023 * 2^30 = 2^40: the largest layout accepted.
        assert!(zk_shard_specs(1 << 30, &vec![full; 1023]).is_ok());
        assert!(matches!(
            zk_shard_specs(1 << 30, &vec![full; 1024]),
            Err(ShardedVerifyError::IdSpaceExceeded { max_bits: 40, .. })
        ));
    }

    #[test]
    fn id_map_shifts_each_shard_to_its_base() {
        // 8 input clauses; shards 9..=10, 11..=12, 13..=13.
        let orig = [spec(9, 10, 0, 3), spec(11, 12, 1, 3), spec(13, 13, 2, 3)];
        let zk = zk_shard_specs(1024, &[[1024; 3]; 3]).unwrap();
        let ids = IdMap::new(&orig, &zk);
        assert_eq!([1, 8, 9, 10].map(|i| ids.apply(i)), [1, 8, 9, 10]);
        assert_eq!([11, 12].map(|i| ids.apply(i)), [2048, 2049]);
        assert_eq!(ids.apply(13), 3072);
    }
}
