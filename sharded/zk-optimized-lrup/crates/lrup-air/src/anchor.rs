//! The ANCHOR bus of the private-formula ZK variant.
//!
//! In ZK mode the formula is private: the clause count `n` is not public, so
//! the first derived id `n + 1` cannot be a public value. T_input (the
//! committed skeleton) provides `(n + 1)` three times on its last real row
//! (`is_final = 1`, [`crate::input_zk::ZkInputAir`]); the row 0 of T_derived,
//! T_hint and T_conflict in the shard that holds T_input consumes its first
//! id / line once each ([`Anchor::Bus`]), in place of the public row-0 anchor
//! `id = id_start`. The bus has exactly these four participants, so its
//! balance pins all three row-0 ids to `n + 1`.

use p3_air::{AirBuilder, WindowAccess};
use p3_lookup::{Count, InteractionBuilder, LookupBus};

/// The ANCHOR bus: tuples of width 1, `(first derived id)`.
pub const ANCHOR_BUS: LookupBus<'static> = LookupBus::new("anchor");

/// How a line table's row 0 is anchored.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Anchor {
    /// `when_first_row: id = id_start`, `id_start` a public value (spec v4.1;
    /// every non-ZK table, and ZK shards without T_input).
    Public,
    /// ZK private formula, shard with T_input: an extra main column
    /// `is_first` (last column of the table, before any terminal-mask
    /// columns) with `when_first_row: is_first = 1` and
    /// `when_transition: is_first' = 0`, and an ANCHOR lookup of the row's
    /// id with multiplicity `is_first`. The public `id_start` is not read
    /// (the prover and verifier set it to 0).
    Bus,
}

/// How a line table's last real row is bound (its first row: [`Anchor`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ends {
    /// The last real `id` / `line` equals the public `id_end` (D7, H9, C8 of
    /// spec v4.1): every non-ZK table, and monolithic ZK.
    Public,
    /// Sharded ZK with private shard boundaries: no
    /// public `id_end`. T_derived and T_conflict are tied by the MEM bus on
    /// their padding rows instead; T_hint's end is free. The MEM tuple
    /// carries the row's `is_real` as a fourth element.
    Private,
}

/// The `is_first` column's constraints ([`Anchor::Bus`]): 1 on row 0, 0 on
/// every later row. Degrees 2 (first-row selector × column) and 1.
pub(crate) fn constrain_is_first<AB: AirBuilder>(builder: &mut AB, col: usize) {
    let main = builder.main();
    let is_first = main.current_slice()[col];
    let next_is_first = main.next_slice()[col];
    builder.when_first_row().assert_one(is_first);
    builder.when_transition().assert_zero(next_is_first);
}

/// Consume the row's first id on ANCHOR with multiplicity `is_first`
/// ([`Anchor::Bus`]). Reads the current row only.
pub(crate) fn consume_anchor<AB: InteractionBuilder>(builder: &mut AB, id: AB::Var, col: usize) {
    let is_first = builder.main().current_slice()[col];
    ANCHOR_BUS.lookup_key(builder, [id.into()], Count::bounded(is_first.into(), 1));
}
