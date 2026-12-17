use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_lookup::{Count, InteractionBuilder, LookupBus};

use crate::anchor::{Anchor, Ends, constrain_is_first, consume_anchor};
use crate::range::RANGE_BITS;

const COPY_BUS: LookupBus<'static> = LookupBus::new("copy");
const MEM_BUS: LookupBus<'static> = LookupBus::new("mem");
const RANGE_BUS: LookupBus<'static> = LookupBus::new("range");

mod cols {
    pub const LINE: usize = 0;
    pub const H: usize = 1;
    pub const POS: usize = 2;
    pub const LIT: usize = 3;
    pub const S_U: usize = 4;
    pub const LAST: usize = 5;
    pub const HI: usize = 6;
    pub const IS_REAL: usize = 7;

    pub const WIDTH: usize = 8;

    /// [`super::AnchoredConflictAir`] only: the row-0 flag of the ANCHOR
    /// lookup.
    pub const IS_FIRST: usize = 8;
}

mod pv {
    pub const ID_START: usize = 0;
    pub const ID_END: usize = 1;
}

#[derive(Clone, Copy)]
pub struct ConflictAir;

/// T_conflict of the ZK private-formula variant in the shard holding T_input
/// ([`Anchor::Bus`]): [`ConflictAir`] plus an
/// `is_first` column; row 0's `line` is bound by the ANCHOR bus instead of
/// `line = id_start`.
#[derive(Clone, Copy)]
pub struct AnchoredConflictAir;

/// T_conflict of sharded ZK with private shard boundaries ([`Ends::Private`]),
/// anchored as given. Public value `(id_start)`.
///
/// Differences from [`ConflictAir`] / [`AnchoredConflictAir`]: no end binding
/// C8; the MEM lookup is `(line, s_u, lit, is_real)` on **every** row. A
/// padding row has `line` = the last real line plus one (C1, C6, C7) and
/// `is_real = 0`, a tuple only T_derived's padding rows provide.
#[derive(Clone, Copy)]
pub struct PrivConflictAir(pub Anchor);

impl<F: Field> BaseAir<F> for PrivConflictAir {
    fn width(&self) -> usize {
        cols::WIDTH + usize::from(self.0 == Anchor::Bus)
    }

    fn num_public_values(&self) -> usize {
        1
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for PrivConflictAir {
    fn eval(&self, builder: &mut AB) {
        eval(builder, self.0, Ends::Private);
    }
}

impl<F: Field> BaseAir<F> for ConflictAir {
    fn width(&self) -> usize {
        cols::WIDTH
    }

    fn num_public_values(&self) -> usize {
        2
    }
}

impl<F: Field> BaseAir<F> for AnchoredConflictAir {
    fn width(&self) -> usize {
        cols::WIDTH + 1
    }

    fn num_public_values(&self) -> usize {
        2
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for ConflictAir {
    fn eval(&self, builder: &mut AB) {
        eval(builder, Anchor::Public, Ends::Public);
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for AnchoredConflictAir {
    fn eval(&self, builder: &mut AB) {
        eval(builder, Anchor::Bus, Ends::Public);
    }
}

fn eval<AB: InteractionBuilder<F: Field>>(builder: &mut AB, anchor: Anchor, ends: Ends) {
    {
        let main = builder.main();
        let local = main.current_slice();
        let next = main.next_slice();

        let line = local[cols::LINE];
        let h = local[cols::H];
        let pos = local[cols::POS];
        let lit = local[cols::LIT];
        let s_u = local[cols::S_U];
        let last = local[cols::LAST];
        let hi = local[cols::HI];
        let is_real = local[cols::IS_REAL];

        let line_next = next[cols::LINE];
        let h_next = next[cols::H];
        let pos_next = next[cols::POS];
        let is_real_next = next[cols::IS_REAL];

        let one = AB::Expr::ONE;

        // Public values
        let public_values = builder.public_values();
        let id_start: AB::Expr = public_values[pv::ID_START].into();
        // Private ends: the only public value is `id_start`.
        let id_end: Option<AB::Expr> =
            (ends == Ends::Public).then(|| public_values[pv::ID_END].into());

        // Booleanity
        builder.assert_bools([last, is_real]);

        // Boundary: row 0
        builder.when_first_row().assert_one(is_real);
        match anchor {
            Anchor::Public => builder.when_first_row().assert_eq(line, id_start),
            // ZK private formula: line[0] = n + 1 via ANCHOR (lookup below).
            Anchor::Bus => {
                drop(id_start);
                constrain_is_first(builder, cols::IS_FIRST);
            }
        }
        builder.when_first_row().assert_one(pos);

        // (C1) line ramp: constant within copy, increments by 1 at boundary
        builder.when_transition().assert_zero(line_next - line - last);

        // (C2) h constant within a copy
        builder
            .when_transition()
            .assert_zero((one.clone() - last) * (h_next - h));

        // (C3) pos increments within copy, resets to 1 at copy boundary
        builder
            .when_transition()
            .assert_zero((one.clone() - last) * (pos_next - pos - one.clone()));
        builder
            .when_transition()
            .assert_zero(last * (pos_next - one.clone()));

        // (C4) is not used: copy completeness rides the COPY tuple's `last`.
        // (C5) is not used: the gap identity is the `lo` lookup tuple below.

        // (C6) padding: is_real non-increasing; (1-is_real)*last = 0
        builder
            .when_transition()
            .assert_zero((one.clone() - is_real) * is_real_next);
        builder.assert_zero((one.clone() - is_real) * last);

        // (C7) real->pad boundary only at last
        builder
            .when_transition()
            .assert_zero((is_real - is_real_next) * (one.clone() - last));

        // (C8) end binding: last real line = id_end
        if let Some(id_end) = id_end {
            builder
                .when_transition()
                .assert_zero((is_real - is_real_next) * (line - id_end));
        }

        // ZK delta: spec-v4.1 §3's last-row variants of
        // C7/C8, is_real[N-1] * (1 - last[N-1]) = 0 and is_real[N-1] *
        // (line[N-1] - id_end) = 0, are degree 3 (the last-row selector counts
        // as degree 1). They are replaced by the single degree-2 constraint
        // is_real[N-1] = 0: the table always ends in a pad row (matrix.rs
        // reserves one), so with is_real[0] = 1 and is_real non-increasing
        // (C6) the real->pad step lies at a transition row, where the
        // transition forms of C7/C8 bind the end.
        builder.when_last_row().assert_zero(is_real);

        // --- Bus interactions ---

        // COPY lookup: (h, pos, lit, last) with mult is_real
        COPY_BUS.lookup_key(
            builder,
            [h.into(), pos.into(), lit.into(), last.into()],
            Count::bounded(is_real.into(), 1),
        );

        // MEM lookup: (line, s_u, lit) with mult is_real
        match ends {
            Ends::Public => MEM_BUS.lookup_key(
                builder,
                [line.into(), s_u.into(), lit.into()],
                Count::bounded(is_real.into(), 1),
            ),
            // (line, s_u, lit, is_real) on every row, padding included.
            Ends::Private => MEM_BUS.lookup_key(
                builder,
                [line.into(), s_u.into(), lit.into(), is_real.into()],
                Count::bounded(AB::Expr::ONE, 1),
            ),
        }

        // RANGE lookup: (hi) with mult last
        RANGE_BUS.lookup_key(builder, [hi.into()], Count::bounded(last.into(), 1));

        // RANGE lookup: lo = line - 1 - h - 2^RANGE_BITS * hi with mult last, so
        // that line - 1 - h = lo + 2^RANGE_BITS * hi with both limbs in
        // [0, 2^RANGE_BITS).
        let two_b: AB::Expr = AB::Expr::from_u32(1 << RANGE_BITS);
        let lo: AB::Expr = line.into() - one.clone() - h.into() - two_b * hi.into();
        RANGE_BUS.lookup_key(builder, [lo], Count::bounded(last.into(), 1));

        // ANCHOR (ZK private formula): row 0's line, once.
        if anchor == Anchor::Bus {
            consume_anchor(builder, line, cols::IS_FIRST);
        }
    }
}
