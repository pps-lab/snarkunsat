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
    pub const HIDX: usize = 2;
    pub const POS: usize = 3;
    pub const LIT: usize = 4;
    pub const IS_UNIT: usize = 5;
    /// Non-unit rows: unit index of the certifying base row.
    /// Unit row: `hidx - 1 - hi`, carrying the high limb of the id gap.
    pub const S_U: usize = 6;
    pub const SEEN: usize = 7;
    pub const LAST: usize = 8;
    pub const MULT: usize = 9;
    pub const IS_REAL: usize = 10;

    pub const WIDTH: usize = 11;

    /// [`super::AnchoredHintAir`] only: the row-0 flag of the ANCHOR lookup.
    pub const IS_FIRST: usize = 11;
}

pub mod pv {
    pub const ID_START: usize = 0;
    pub const ID_END: usize = 1;
}

#[derive(Clone, Copy)]
pub struct HintAir;

/// T_hint of the ZK private-formula variant in the shard holding T_input
/// ([`Anchor::Bus`]): [`HintAir`] plus an `is_first`
/// column; row 0's `line` is bound by the ANCHOR bus instead of
/// `line = id_start`.
#[derive(Clone, Copy)]
pub struct AnchoredHintAir;

/// T_hint of sharded ZK with private shard boundaries ([`Ends::Private`]),
/// anchored as given. Public value `(id_start)`.
///
/// Differences from [`HintAir`] / [`AnchoredHintAir`]: no end binding (the
/// second conjunct of H9); both MEM tuples carry `is_real` as a fourth
/// element (1 on every row that takes part: padding rows neither look up nor
/// provide, H6).
#[derive(Clone, Copy)]
pub struct PrivHintAir(pub Anchor);

impl<F: Field> BaseAir<F> for PrivHintAir {
    fn width(&self) -> usize {
        cols::WIDTH + usize::from(self.0 == Anchor::Bus)
    }

    fn num_public_values(&self) -> usize {
        1
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for PrivHintAir {
    fn eval(&self, builder: &mut AB) {
        eval(builder, self.0, Ends::Private);
    }
}

impl<F: Field> BaseAir<F> for HintAir {
    fn width(&self) -> usize {
        cols::WIDTH
    }

    fn num_public_values(&self) -> usize {
        2
    }
}

impl<F: Field> BaseAir<F> for AnchoredHintAir {
    fn width(&self) -> usize {
        cols::WIDTH + 1
    }

    fn num_public_values(&self) -> usize {
        2
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for HintAir {
    fn eval(&self, builder: &mut AB) {
        eval(builder, Anchor::Public, Ends::Public);
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for AnchoredHintAir {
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
        let hidx = local[cols::HIDX];
        let pos = local[cols::POS];
        let lit = local[cols::LIT];
        let is_unit = local[cols::IS_UNIT];
        let s_u = local[cols::S_U];
        let seen = local[cols::SEEN];
        let last = local[cols::LAST];
        let mult = local[cols::MULT];
        let is_real = local[cols::IS_REAL];

        let line_next = next[cols::LINE];
        let h_next = next[cols::H];
        let hidx_next = next[cols::HIDX];
        let pos_next = next[cols::POS];
        let is_unit_next = next[cols::IS_UNIT];
        let seen_next = next[cols::SEEN];
        let is_real_next = next[cols::IS_REAL];

        let one = AB::Expr::ONE;
        let two_b: AB::Expr = AB::Expr::from_u32(1 << RANGE_BITS);

        // Δ = line[i+1] - line[i]: 1 exactly on the final row of a line's
        // final copy. Only ever used inside
        // transition constraints, never in an interaction.
        let delta: AB::Expr = line_next.into() - line.into();

        let public_values = builder.public_values();
        let id_start: AB::Expr = public_values[pv::ID_START].into();
        // Private ends: the only public value is `id_start`.
        let id_end: Option<AB::Expr> =
            (ends == Ends::Public).then(|| public_values[pv::ID_END].into());

        // Booleanity
        builder.assert_bools([is_unit, seen, last, is_real]);

        // Boundary
        builder.when_first_row().assert_one(pos);
        builder.when_first_row().assert_eq(seen, is_unit);
        builder.when_first_row().assert_one(is_real);
        builder.when_first_row().assert_one(hidx);
        match anchor {
            Anchor::Public => builder.when_first_row().assert_eq(line, id_start.clone()),
            // ZK private formula: line[0] = n + 1 via ANCHOR (lookup below).
            Anchor::Bus => constrain_is_first(builder, cols::IS_FIRST),
        }

        // (H1) h, hidx constant within a copy
        builder
            .when_transition()
            .assert_zero((one.clone() - last) * (h_next - h));
        builder
            .when_transition()
            .assert_zero((one.clone() - last) * (hidx_next - hidx));

        // (H2) pos increments within copy, resets to 1 at copy boundary
        builder
            .when_transition()
            .assert_zero((one.clone() - last) * (pos_next - pos - one.clone()));
        builder
            .when_transition()
            .assert_zero(last * (pos_next - one.clone()));

        // (H3) is not used: copy completeness rides the COPY tuple's `last`.

        // (H4) The first constraint says: When the next row is a real row,
        //  * If the current row is not the last row of a copy, then the next row's
        //    `seen` value is the current row's `seen` value plus the next row's `is_unit`
        //  * If the current row is the last row of a copy, then the next row's `seen`
        //    value is the next row's `is_unit` value.
        // The second constraint says: When the current row is the last row of a copy,
        // the current row's `seen` value is 1.
        // Exactly one unit row per copy is load-bearing twice: unit-index
        // uniqueness, and gap-check coverage (the id-gap lookups fire there).
        //
        // ZK delta: the recurrence is emitted in degree 2,
        //   is_real' * (seen' - seen + last - is_unit') = 0,
        // instead of spec-v4.1 §3's degree-3
        //   is_real' * (seen' - (1 - last) * seen - is_unit') = 0.
        // They are equal on every row satisfying last * (seen - 1) = 0 (emitted
        // on every row, first): there last * seen = last, so
        // (1 - last) * seen = seen - last.
        builder.assert_zero(last * (seen - one.clone()));
        builder.when_transition().assert_zero(
            is_real_next * (seen_next - seen + last - is_unit_next),
        );

        // (H5) is not used: the gap identity is the R_gap lookup tuple.

        // (H6) padding constraints
        builder
            .when_transition()
            .assert_zero((one.clone() - is_real) * is_real_next);
        builder.assert_zero((one.clone() - is_real) * (one.clone() - is_unit));
        builder.assert_zero((one.clone() - is_real) * last);
        builder.assert_zero((one.clone() - is_real) * mult);

        // (H7) If this is not a unit, mult is 0.
        builder.assert_zero((one.clone() - is_unit) * mult);

        // (H8) line/hidx ramp over Δ: line is constant within a copy; on a
        // copy-final row hidx steps by one (Δ = 0) or resets to 1 (Δ = 1).
        // Booleanity of Δ is implied (Δ ∉ {0,1} would force hidx = 0).
        //
        // ZK delta: the step is emitted in degree 2,
        //   (last - Δ) * (hidx' - hidx - 1) = 0,
        // instead of spec-v4.1 §3's degree-3 last * (1 - Δ) * (hidx' - hidx - 1).
        // The first conjunct (1 - last) * Δ = 0 gives last * Δ = Δ, so
        // last * (1 - Δ) = last - Δ on every transition row.
        builder
            .when_transition()
            .assert_zero((one.clone() - last) * delta.clone());
        builder.when_transition().assert_zero(
            (last.into() - delta.clone()) * (hidx_next - hidx - one.clone()),
        );
        builder
            .when_transition()
            .assert_zero(delta.clone() * (hidx_next - one.clone()));

        // (H9) real->pad boundary only at a line's end; end binding.
        builder
            .when_transition()
            .assert_zero((is_real - is_real_next) * (one.clone() - delta));
        if let Some(id_end) = id_end {
            builder
                .when_transition()
                .assert_zero((is_real - is_real_next) * (line - id_end));
        }
        // ZK delta: spec-v4.1 §3's last-row variants
        // is_real[N-1] * (1 - last[N-1]) = 0 and is_real[N-1] * (line[N-1] -
        // id_end) = 0 are degree 3 (the last-row selector counts as degree 1).
        // They are replaced by the single degree-2 constraint is_real[N-1] = 0:
        // the table always ends in a pad row (matrix.rs reserves one), so with
        // is_real[0] = 1 (boundary) and is_real non-increasing (H6) the
        // real->pad step lies at a transition row, where the two transition
        // conjuncts above bind the end exactly as the last-row variants did.
        builder.when_last_row().assert_zero(is_real);

        // --- Bus interactions (current row only) ---

        // COPY lookup: (h, pos, lit, last) with mult is_real
        COPY_BUS.lookup_key(
            builder,
            [h.into(), pos.into(), lit.into(), last.into()],
            Count::bounded(is_real.into(), 1),
        );

        // MEM lookup: (line, s_u, lit) with mult (1 - is_unit)
        // H6 forces is_unit=1 on padding, so this is naturally 0 on pad rows
        let mem_mult: AB::Expr = one.clone() - is_unit;
        match ends {
            Ends::Public => MEM_BUS.lookup_key(
                builder,
                [line.into(), s_u.into(), lit.into()],
                Count::bounded(mem_mult, 1),
            ),
            Ends::Private => MEM_BUS.lookup_key(
                builder,
                [line.into(), s_u.into(), lit.into(), is_real.into()],
                Count::bounded(mem_mult, 1),
            ),
        }

        // MEM table entry: (id, hidx, lit) with multiplicity `mult`
        // Essentially send the negation of the learned unit's lit to the MEM bus,
        // so that it can be used to check for conflicts later.
        let neg_lit = AB::Expr::ZERO - lit;
        match ends {
            Ends::Public => {
                MEM_BUS.table_entry(builder, [line.into(), hidx.into(), neg_lit], mult.into())
            }
            Ends::Private => MEM_BUS.table_entry(
                builder,
                [line.into(), hidx.into(), neg_lit, is_real.into()],
                mult.into(),
            ),
        }

        // R_ord: (hidx - 1 - s_u) on every real row. Non-unit rows: the order
        // check s_u < hidx. Unit row: the high limb `hi` of the id gap.
        let r_ord: AB::Expr = hidx.into() - one.clone() - s_u.into();
        RANGE_BUS.lookup_key(
            builder,
            [r_ord.clone()],
            Count::bounded(is_real.into(), 1),
        );

        // R_gap: the low limb line - 1 - h - 2^RANGE_BITS * hi, on the unit row only.
        // Gated by is_real too: padding has is_unit = 1 and an out-of-range gap.
        let r_gap: AB::Expr = line.into() - one.clone() - h.into() - two_b * r_ord;
        RANGE_BUS.lookup_key(
            builder,
            [r_gap],
            Count::bounded(is_unit.into() * is_real.into(), 1),
        );

        // ANCHOR (ZK private formula): row 0's line, once.
        if anchor == Anchor::Bus {
            consume_anchor(builder, line, cols::IS_FIRST);
        }
    }
}
