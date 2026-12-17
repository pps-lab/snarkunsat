use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_lookup::{Count, InteractionBuilder, LookupBus};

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
}

pub mod pv {
    pub const ID_START: usize = 0;
    pub const ID_END: usize = 1;
}

#[derive(Clone, Copy)]
pub struct HintAir;

impl<F: Field> BaseAir<F> for HintAir {
    fn width(&self) -> usize {
        cols::WIDTH
    }

    fn num_public_values(&self) -> usize {
        2
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for HintAir {
    fn eval(&self, builder: &mut AB) {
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
        let id_end: AB::Expr = public_values[pv::ID_END].into();

        // Booleanity
        builder.assert_bools([is_unit, seen, last, is_real]);

        // Boundary
        builder.when_first_row().assert_one(pos);
        builder.when_first_row().assert_eq(seen, is_unit);
        builder.when_first_row().assert_one(is_real);
        builder.when_first_row().assert_one(hidx);
        builder.when_first_row().assert_eq(line, id_start.clone());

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
        builder.when_transition().assert_zero(
            is_real_next * (seen_next - (one.clone() - last) * seen - is_unit_next),
        );
        builder.assert_zero(last * (seen - one.clone()));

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
        builder
            .when_transition()
            .assert_zero((one.clone() - last) * delta.clone());
        builder.when_transition().assert_zero(
            last * (one.clone() - delta.clone()) * (hidx_next - hidx - one.clone()),
        );
        builder
            .when_transition()
            .assert_zero(delta.clone() * (hidx_next - one.clone()));

        // (H9) real->pad boundary only at a line's end; end binding. On the
        // last row Δ is meaningless (the window wraps), so a real last row must
        // simply close a copy of line id_end.
        builder
            .when_transition()
            .assert_zero((is_real - is_real_next) * (one.clone() - delta));
        builder
            .when_transition()
            .assert_zero((is_real - is_real_next) * (line - id_end.clone()));
        builder
            .when_last_row()
            .assert_zero(is_real * (one.clone() - last));
        builder
            .when_last_row()
            .assert_zero(is_real * (line - id_end));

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
        MEM_BUS.lookup_key(
            builder,
            [line.into(), s_u.into(), lit.into()],
            Count::bounded(mem_mult, 1),
        );

        // MEM table entry: (id, hidx, lit) with multiplicity `mult`
        // Essentially send the negation of the learned unit's lit to the MEM bus,
        // so that it can be used to check for conflicts later.
        let neg_lit = AB::Expr::ZERO - lit;
        MEM_BUS.table_entry(builder, [line.into(), hidx.into(), neg_lit], mult.into());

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
    }
}
