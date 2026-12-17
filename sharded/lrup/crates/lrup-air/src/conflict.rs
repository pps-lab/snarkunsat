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
    pub const POS: usize = 2;
    pub const LIT: usize = 3;
    pub const S_U: usize = 4;
    pub const LAST: usize = 5;
    pub const HI: usize = 6;
    pub const IS_REAL: usize = 7;

    pub const WIDTH: usize = 8;
}

mod pv {
    pub const ID_START: usize = 0;
    pub const ID_END: usize = 1;
}

#[derive(Clone, Copy)]
pub struct ConflictAir;

impl<F: Field> BaseAir<F> for ConflictAir {
    fn width(&self) -> usize {
        cols::WIDTH
    }

    fn num_public_values(&self) -> usize {
        2
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for ConflictAir {
    fn eval(&self, builder: &mut AB) {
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
        let id_end: AB::Expr = public_values[pv::ID_END].into();

        // Booleanity
        builder.assert_bools([last, is_real]);

        // Boundary: row 0
        builder.when_first_row().assert_one(is_real);
        builder.when_first_row().assert_eq(line, id_start);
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

        // (C7) real->pad boundary only at last; final row must be last
        builder
            .when_transition()
            .assert_zero((is_real - is_real_next) * (one.clone() - last));
        builder
            .when_last_row()
            .assert_zero(is_real * (one.clone() - last));

        // (C8) end binding: last real line = id_end
        builder
            .when_transition()
            .assert_zero((is_real - is_real_next) * (line - id_end.clone()));
        builder.when_last_row().assert_zero(is_real * (line - id_end));

        // --- Bus interactions ---

        // COPY lookup: (h, pos, lit, last) with mult is_real
        COPY_BUS.lookup_key(
            builder,
            [h.into(), pos.into(), lit.into(), last.into()],
            Count::bounded(is_real.into(), 1),
        );

        // MEM lookup: (line, s_u, lit) with mult is_real
        MEM_BUS.lookup_key(
            builder,
            [line.into(), s_u.into(), lit.into()],
            Count::bounded(is_real.into(), 1),
        );

        // RANGE lookup: (hi) with mult last
        RANGE_BUS.lookup_key(builder, [hi.into()], Count::bounded(last.into(), 1));

        // RANGE lookup: lo = line - 1 - h - 2^RANGE_BITS * hi with mult last, so
        // that line - 1 - h = lo + 2^RANGE_BITS * hi with both limbs in
        // [0, 2^RANGE_BITS).
        let two_b: AB::Expr = AB::Expr::from_u32(1 << RANGE_BITS);
        let lo: AB::Expr = line.into() - one.clone() - h.into() - two_b * hi.into();
        RANGE_BUS.lookup_key(builder, [lo], Count::bounded(last.into(), 1));
    }
}
