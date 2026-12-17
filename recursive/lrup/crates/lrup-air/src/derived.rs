use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_lookup::{InteractionBuilder, LookupBus};

const COPY_BUS: LookupBus<'static> = LookupBus::new("copy");
const MEM_BUS: LookupBus<'static> = LookupBus::new("mem");

mod cols {
    pub const ID: usize = 0;
    pub const POS: usize = 1;
    pub const LIT: usize = 2;
    pub const IS_LAST: usize = 3;
    pub const USE: usize = 4;
    pub const MULT: usize = 5;
    pub const IS_REAL: usize = 6;

    pub const WIDTH: usize = 7;
}

mod pv {
    pub const ID_START: usize = 0;
    pub const ID_END: usize = 1;
    pub const IS_FINAL: usize = 2;
}

#[derive(Clone, Copy)]
pub struct DerivedAir;

impl<F: Field> BaseAir<F> for DerivedAir {
    fn width(&self) -> usize {
        cols::WIDTH
    }

    fn num_public_values(&self) -> usize {
        3
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for DerivedAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.current_slice();
        let next = main.next_slice();

        let id = local[cols::ID];
        let pos = local[cols::POS];
        let lit = local[cols::LIT];
        let is_last = local[cols::IS_LAST];
        let is_real = local[cols::IS_REAL];
        let use_val = local[cols::USE];
        let mult = local[cols::MULT];
        let next_id = next[cols::ID];
        let next_pos = next[cols::POS];
        let next_is_real = next[cols::IS_REAL];

        let one = AB::Expr::ONE;

        // Booleanity of columns
        builder.assert_bools([is_last, is_real]);

        // Load public values
        let public_values = builder.public_values();
        let id_start: AB::Expr = public_values[pv::ID_START].into();
        let id_end: AB::Expr = public_values[pv::ID_END].into();
        let is_final: AB::Expr = public_values[pv::IS_FINAL].into();
        let id_bound = id_end - is_final;
    
        // Initial/Boundary constraints (Row 0)
        builder.when_first_row().assert_one(is_real);
        builder.when_first_row().assert_eq(id, id_start);
        builder.when_first_row().assert_one(pos);

        // (D1)
        builder.when_transition().assert_zero(next_id - id - is_last);

        // (D2)
        builder.when_transition().assert_zero((is_last - one.clone()) * (pos - next_pos + one.clone()));
        builder.when_transition().assert_zero(is_last * (next_pos - one.clone()));

        // (D3), (D4) are not used: no `len` column (copy completeness rides
        // the COPY tuple's is_last slot), and `use` constancy follows from
        // COPY balance.

        // (D5) Padding zeroing of use/mult stays: under sharding the pad id is
        // the next shard's id_start, so these tuples would be citable.
        builder.when_transition().assert_zero((one.clone() - is_real) * next_is_real);
        builder.assert_zero((one.clone() - is_real) * use_val);
        builder.assert_zero((one.clone() - is_real) * mult);

        // (D6)
        builder.when_transition().assert_zero((is_real - next_is_real) * (one.clone() - is_last));
        builder.when_last_row().assert_zero(is_real * (one.clone() - is_last));

        // (D7)
        builder.when_transition().assert_zero((is_real - next_is_real) * (id - id_bound.clone()));
        builder.when_last_row().assert_zero(is_real * (id - id_bound));

        // COPY bus: table entry (id, pos, lit, is_last) with multiplicity `use`.
        // D1/D2 make is_last exactly the clause-final flag, so a consumer copy
        // can only close where the clause does.
        COPY_BUS.table_entry(
            builder,
            [id.into(), pos.into(), lit.into(), is_last.into()],
            use_val.into(),
        );

        // MEM bus: table entry (id, 0, lit) with multiplicity `mult`
        MEM_BUS.table_entry(
            builder,
            [id.into(), AB::Expr::ZERO, lit.into()],
            mult.into(),
        );

    }
}