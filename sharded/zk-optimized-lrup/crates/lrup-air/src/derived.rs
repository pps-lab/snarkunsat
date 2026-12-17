use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_lookup::{InteractionBuilder, LookupBus};

use crate::anchor::{Anchor, Ends, constrain_is_first, consume_anchor};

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

    /// [`super::AnchoredDerivedAir`] only: the row-0 flag of the ANCHOR
    /// lookup (`crate::anchor`).
    pub const IS_FIRST: usize = 7;
}

mod pv {
    pub const ID_START: usize = 0;
    pub const ID_END: usize = 1;
    pub const IS_FINAL: usize = 2;

    /// [`super::PrivDerivedAir`] ([`super::Ends::Private`]): the public
    /// values are `(id_start, is_final)`; there is no `id_end`.
    pub const PRIV_IS_FINAL: usize = 1;
}

#[derive(Clone, Copy)]
pub struct DerivedAir;

/// T_derived of the ZK private-formula variant in the shard holding T_input
/// ([`Anchor::Bus`]): [`DerivedAir`] plus an
/// `is_first` column; row 0's `id` is bound by the ANCHOR bus instead of
/// `id = id_start`.
#[derive(Clone, Copy)]
pub struct AnchoredDerivedAir;

/// T_derived of sharded ZK with private shard boundaries ([`Ends::Private`]),
/// anchored as given: by the ANCHOR bus in the shard
/// holding T_input, by the public base `id_start` elsewhere. Public values
/// `(id_start, is_final)`.
///
/// Differences from [`DerivedAir`] / [`AnchoredDerivedAir`]: no end binding
/// D7; `mult` is free on padding rows; the MEM entry is
/// `(id + is_final * (1 - is_real), 0, lit, is_real)`. A padding row's id is
/// at least the last real id plus one (D1, D6), so its MEM entry answers
/// T_conflict's padding rows only when T_conflict ends no earlier than
/// T_derived (one line later in the final shard: the terminal line).
#[derive(Clone, Copy)]
pub struct PrivDerivedAir(pub Anchor);

impl<F: Field> BaseAir<F> for PrivDerivedAir {
    fn width(&self) -> usize {
        cols::WIDTH + usize::from(self.0 == Anchor::Bus)
    }

    fn num_public_values(&self) -> usize {
        2
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for PrivDerivedAir {
    fn eval(&self, builder: &mut AB) {
        eval(builder, self.0, Ends::Private);
    }
}

impl<F: Field> BaseAir<F> for DerivedAir {
    fn width(&self) -> usize {
        cols::WIDTH
    }

    fn num_public_values(&self) -> usize {
        3
    }
}

impl<F: Field> BaseAir<F> for AnchoredDerivedAir {
    fn width(&self) -> usize {
        cols::WIDTH + 1
    }

    fn num_public_values(&self) -> usize {
        3
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for DerivedAir {
    fn eval(&self, builder: &mut AB) {
        eval(builder, Anchor::Public, Ends::Public);
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for AnchoredDerivedAir {
    fn eval(&self, builder: &mut AB) {
        eval(builder, Anchor::Bus, Ends::Public);
    }
}

fn eval<AB: InteractionBuilder<F: Field>>(builder: &mut AB, anchor: Anchor, ends: Ends) {
    {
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
        // Public ends: D7's bound `id_end - is_final`. Private ends: there is
        // no `id_end`; `is_final` shifts the padding rows' MEM entry instead.
        let (id_bound, is_final): (Option<AB::Expr>, AB::Expr) = match ends {
            Ends::Public => {
                let id_end: AB::Expr = public_values[pv::ID_END].into();
                let is_final: AB::Expr = public_values[pv::IS_FINAL].into();
                (Some(id_end - is_final.clone()), is_final)
            }
            Ends::Private => (None, public_values[pv::PRIV_IS_FINAL].into()),
        };
    
        // Initial/Boundary constraints (Row 0)
        builder.when_first_row().assert_one(is_real);
        match anchor {
            Anchor::Public => builder.when_first_row().assert_eq(id, id_start),
            // ZK private formula: id[0] = n + 1 via ANCHOR (lookup below).
            Anchor::Bus => {
                drop(id_start);
                constrain_is_first(builder, cols::IS_FIRST);
            }
        }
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
        // Private ends: `mult` is free on padding rows (their MEM entries
        // carry is_real = 0 and answer T_conflict's padding rows only).
        if ends == Ends::Public {
            builder.assert_zero((one.clone() - is_real) * mult);
        }

        // (D6)
        builder.when_transition().assert_zero((is_real - next_is_real) * (one.clone() - is_last));

        // (D7)
        if let Some(id_bound) = id_bound {
            builder.when_transition().assert_zero((is_real - next_is_real) * (id - id_bound));
        }

        // ZK delta: spec-v4.1 §3's last-row variants of
        // D6/D7, is_real[N-1] * (1 - is_last[N-1]) = 0 and is_real[N-1] *
        // (id[N-1] - id_bound) = 0, are degree 3 (the last-row selector counts
        // as degree 1). They are replaced by the single degree-2 constraint
        // is_real[N-1] = 0: the table always ends in a pad row (matrix.rs
        // reserves one), so with is_real[0] = 1 and is_real non-increasing
        // (D5) the real->pad step lies at a transition row, where the
        // transition forms of D6/D7 bind the end.
        builder.when_last_row().assert_zero(is_real);

        // COPY bus: table entry (id, pos, lit, is_last) with multiplicity `use`.
        // D1/D2 make is_last exactly the clause-final flag, so a consumer copy
        // can only close where the clause does.
        COPY_BUS.table_entry(
            builder,
            [id.into(), pos.into(), lit.into(), is_last.into()],
            use_val.into(),
        );

        // MEM bus: table entry (id, 0, lit) with multiplicity `mult`
        match ends {
            Ends::Public => MEM_BUS.table_entry(
                builder,
                [id.into(), AB::Expr::ZERO, lit.into()],
                mult.into(),
            ),
            // (id + is_final * (1 - is_real), 0, lit, is_real). Real rows:
            // (id, 0, lit, 1), the clause literal. Padding rows: the pad id
            // (plus one in the final shard), with is_real = 0.
            Ends::Private => {
                let pad: AB::Expr = one.clone() - is_real.into();
                MEM_BUS.table_entry(
                    builder,
                    [id.into() + is_final * pad, AB::Expr::ZERO, lit.into(), is_real.into()],
                    mult.into(),
                );
            }
        }

        // ANCHOR (ZK private formula): row 0's id, once.
        if anchor == Anchor::Bus {
            consume_anchor(builder, id, cols::IS_FIRST);
        }
    }
}