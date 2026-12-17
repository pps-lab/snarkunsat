use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_lookup::{InteractionBuilder, LookupBus};
use p3_matrix::dense::RowMajorMatrix;

/// log2 of T_range's height: the range table holds 0..2^RANGE_BITS.
///
/// Every range value the AIRs look up lies in [0, 2^RANGE_BITS): the unit-order
/// offsets `hidx - 1 - s_u` (so a derived clause has at most 2^RANGE_BITS unit
/// hints, spec §0.5) and the two limbs `lo`, `hi` of each id gap
/// `line - 1 - h = lo + 2^RANGE_BITS * hi` (spec §1 P1, P2).
pub const RANGE_BITS: usize = 20;

/// T_range's height, 2^[`RANGE_BITS`].
pub const RANGE_ROWS: usize = 1 << RANGE_BITS;

// Completeness: two limbs cover every id gap below MAX_ID = 2^29 (spec §6).
// Soundness over Goldilocks: 2^(2·RANGE_BITS) + 2^29 < p (P1) and
// 2^RANGE_BITS + H < p (P2), spec §1.
const _: () = assert!(2 * RANGE_BITS >= 29 && 2 * RANGE_BITS <= 62);

const RANGE_BUS: LookupBus<'static> = LookupBus::new("range");

mod cols {
    pub const VAL: usize = 0;

    pub const PREPROCESSED_WIDTH: usize = 1;

    // main trace (same index space, different matrix)
    pub const MULT: usize = 0;

    pub const MAIN_WIDTH: usize = 1;
}

/// T_range: the preprocessed range table 0..2^[`RANGE_BITS`].
#[derive(Clone, Copy)]
pub struct RangeAir;

impl<F: Field> BaseAir<F> for RangeAir {
    fn width(&self) -> usize {
        cols::MAIN_WIDTH
    }

    fn preprocessed_width(&self) -> usize {
        cols::PREPROCESSED_WIDTH
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let v: Vec<F> = (0..RANGE_ROWS).map(|i| F::from_u64(i as u64)).collect();
        Some(RowMajorMatrix::new(v, cols::PREPROCESSED_WIDTH))
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for RangeAir {
    fn eval(&self, builder: &mut AB) {
        let preprocessed = builder.preprocessed().clone();
        let val = preprocessed.current_slice()[cols::VAL];
        let mult = builder.main().current_slice()[cols::MULT];

        RANGE_BUS.table_entry(builder, [val.into()], mult.into());
    }
}

/// T_range of the shard holding a **private** formula's T_input
/// (`crate::input_private`). Same preprocessed value column, main `mult`
/// column and RANGE bus entry as [`RangeAir`], plus two constraints on the
/// value column: first row `val = 0`, transition rows `val' = val + 1`.
///
/// In private mode shard 0's preprocessed commitment (skeleton and T_range
/// together) is never recomputed by anyone, so the value column must pin
/// itself. With the height fixed at 2^[`RANGE_BITS`] by the verifier (degree
/// bits), it is then exactly `0..2^RANGE_BITS`. Shards without T_input keep
/// [`RangeAir`], whose commitment is a public constant.
///
/// The transition constraint reads `val` at the next row; the default
/// `preprocessed_next_row_columns` (every column) is kept, so the value column
/// is opened at `zeta_next` (as `RangeAir`'s already is).
#[derive(Clone, Copy, Debug)]
pub struct PrivateRangeAir;

impl<F: Field> BaseAir<F> for PrivateRangeAir {
    fn width(&self) -> usize {
        <RangeAir as BaseAir<F>>::width(&RangeAir)
    }

    fn preprocessed_width(&self) -> usize {
        <RangeAir as BaseAir<F>>::preprocessed_width(&RangeAir)
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        <RangeAir as BaseAir<F>>::preprocessed_trace(&RangeAir)
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for PrivateRangeAir {
    fn eval(&self, builder: &mut AB) {
        let preprocessed = builder.preprocessed().clone();
        let val = preprocessed.current_slice()[cols::VAL];
        let val_next = preprocessed.next_slice()[cols::VAL];

        builder.when_first_row().assert_zero(val);
        builder
            .when_transition()
            .assert_zero(val_next.into() - val.into() - AB::Expr::ONE);

        RangeAir.eval(builder);
    }
}
