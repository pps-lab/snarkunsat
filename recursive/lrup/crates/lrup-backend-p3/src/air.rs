//! The batch's AIR type: one enum over the five lrup AIRs.
//!
//! [`LrupProofAir`] forwards every `BaseAir` method, not just the ones the
//! inner AIRs override today. p3 0.9 reads several of them on the prove/verify path
//! (`main_next_row_columns` / `preprocessed_next_row_columns` decide which
//! columns are opened at the next row, `periodic_*` are evaluated and bound
//! into the transcript, `public_boundary_io` and `boolean_columns` decide
//! what the backend binds or refuses), and p3-air warns that a wrapper which
//! forgets one silently falls back to the default. [`PaddedInputAir`] is
//! narrower: it forwards only what `InputAir` overrides today (width,
//! preprocessed width and trace, public values) and leaves the rest at the
//! defaults; `wrapper_forwards_every_base_air_method` compares it with
//! `InputAir` method by method, so a new override there is caught.
//!
//! [`LrupProofAir::PrivateInput`] is T_input of the private-formula mode
//! ([`PrivateInputAir`], `lrup_air::input_private`): a separate definition
//! with its own constraints and one public value `n`, used in place of
//! [`LrupProofAir::Input`] in shard 0 of a private-mode proof. Every method is
//! forwarded to it like to the other arms. [`LrupProofAir::PrivateRange`]
//! (`PrivateRangeAir`) is that shard's T_range, with its value column
//! constrained, since no one recomputes that shard's preprocessed commitment.

use std::borrow::Cow;

use p3_air::{Air, BaseAir, BoundaryPublic};
use p3_field::{ExtensionField, Field};
use p3_lookup::InteractionBuilder;
use p3_matrix::dense::RowMajorMatrix;

use lrup_air::conflict::ConflictAir;
use lrup_air::derived::DerivedAir;
use lrup_air::hint::HintAir;
use lrup_air::input::InputAir;
use lrup_air::input_private::PrivateInputAir;
use lrup_air::range::{PrivateRangeAir, RangeAir};

/// T_input, with its preprocessed skeleton padded to `height` rows.
///
/// `height` is the next power of two of the formula's literal count (the
/// minimum, and what `InputAir` itself produces) unless the configuration
/// needs taller tables: p3 0.9's `HidingFriPcs` refuses to commit a matrix
/// shorter than its hiding budget, so the ZK config raises every table to a
/// floor. Extra rows are the spec's pad rows `(0, 0, 0, 0)` with `use = 0`,
/// exactly like the ones `InputAir` already appends (spec §2: heights are
/// independent powers of two; T_input has no local constraints).
///
/// The fields are private so `height` is always a power of two at least the
/// skeleton's: a shorter height would truncate the formula, and a
/// non-power-of-two one would break the verifier's fixed-height check.
#[derive(Clone)]
pub struct PaddedInputAir {
    air: InputAir,
    height: usize,
}

impl PaddedInputAir {
    /// T_input at its minimum height.
    pub fn new(air: InputAir) -> Self {
        let height = air.padded_height();
        Self { air, height }
    }

    /// T_input padded to at least `min_height` rows (a power of two).
    pub fn with_min_height(air: InputAir, min_height: usize) -> Self {
        assert!(min_height.is_power_of_two(), "T_input height must be a power of two");
        let height = air.padded_height().max(min_height);
        Self { air, height }
    }

    /// The wrapped AIR.
    pub fn inner(&self) -> &InputAir {
        &self.air
    }

    /// Rows of the preprocessed skeleton: a power of two.
    pub fn height(&self) -> usize {
        self.height
    }
}

impl<F: Field> BaseAir<F> for PaddedInputAir {
    fn width(&self) -> usize {
        <InputAir as BaseAir<F>>::width(&self.air)
    }

    fn preprocessed_width(&self) -> usize {
        <InputAir as BaseAir<F>>::preprocessed_width(&self.air)
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let mut m = <InputAir as BaseAir<F>>::preprocessed_trace(&self.air)?;
        assert!(
            m.values.len() <= self.height * m.width,
            "T_input skeleton is taller than its padded height"
        );
        m.values.resize(self.height * m.width, F::ZERO);
        Some(m)
    }

    fn num_public_values(&self) -> usize {
        <InputAir as BaseAir<F>>::num_public_values(&self.air)
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for PaddedInputAir {
    fn eval(&self, builder: &mut AB) {
        self.air.eval(builder)
    }
}

#[derive(Clone)]
pub enum LrupProofAir {
    Input(PaddedInputAir),
    /// T_input of a private formula (shard 0 of a private-mode proof).
    PrivateInput(PrivateInputAir),
    Derived(DerivedAir),
    Hint(HintAir),
    Conflict(ConflictAir),
    Range(RangeAir),
    /// T_range of shard 0 of a private-mode proof (value column constrained).
    PrivateRange(PrivateRangeAir),
}

/// Call `$method` on the wrapped AIR through its `BaseAir<F>` impl.
macro_rules! forward {
    ($self:ident, $F:ty, $method:ident ( $($arg:expr),* )) => {
        match $self {
            Self::Input(a) => <PaddedInputAir as BaseAir<$F>>::$method(a $(, $arg)*),
            Self::PrivateInput(a) => <PrivateInputAir as BaseAir<$F>>::$method(a $(, $arg)*),
            Self::Derived(a) => <DerivedAir as BaseAir<$F>>::$method(a $(, $arg)*),
            Self::Hint(a) => <HintAir as BaseAir<$F>>::$method(a $(, $arg)*),
            Self::Conflict(a) => <ConflictAir as BaseAir<$F>>::$method(a $(, $arg)*),
            Self::Range(a) => <RangeAir as BaseAir<$F>>::$method(a $(, $arg)*),
            Self::PrivateRange(a) => <PrivateRangeAir as BaseAir<$F>>::$method(a $(, $arg)*),
        }
    };
}

impl<F: Field> BaseAir<F> for LrupProofAir {
    fn width(&self) -> usize {
        forward!(self, F, width())
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        match self {
            // Test-only forgeries (feature `test-hooks`; a no-op otherwise).
            Self::PrivateInput(a) => {
                let mut m = <PrivateInputAir as BaseAir<F>>::preprocessed_trace(a)?;
                crate::test_hooks::edit_private_skeleton(&mut m);
                Some(m)
            }
            _ => forward!(self, F, preprocessed_trace()),
        }
    }

    fn preprocessed_width(&self) -> usize {
        forward!(self, F, preprocessed_width())
    }

    fn num_periodic_columns(&self) -> usize {
        forward!(self, F, num_periodic_columns())
    }

    fn periodic_columns(&self) -> Cow<'_, [Vec<F>]> {
        forward!(self, F, periodic_columns())
    }

    fn periodic_periods(&self) -> Vec<usize> {
        forward!(self, F, periodic_periods())
    }

    fn periodic_evaluations<EF>(&self, point: &[EF]) -> Option<Vec<EF>>
    where
        EF: ExtensionField<F>,
    {
        match self {
            Self::Input(a) => <PaddedInputAir as BaseAir<F>>::periodic_evaluations(a, point),
            Self::PrivateInput(a) => <PrivateInputAir as BaseAir<F>>::periodic_evaluations(a, point),
            Self::Derived(a) => <DerivedAir as BaseAir<F>>::periodic_evaluations(a, point),
            Self::Hint(a) => <HintAir as BaseAir<F>>::periodic_evaluations(a, point),
            Self::Conflict(a) => <ConflictAir as BaseAir<F>>::periodic_evaluations(a, point),
            Self::Range(a) => <RangeAir as BaseAir<F>>::periodic_evaluations(a, point),
            Self::PrivateRange(a) => <PrivateRangeAir as BaseAir<F>>::periodic_evaluations(a, point),
        }
    }

    fn periodic_statement(&self) -> Vec<u8> {
        forward!(self, F, periodic_statement())
    }

    fn periodic_values(&self, row_index: usize) -> Vec<F> {
        forward!(self, F, periodic_values(row_index))
    }

    fn periodic_columns_matrix(&self) -> Option<RowMajorMatrix<F>> {
        forward!(self, F, periodic_columns_matrix())
    }

    fn main_next_row_columns(&self) -> Vec<usize> {
        forward!(self, F, main_next_row_columns())
    }

    fn preprocessed_next_row_columns(&self) -> Vec<usize> {
        forward!(self, F, preprocessed_next_row_columns())
    }

    fn num_constraints(&self) -> Option<usize> {
        forward!(self, F, num_constraints())
    }

    fn max_constraint_degree(&self) -> Option<usize> {
        forward!(self, F, max_constraint_degree())
    }

    fn num_public_values(&self) -> usize {
        forward!(self, F, num_public_values())
    }

    fn public_boundary_io(&self) -> &[BoundaryPublic] {
        forward!(self, F, public_boundary_io())
    }

    fn assumes_boolean_trace(&self) -> bool {
        forward!(self, F, assumes_boolean_trace())
    }

    fn boolean_columns(&self) -> usize {
        forward!(self, F, boolean_columns())
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for LrupProofAir {
    fn eval(&self, builder: &mut AB) {
        match self {
            Self::Input(a) => a.eval(builder),
            Self::PrivateInput(a) => a.eval(builder),
            Self::Derived(a) => a.eval(builder),
            Self::Hint(a) => a.eval(builder),
            Self::Conflict(a) => a.eval(builder),
            Self::Range(a) => a.eval(builder),
            Self::PrivateRange(a) => a.eval(builder),
        }
    }
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeCharacteristicRing;
    use p3_goldilocks::Goldilocks;

    use super::*;

    /// The padded skeleton is `InputAir`'s, then pad rows `(0, 0, 0, 0)`.
    #[test]
    fn padded_input_extends_with_pad_rows() {
        type F = Goldilocks;
        let input = InputAir { id_start: 1, clauses: vec![vec![1, 2], vec![-1]] };
        let base = BaseAir::<F>::preprocessed_trace(&input).unwrap();
        assert_eq!(base.values.len(), 4 * 4);
        let padded = PaddedInputAir::with_min_height(input, 16);
        let m = BaseAir::<F>::preprocessed_trace(&padded).unwrap();
        assert_eq!(m.values.len(), 16 * 4);
        assert_eq!(m.values[..16], base.values[..]);
        assert!(m.values[16..].iter().all(|v| *v == F::ZERO));
    }

    /// The private skeleton of a tiny formula: rows, `inv = lit⁻¹`,
    /// `is_final`, the reserved pad row; declared width = real width; the
    /// height rule; the refusals; and the honest skeleton satisfies its
    /// constraints with `n` and only `n`.
    #[test]
    fn private_input_skeleton() {
        use lrup_air::input_private::{PrivateInputError as E, private_input_height};
        use p3_field::Field;
        type F = Goldilocks;
        let f = |v: i64| if v < 0 { -F::from_u64(v.unsigned_abs()) } else { F::from_u64(v as u64) };

        let air = PrivateInputAir::new(vec![vec![1, -2], vec![-3]], None).unwrap();
        assert_eq!((air.height(), air.num_clauses()), (4, 2), "3 literals + the reserved pad row");
        assert_eq!(BaseAir::<F>::num_public_values(&air), 1);
        let m = BaseAir::<F>::preprocessed_trace(&air).unwrap();
        assert_eq!((m.width, m.values.len()), (7, 4 * 7));
        assert_eq!(BaseAir::<F>::preprocessed_width(&air), m.width, "declared = real width");
        let inv = |v: i64| f(v).inverse();
        //          id    pos   lit    last  real  inv      final
        let expect: Vec<F> = [
            [f(1), f(1), f(1), f(0), f(1), inv(1), f(0)],
            [f(1), f(2), f(-2), f(1), f(1), inv(-2), f(0)],
            [f(2), f(1), f(-3), f(1), f(1), inv(-3), f(1)],
            [F::ZERO; 7],
        ]
        .concat();
        assert_eq!(m.values, expect);

        // The honest skeleton (with `use` on real rows) satisfies I1'-I8' and N
        // with n = 2, and not with n = 3.
        let main = RowMajorMatrix::new(vec![f(2), f(1), f(1), F::ZERO], 1);
        assert!(p3_air::check_all_constraints(&air, &main, &[f(2)], None).is_ok());
        assert!(!p3_air::check_all_constraints(&air, &main, &[f(3)], None).is_ok());
        // `use` on the pad row breaks I5'.
        let main = RowMajorMatrix::new(vec![f(2), f(1), f(1), F::ONE], 1);
        assert!(!p3_air::check_all_constraints(&air, &main, &[f(2)], None).is_ok());

        // Height rule: (rows + 1).next_power_of_two(), optionally raised to a cap.
        assert_eq!(private_input_height(3, None), Ok(4));
        assert_eq!(private_input_height(4, None), Ok(8));
        assert_eq!(private_input_height(4, Some(16)), Ok(16));
        assert_eq!(private_input_height(4, Some(4)), Err(E::TooShort { height: 4, needed: 8 }));
        assert_eq!(private_input_height(4, Some(12)), Err(E::NotPowerOfTwo { height: 12 }));
        let wide = PrivateInputAir::with_height(vec![vec![1, 2, 3]], 16).unwrap();
        let m = BaseAir::<F>::preprocessed_trace(&wide).unwrap();
        assert!(m.values[3 * 7..].iter().all(|v| *v == F::ZERO));
        assert!(PrivateInputAir::with_height(vec![vec![1, 2, 3]], 2).is_err());

        // Refusals: only empty formulas, empty clauses and zero literals. Any
        // nonzero i32 is a literal (no variable-index bound).
        assert_eq!(PrivateInputAir::new(vec![], None).unwrap_err(), E::NoClauses);
        assert_eq!(
            PrivateInputAir::new(vec![vec![1], vec![]], None).unwrap_err(),
            E::EmptyClause { id: 2 }
        );
        assert_eq!(
            PrivateInputAir::new(vec![vec![1], vec![2, 0]], None).unwrap_err(),
            E::ZeroLiteral { id: 2 }
        );
        let big = PrivateInputAir::new(vec![vec![i32::MAX, i32::MIN, (1 << 20) + 1]], None).unwrap();
        let m = BaseAir::<F>::preprocessed_trace(&big).unwrap();
        assert_eq!(m.values[2 * 7 + 2], f(1 << 20) + F::ONE);
        let main = RowMajorMatrix::new(vec![F::ZERO; 4], 1);
        assert!(p3_air::check_all_constraints(&big, &main, &[f(1)], None).is_ok());

        // A clause-less shape: all zero, at its height.
        let shape = PrivateInputAir::shape(8);
        let m = BaseAir::<F>::preprocessed_trace(&shape).unwrap();
        assert_eq!(m.values, vec![F::ZERO; 8 * 7]);
        assert_eq!(BaseAir::<F>::preprocessed_width(&shape), m.width);
    }

    /// Every forwarded method agrees with the wrapped AIR's own answer.
    #[test]
    fn wrapper_forwards_every_base_air_method() {
        type F = Goldilocks;
        fn check<A: BaseAir<F>>(wrapped: &LrupProofAir, inner: &A) {
            let w = wrapped;
            assert_eq!(BaseAir::<F>::width(w), inner.width());
            assert_eq!(BaseAir::<F>::preprocessed_width(w), inner.preprocessed_width());
            assert_eq!(
                BaseAir::<F>::preprocessed_trace(w).map(|m| m.values),
                inner.preprocessed_trace().map(|m| m.values)
            );
            assert_eq!(BaseAir::<F>::num_periodic_columns(w), inner.num_periodic_columns());
            assert_eq!(BaseAir::<F>::periodic_columns(w), inner.periodic_columns());
            assert_eq!(BaseAir::<F>::periodic_statement(w), inner.periodic_statement());
            assert_eq!(BaseAir::<F>::main_next_row_columns(w), inner.main_next_row_columns());
            assert_eq!(
                BaseAir::<F>::preprocessed_next_row_columns(w),
                inner.preprocessed_next_row_columns()
            );
            assert_eq!(BaseAir::<F>::num_constraints(w), inner.num_constraints());
            assert_eq!(BaseAir::<F>::max_constraint_degree(w), inner.max_constraint_degree());
            assert_eq!(BaseAir::<F>::num_public_values(w), inner.num_public_values());
            assert_eq!(BaseAir::<F>::public_boundary_io(w), inner.public_boundary_io());
            assert_eq!(BaseAir::<F>::assumes_boolean_trace(w), inner.assumes_boolean_trace());
            assert_eq!(BaseAir::<F>::boolean_columns(w), inner.boolean_columns());
        }
        let input = InputAir { id_start: 1, clauses: vec![vec![1, 2], vec![-1]] };
        check(&LrupProofAir::Input(PaddedInputAir::new(input.clone())), &input);
        check(&LrupProofAir::Derived(DerivedAir), &DerivedAir);
        check(&LrupProofAir::Hint(HintAir), &HintAir);
        check(&LrupProofAir::Conflict(ConflictAir), &ConflictAir);
        check(&LrupProofAir::Range(RangeAir), &RangeAir);
        let private = PrivateInputAir::new(vec![vec![1, 2], vec![-1]], None).unwrap();
        check(&LrupProofAir::PrivateInput(private.clone()), &private);
        let shape = PrivateInputAir::shape(8);
        check(&LrupProofAir::PrivateInput(shape.clone()), &shape);
        check(&LrupProofAir::PrivateRange(PrivateRangeAir), &PrivateRangeAir);
    }
}
