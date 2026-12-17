use p3_air::{Air, BaseAir};
use p3_field::Field;
use p3_lookup::InteractionBuilder;
use p3_matrix::dense::RowMajorMatrix;

use lrup_air::conflict::ConflictAir;
use lrup_air::hint::HintAir;
use lrup_air::input::InputAir;
use lrup_air::derived::DerivedAir;
use lrup_air::range::RangeAir;

#[derive(Clone)]
pub enum LrupProofAir {
    Input(InputAir),
    Derived(DerivedAir),
    Hint(HintAir),
    Conflict(ConflictAir),
    Range(RangeAir),
}

impl<F: Field> BaseAir<F> for LrupProofAir {
    fn width(&self) -> usize {
        match self {
            Self::Input(a) => <InputAir as BaseAir<F>>::width(a),
            Self::Derived(a) => <DerivedAir as BaseAir<F>>::width(a),
            Self::Hint(a) => <HintAir as BaseAir<F>>::width(a),
            Self::Conflict(a) => <ConflictAir as BaseAir<F>>::width(a),
            Self::Range(a) => <RangeAir as BaseAir<F>>::width(a),
        }
    }

    fn num_public_values(&self) -> usize {
        match self {
            Self::Input(a) => <InputAir as BaseAir<F>>::num_public_values(a),
            Self::Derived(a) => <DerivedAir as BaseAir<F>>::num_public_values(a),
            Self::Hint(a) => <HintAir as BaseAir<F>>::num_public_values(a),
            Self::Conflict(a) => <ConflictAir as BaseAir<F>>::num_public_values(a),
            Self::Range(a) => <RangeAir as BaseAir<F>>::num_public_values(a),
        }
    }

    fn preprocessed_width(&self) -> usize {
        match self {
            Self::Input(a) => <InputAir as BaseAir<F>>::preprocessed_width(a),
            Self::Derived(a) => <DerivedAir as BaseAir<F>>::preprocessed_width(a),
            Self::Hint(a) => <HintAir as BaseAir<F>>::preprocessed_width(a),
            Self::Conflict(a) => <ConflictAir as BaseAir<F>>::preprocessed_width(a),
            Self::Range(a) => <RangeAir as BaseAir<F>>::preprocessed_width(a),
        }
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        match self {
            Self::Input(a) => <InputAir as BaseAir<F>>::preprocessed_trace(a),
            Self::Derived(a) => <DerivedAir as BaseAir<F>>::preprocessed_trace(a),
            Self::Hint(a) => <HintAir as BaseAir<F>>::preprocessed_trace(a),
            Self::Conflict(a) => <ConflictAir as BaseAir<F>>::preprocessed_trace(a),
            Self::Range(a) => <RangeAir as BaseAir<F>>::preprocessed_trace(a),
        }
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for LrupProofAir {
    fn eval(&self, builder: &mut AB) {
        match self {
            Self::Input(a) => a.eval(builder),
            Self::Derived(a) => a.eval(builder),
            Self::Hint(a) => a.eval(builder),
            Self::Conflict(a) => a.eval(builder),
            Self::Range(a) => a.eval(builder),
        }
    }
}
