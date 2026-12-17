use p3_air::{Air, BaseAir};
use p3_field::Field;
use p3_lookup::InteractionBuilder;
use p3_matrix::dense::RowMajorMatrix;

use lrup_air::conflict::{AnchoredConflictAir, ConflictAir, PrivConflictAir};
use lrup_air::derived::{AnchoredDerivedAir, DerivedAir, PrivDerivedAir};
use lrup_air::hint::{AnchoredHintAir, HintAir, PrivHintAir};
use lrup_air::input::InputAir;
use lrup_air::input_zk::ZkInputAir;
use lrup_air::range::{RangeAir, ZkRangeAir};

/// T_input, with its preprocessed skeleton padded to `height` rows.
///
/// `height` is the next power of two of the formula's literal count (the
/// minimum, and what `InputAir` itself produces) unless the configuration
/// needs taller tables (ZK mode uses `ZkInputAir` instead),
/// and the preprocessed trace must be exactly as tall
/// as the main trace. Extra rows
/// are the spec's pad rows `(0, 0, 0, 0)` with `use = 0`, exactly like the
/// ones `InputAir` already appends (spec-v4.1 §2: heights are independent
/// powers of two; T_input has no local constraints).
///
/// The fields are private so `height` is always a power of two at least the
/// skeleton's: a shorter height would truncate the formula. p3 0.6.3's
/// `BaseAir` has no periodic-evaluation or boundary methods, so this forwards exactly what
/// `InputAir` overrides (width, preprocessed width and trace) plus
/// `num_public_values`.
#[derive(Clone)]
pub struct PaddedInputAir {
    air: InputAir,
    height: usize,
}

impl PaddedInputAir {
    /// T_input at its minimum height (the non-ZK layout, identical to lrup).
    pub fn new(air: InputAir) -> Self {
        let height = air.padded_height();
        Self { air, height }
    }

    /// T_input padded to at least `min_height` rows (a power of two). Not
    /// used by ZK mode, which uses `ZkInputAir`; kept
    /// for its tests.
    #[cfg(test)]
    pub fn with_min_height(air: InputAir, min_height: usize) -> Self {
        assert!(min_height.is_power_of_two(), "T_input height must be a power of two");
        let height = air.padded_height().max(min_height);
        Self { air, height }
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

/// A ZK-mode table: the [`LrupProofAir`] with the terminal-mask offset
/// columns (`zk_config::TERMINAL_MASK_WIDTH`) appended to its main trace
///. The inner AIR never reads them; the vendored fork's
/// masked LogUp gadget anchors the accumulator to row 0 of them. Non-ZK
/// batches use [`LrupProofAir`] itself, unchanged.
pub type ZkProofAir = p3_batch_stark::MaskedAir<LrupProofAir>;

/// Wrap a batch's AIRs for ZK mode ([`ZkProofAir`]).
pub fn masked(airs: Vec<LrupProofAir>) -> Vec<ZkProofAir> {
    airs.into_iter()
        .map(|air| ZkProofAir::new(air, crate::zk_config::TERMINAL_MASK_WIDTH))
        .collect()
}

/// One table of a batch. The first five variants are spec v4.1's (every
/// non-ZK batch, and the line tables of ZK shards without T_input); the
/// `Zk*`/`Anchored*` variants are the ZK private-formula tables
///: T_input with its committed skeleton, the line
/// tables of the shard holding it (row 0 anchored by the ANCHOR bus), and
/// T_range with its value column in the main trace (every ZK shard). The
/// `Priv*` variants are the line tables of sharded ZK with private shard
/// boundaries, anchored by ANCHOR in the shard holding
/// T_input and by the public base elsewhere.
#[derive(Clone)]
pub enum LrupProofAir {
    Input(PaddedInputAir),
    Derived(DerivedAir),
    Hint(HintAir),
    Conflict(ConflictAir),
    Range(RangeAir),
    ZkInput(ZkInputAir),
    AnchoredDerived(AnchoredDerivedAir),
    AnchoredHint(AnchoredHintAir),
    AnchoredConflict(AnchoredConflictAir),
    PrivDerived(PrivDerivedAir),
    PrivHint(PrivHintAir),
    PrivConflict(PrivConflictAir),
    ZkRange(ZkRangeAir),
    /// Test hooks only: [`ZkInputAir`]'s constraints over an arbitrary
    /// (forged) skeleton, given row-major as canonical `u64`s.
    #[cfg(feature = "test-hooks")]
    ForgedInput(ForgedInputAir),
}

/// Test hooks only: see [`LrupProofAir::ForgedInput`].
#[cfg(feature = "test-hooks")]
#[derive(Clone)]
pub struct ForgedInputAir {
    pub air: ZkInputAir,
    pub skeleton: std::sync::Arc<Vec<u64>>,
}

#[cfg(feature = "test-hooks")]
impl<F: Field> BaseAir<F> for ForgedInputAir {
    fn width(&self) -> usize {
        BaseAir::<F>::width(&self.air)
    }

    fn preprocessed_width(&self) -> usize {
        BaseAir::<F>::preprocessed_width(&self.air)
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let w = BaseAir::<F>::preprocessed_width(&self.air);
        Some(RowMajorMatrix::new(
            self.skeleton.iter().map(|&v| F::from_u64(v)).collect(),
            w,
        ))
    }
}

#[cfg(feature = "test-hooks")]
impl<AB: InteractionBuilder<F: Field>> Air<AB> for ForgedInputAir {
    fn eval(&self, builder: &mut AB) {
        self.air.eval(builder)
    }
}

/// Dispatch `$body` with `$a` bound to the variant's AIR.
macro_rules! each_air {
    ($self:expr, $a:ident => $body:expr) => {
        match $self {
            LrupProofAir::Input($a) => $body,
            LrupProofAir::Derived($a) => $body,
            LrupProofAir::Hint($a) => $body,
            LrupProofAir::Conflict($a) => $body,
            LrupProofAir::Range($a) => $body,
            LrupProofAir::ZkInput($a) => $body,
            LrupProofAir::AnchoredDerived($a) => $body,
            LrupProofAir::AnchoredHint($a) => $body,
            LrupProofAir::AnchoredConflict($a) => $body,
            LrupProofAir::PrivDerived($a) => $body,
            LrupProofAir::PrivHint($a) => $body,
            LrupProofAir::PrivConflict($a) => $body,
            LrupProofAir::ZkRange($a) => $body,
            #[cfg(feature = "test-hooks")]
            LrupProofAir::ForgedInput($a) => $body,
        }
    };
}

impl<F: Field> BaseAir<F> for LrupProofAir {
    fn width(&self) -> usize {
        each_air!(self, a => BaseAir::<F>::width(a))
    }

    fn num_public_values(&self) -> usize {
        each_air!(self, a => BaseAir::<F>::num_public_values(a))
    }

    fn preprocessed_width(&self) -> usize {
        each_air!(self, a => BaseAir::<F>::preprocessed_width(a))
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        each_air!(self, a => BaseAir::<F>::preprocessed_trace(a))
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for LrupProofAir {
    fn eval(&self, builder: &mut AB) {
        each_air!(self, a => a.eval(builder))
    }
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeCharacteristicRing;
    use p3_goldilocks::Goldilocks;

    use super::*;

    type F = Goldilocks;

    /// The padded skeleton is `InputAir`'s, then pad rows `(0, 0, 0, 0)`.
    #[test]
    fn padded_input_extends_with_pad_rows() {
        let input = InputAir { id_start: 1, clauses: vec![vec![1, 2], vec![-1]] };
        let base = BaseAir::<F>::preprocessed_trace(&input).unwrap();
        assert_eq!(base.values.len(), 4 * 4);
        let padded = PaddedInputAir::with_min_height(input.clone(), 16);
        assert_eq!(padded.height(), 16);
        let m = BaseAir::<F>::preprocessed_trace(&padded).unwrap();
        assert_eq!(m.values.len(), 16 * 4);
        assert_eq!(m.values[..16], base.values[..]);
        assert!(m.values[16..].iter().all(|v| *v == F::ZERO));
        // At its minimum height the wrapper is the plain InputAir.
        let plain = PaddedInputAir::new(input.clone());
        assert_eq!(plain.height(), input.padded_height());
        assert_eq!(BaseAir::<F>::preprocessed_trace(&plain).unwrap().values, base.values);
        // A floor below the skeleton changes nothing.
        assert_eq!(PaddedInputAir::with_min_height(input, 1).height(), 4);
    }

    /// Every method `LrupProofAir` forwards agrees with the wrapped AIR.
    #[test]
    fn wrapper_forwards_input_air() {
        let input = InputAir { id_start: 1, clauses: vec![vec![1, 2], vec![-1]] };
        let w = LrupProofAir::Input(PaddedInputAir::new(input.clone()));
        assert_eq!(BaseAir::<F>::width(&w), BaseAir::<F>::width(&input));
        assert_eq!(BaseAir::<F>::preprocessed_width(&w), BaseAir::<F>::preprocessed_width(&input));
        assert_eq!(BaseAir::<F>::num_public_values(&w), BaseAir::<F>::num_public_values(&input));
        assert_eq!(
            BaseAir::<F>::preprocessed_trace(&w).map(|m| m.values),
            BaseAir::<F>::preprocessed_trace(&input).map(|m| m.values)
        );
    }
}
