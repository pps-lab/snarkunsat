//! Fork (hiding PCS only): LogUp terminal masking, with the offsets in the
//! main trace.
//!
//! # Problem
//!
//! Every AIR with lookups publishes one terminal, its LogUp bus sum
//! `sum_rows sum_c V_c / U_c`. The `(alpha, beta)` it is taken under is
//! recomputable from the public transcript, so the terminal is a deterministic
//! function of the witness, published in the clear even when the PCS hides
//! every commitment and opening (Plonky3 issue #2590).
//!
//! # Construction
//!
//! Each AIR `i` with lookups carries a secret offset `d_i` in the extension
//! field, with `sum_i d_i = 0` over the batch's AIRs with lookups. A
//! terminal-mask challenge `gamma` follows `(alpha, beta)`, and the published
//! terminal is `terminal_i = bus_sum_i + gamma * d_i`, so the cross-AIR check
//! `sum_i terminal_i = 0` is unchanged.
//!
//! **Placement: main trace.** `d_i` is written into the last
//! [`mask_width`]`= EF::DIMENSION` columns of AIR `i`'s *main* trace (its basis
//! coefficients; every row holds them, only row 0 is read). It is therefore
//! committed with the main trace, before `alpha, beta, gamma` are squeezed, and
//! the accumulator constraints read it from the main window:
//!
//! ```text
//!     first row:   acc[0] = d                          (d recomposed from the mask columns)
//!     transition:  acc[r+1] = acc[r] + sum_c f_c[r]    (unchanged)
//!     last row:    terminal = acc[n-1] + sum_c f_c[n-1] + (gamma - 1) * acc_next
//! ```
//!
//! On the last row `acc_next` wraps to `acc[0] = d`, so the last-row binding is
//! `terminal = bus_sum + gamma * d`. Every constraint stays degree 2 (a
//! selector times a column). The prover builds the accumulator from zero
//! (`LogUpGadget::generate_permutation`), then shifts it by `d_i`
//! ([`BatchLogUp::offset_accumulator`]) and sets the terminal with
//! [`BatchLogUp::masked_terminal`], reading `d_i` from row 0 of the main trace
//! ([`read_offset`]) — never from a side channel, so prover and constraints
//! cannot disagree.
//!
//! Upstream PR #2591 (and the monolithic lrup tree, on p3 0.9) put the offset
//! in the *permutation* trace and squeeze `gamma` after the permutation
//! commitment, with no first-row anchor. The main-trace placement keeps the
//! sharded flow at two passes: every challenge (`alpha, beta, gamma`) is fixed
//! once all shards' main traces are committed (see `shard.rs`).
//!
//! # Soundness
//!
//! The offsets are bound by the main commitment before `gamma` is drawn, and
//! the first-row anchor pins the accumulator to them. Then
//! `sum_i terminal_i = sum_i bus_sum_i + gamma * sum_i d_i` with both sums
//! fixed before `gamma`: offsets that do not sum to zero cancel an unbalanced
//! bus at one value of `gamma` only, a `1/|EF|` soundness term.
//!
//! # Gating
//!
//! Masking applies only when the PCS hides (`Pcs::ZK`) and only to AIRs that
//! declare lookups. Otherwise [`BatchLogUp`] is `LogUpGadget` exactly, the
//! transcript has no `gamma`, and widths, constraints and proofs are
//! byte-identical to the unmasked fork.
//!
//! # Edge cases
//!
//! - A batch with a single lookup AIR gets `d = 0` (its terminal must be zero
//!   anyway, so there is nothing to hide).
//! - At `gamma = 0` (probability `1/|EF|`) the mask collapses: the masking is
//!   statistical, not perfect.

use alloc::vec::Vec;
use core::ops::Range;

use p3_air::{Air, AirBuilder, BaseAir, ExtensionBuilder, PermutationAirBuilder, WindowAccess};
use p3_field::{BasedVectorSpace, ExtensionField, Field, PrimeCharacteristicRing};
use p3_lookup::logup::LogUpGadget;
use p3_lookup::{Lookup, LookupError, LookupProtocol, LookupTerminal};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::{StarkGenericConfig, Val};

/// A lookup protocol as the batch prover and verifier drive it: the
/// [`LookupProtocol`] plus how many permutation challenges an AIR reads.
pub trait BatchLookupProtocol: LookupProtocol {
    /// Whether the terminals are masked (see the module docs).
    fn is_masked(&self) -> bool {
        false
    }

    /// Permutation challenges an AIR with `num_lookups` lookups reads: one
    /// tuple of [`LookupProtocol::num_challenges`] per lookup, then the
    /// terminal-mask challenge when masked.
    fn num_permutation_challenges(&self, num_lookups: usize) -> usize {
        if num_lookups == 0 {
            0
        } else {
            num_lookups * self.num_challenges() + usize::from(self.is_masked())
        }
    }
}

impl BatchLookupProtocol for LogUpGadget {}

/// Number of main-trace columns that hold an AIR's offset: the extension
/// degree.
#[must_use]
pub const fn mask_width<F: Field, EF: BasedVectorSpace<F>>() -> usize {
    EF::DIMENSION
}

/// The mask columns of a masked AIR whose main trace is `main_width` wide:
/// its last `mask_width` columns.
///
/// # Panics
///
/// When the trace is narrower than the mask.
#[must_use]
pub fn mask_columns(main_width: usize, mask_width: usize) -> Range<usize> {
    assert!(
        main_width >= mask_width,
        "terminal mask: main width {main_width} cannot hold the {mask_width} offset columns"
    );
    main_width - mask_width..main_width
}

/// The offset an AIR's main trace carries: the basis coefficients in row 0 of
/// its last `EF::DIMENSION` columns.
#[must_use]
pub fn read_offset<F: Field, EF: ExtensionField<F>>(main: &RowMajorMatrix<F>) -> EF {
    let cols = mask_columns(main.width(), EF::DIMENSION);
    let row0 = &main.values[..main.width()];
    EF::from_basis_coefficients_slice(&row0[cols]).expect("mask width is the extension degree")
}

/// Append the mask columns holding `offset` to every row of `main` (a helper
/// for callers that do not write them while building the trace).
#[must_use]
pub fn with_offset_columns<F: Field, EF: ExtensionField<F>>(
    main: &RowMajorMatrix<F>,
    offset: EF,
) -> RowMajorMatrix<F> {
    let coeffs = offset.as_basis_coefficients_slice();
    let width = main.width() + coeffs.len();
    let mut values = Vec::with_capacity(main.height() * width);
    for row in main.values.chunks_exact(main.width()) {
        values.extend_from_slice(row);
        values.extend_from_slice(coeffs);
    }
    RowMajorMatrix::new(values, width)
}

/// Offsets for `n` AIRs with lookups: every one but the last from `sample`
/// (which must be uniform over `EF` for the masking to hide), the last minus
/// their sum. `n = 1` gives `[0]`; `n = 0` gives `[]`.
pub fn zero_sum_offsets<EF: Field>(n: usize, mut sample: impl FnMut() -> EF) -> Vec<EF> {
    let mut offsets = Vec::with_capacity(n);
    let mut sum = EF::ZERO;
    for _ in 1..n {
        let d = sample();
        sum += d;
        offsets.push(d);
    }
    if n > 0 {
        offsets.push(-sum);
    }
    offsets
}

/// An AIR whose main trace carries the [`mask_width`] offset columns after the
/// inner AIR's own columns. The inner constraints never read them; the masked
/// [`BatchLogUp`] reads row 0.
#[derive(Clone, Debug)]
pub struct MaskedAir<A> {
    /// The AIR whose columns come first.
    pub inner: A,
    /// Number of offset columns appended (the extension degree).
    pub mask_width: usize,
}

impl<A> MaskedAir<A> {
    /// `inner` with `mask_width` offset columns appended.
    pub const fn new(inner: A, mask_width: usize) -> Self {
        Self { inner, mask_width }
    }
}

impl<F, A: BaseAir<F>> BaseAir<F> for MaskedAir<A> {
    fn width(&self) -> usize {
        self.inner.width() + self.mask_width
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        self.inner.preprocessed_trace()
    }

    fn preprocessed_width(&self) -> usize {
        self.inner.preprocessed_width()
    }

    fn num_periodic_columns(&self) -> usize {
        self.inner.num_periodic_columns()
    }

    fn periodic_columns(&self) -> Vec<Vec<F>> {
        self.inner.periodic_columns()
    }

    /// The inner AIR's next-row columns. The mask is read on the current row
    /// only (the last-row binding reads `d` through the accumulator's wrap).
    fn main_next_row_columns(&self) -> Vec<usize> {
        self.inner.main_next_row_columns()
    }

    fn preprocessed_next_row_columns(&self) -> Vec<usize> {
        self.inner.preprocessed_next_row_columns()
    }

    fn num_constraints(&self) -> Option<usize> {
        self.inner.num_constraints()
    }

    fn max_constraint_degree(&self) -> Option<usize> {
        self.inner.max_constraint_degree()
    }

    fn num_public_values(&self) -> usize {
        self.inner.num_public_values()
    }
}

impl<AB: AirBuilder, A: Air<AB>> Air<AB> for MaskedAir<A> {
    fn eval(&self, builder: &mut AB) {
        self.inner.eval(builder);
    }
}

/// The batch prover's and verifier's LogUp gadget.
///
/// Unmasked it is `LogUpGadget` exactly. Masked (hiding PCS), the
/// accumulator is anchored to the offset in the AIR's last main columns and
/// the last-row binding reads the terminal-mask challenge, which follows every
/// lookup's `(alpha, beta)` in the AIR's permutation challenges.
#[derive(Clone, Copy, Debug, Default)]
pub struct BatchLogUp {
    masked: bool,
}

impl BatchLogUp {
    /// The gadget for a PCS that hides (`masked`) or not.
    #[must_use]
    pub const fn new(masked: bool) -> Self {
        Self { masked }
    }

    /// Shift the accumulator (column 0) of a generated permutation trace by
    /// `offset`.
    pub fn offset_accumulator<EF: Field>(permutation: &mut RowMajorMatrix<EF>, offset: EF) {
        if offset.is_zero() {
            return;
        }
        let width = permutation.width();
        permutation
            .values
            .iter_mut()
            .step_by(width)
            .for_each(|acc| *acc += offset);
    }

    /// The terminal the masked last-row binding gives for a bus sum whose
    /// accumulator starts at `offset`: `bus_sum + gamma * offset`.
    #[must_use]
    pub fn masked_terminal<EF: Field>(
        bus_sum: LookupTerminal<EF>,
        offset: EF,
        gamma: EF,
    ) -> LookupTerminal<EF> {
        LookupTerminal(bus_sum.0 + gamma * offset)
    }
}

impl BatchLookupProtocol for BatchLogUp {
    fn is_masked(&self) -> bool {
        self.masked
    }
}

impl LookupProtocol for BatchLogUp {
    fn num_challenges(&self) -> usize {
        LogUpGadget.num_challenges()
    }

    fn eval_fraction<AB: PermutationAirBuilder>(&self, builder: &mut AB, lookup: &Lookup<AB::F>) {
        LogUpGadget.eval_fraction(builder, lookup);
    }

    fn eval_accumulator<AB: PermutationAirBuilder>(
        &self,
        builder: &mut AB,
        lookups: &[Lookup<AB::F>],
        terminal: AB::ExprEF,
    ) {
        if !self.masked {
            LogUpGadget.eval_accumulator(builder, lookups, terminal);
            return;
        }

        let acc_local: AB::ExprEF;
        let acc_next: AB::ExprEF;
        let row_sum: AB::ExprEF;
        let gamma: AB::ExprEF;
        let offset: AB::ExprEF;
        {
            let permutation = builder.permutation();
            assert!(
                permutation.current_slice().len() > lookups.len(),
                "Permutation trace has insufficient width"
            );
            acc_local = permutation.current(0).unwrap().into();
            acc_next = permutation.next(0).unwrap().into();
            row_sum = lookups.iter().fold(AB::ExprEF::ZERO, |sum, lookup| {
                sum + permutation.current(lookup.column + 1).unwrap().into()
            });

            // The terminal-mask challenge follows every lookup's tuple.
            let challenges = builder.permutation_randomness();
            let mask_index = lookups.len() * LogUpGadget.num_challenges();
            assert!(
                challenges.len() > mask_index,
                "Missing terminal-mask challenge"
            );
            gamma = challenges[mask_index].into();

            // d = sum_j basis_j * main[w - D + j], from the current main row.
            let main = builder.main();
            let local = main.current_slice();
            let cols = mask_columns(local.len(), AB::EF::DIMENSION);
            offset = local[cols]
                .iter()
                .enumerate()
                .fold(AB::ExprEF::ZERO, |acc, (j, &coeff)| {
                    let basis = AB::EF::ith_basis_element(j).expect("j < DIMENSION");
                    let coeff: AB::Expr = coeff.into();
                    acc + AB::ExprEF::from(basis) * AB::ExprEF::from(coeff)
                });
        }

        // Anchor acc[0] = d, committed in the main trace before gamma.
        builder
            .when_first_row()
            .assert_zero_ext(acc_local.clone() - offset);

        // Transition: acc[r+1] = acc[r] + row_sum[r] for r in 0..n-1.
        builder
            .when_transition()
            .assert_zero_ext(acc_next.clone() - acc_local.clone() - row_sum.clone());

        // Terminal binding on the last row, where the next row wraps to acc[0] = d:
        //
        //     terminal = acc[n-1] + row_sum[n-1] + (gamma - 1) * acc[0]
        //              = bus_sum + gamma * d
        builder.when_last_row().assert_zero_ext(
            terminal - acc_local - row_sum - (gamma - AB::ExprEF::ONE) * acc_next,
        );
    }

    /// `LogUpGadget`'s trace, accumulator from zero, terminal the bus sum. The
    /// batch prover applies the offset ([`Self::offset_accumulator`],
    /// [`Self::masked_terminal`]).
    fn generate_permutation<SC: StarkGenericConfig>(
        &self,
        main: &RowMajorMatrix<Val<SC>>,
        preprocessed: &Option<RowMajorMatrix<Val<SC>>>,
        public_values: &[Val<SC>],
        lookups: &[Lookup<Val<SC>>],
        challenges: &[SC::Challenge],
    ) -> (
        RowMajorMatrix<SC::Challenge>,
        Option<LookupTerminal<SC::Challenge>>,
    ) {
        // The gadget reads its per-lookup tuples only; drop the mask challenge.
        let n = lookups.len() * LogUpGadget.num_challenges();
        LogUpGadget.generate_permutation::<SC>(
            main,
            preprocessed,
            public_values,
            lookups,
            &challenges[..n.min(challenges.len())],
        )
    }

    fn verify_terminal_sum<EF: Field>(
        &self,
        terminals: &[Option<LookupTerminal<EF>>],
    ) -> Result<(), LookupError> {
        LogUpGadget.verify_terminal_sum(terminals)
    }

    fn constraint_degree<F: Field>(&self, lookup: &Lookup<F>) -> usize {
        LogUpGadget.constraint_degree(lookup)
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use p3_baby_bear::BabyBear;
    use p3_field::extension::BinomialExtensionField;
    use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing};
    use p3_lookup::LookupTerminal;
    use p3_matrix::Matrix;
    use p3_matrix::dense::RowMajorMatrix;

    use super::{
        BatchLogUp, BatchLookupProtocol, mask_columns, mask_width, read_offset,
        with_offset_columns, zero_sum_offsets,
    };

    type F = BabyBear;
    type EF = BinomialExtensionField<F, 4>;

    #[test]
    fn offsets_sum_to_zero() {
        let mut k = 0u32;
        let mut next = || {
            k += 1;
            EF::from_u32(k) + EF::GENERATOR * EF::from_u32(k * k)
        };
        assert!(zero_sum_offsets::<EF>(0, &mut next).is_empty());
        assert_eq!(zero_sum_offsets::<EF>(1, &mut next), vec![EF::ZERO]);
        let five = zero_sum_offsets::<EF>(5, &mut next);
        assert_eq!(five.len(), 5);
        assert_eq!(five.iter().copied().sum::<EF>(), EF::ZERO);
        assert!(five.iter().all(|d| !d.is_zero()));
    }

    #[test]
    fn offset_columns_round_trip() {
        let d = EF::from_basis_coefficients_fn(|i| F::from_u32(10 + i as u32));
        let main = RowMajorMatrix::new((0..6).map(F::from_u32).collect(), 2);
        let masked = with_offset_columns(&main, d);
        assert_eq!(masked.width(), 2 + mask_width::<F, EF>());
        assert_eq!(masked.height(), 3);
        assert_eq!(mask_columns(masked.width(), 4), 2..6);
        assert_eq!(read_offset::<F, EF>(&masked), d);
        for r in 0..3 {
            let row = &masked.values[r * 6..(r + 1) * 6];
            assert_eq!(&row[..2], &main.values[r * 2..(r + 1) * 2]);
            assert_eq!(&row[2..], d.as_basis_coefficients_slice());
        }
    }

    #[test]
    #[should_panic(expected = "cannot hold")]
    fn narrow_trace_is_refused() {
        let _ = mask_columns(3, 4);
    }

    #[test]
    fn accumulator_shift_and_terminal() {
        let d = EF::from_u32(5);
        let mut perm = RowMajorMatrix::new((0..6).map(EF::from_u32).collect(), 2);
        BatchLogUp::offset_accumulator(&mut perm, d);
        assert_eq!(
            perm.values,
            [5, 1, 7, 3, 9, 5].map(EF::from_u32).to_vec(),
            "only column 0 moves"
        );
        let t = BatchLogUp::masked_terminal(LookupTerminal(EF::from_u32(2)), d, EF::from_u32(3));
        assert_eq!(t.0, EF::from_u32(17));
    }

    #[test]
    fn challenge_counts() {
        assert_eq!(BatchLogUp::new(false).num_permutation_challenges(0), 0);
        assert_eq!(BatchLogUp::new(false).num_permutation_challenges(3), 6);
        assert_eq!(BatchLogUp::new(true).num_permutation_challenges(0), 0);
        assert_eq!(BatchLogUp::new(true).num_permutation_challenges(3), 7);
        assert_eq!(p3_lookup::logup::LogUpGadget.num_permutation_challenges(3), 6);
    }

    /// A one-column AIR sending its value once per row on bus "b".
    #[cfg(debug_assertions)]
    #[derive(Clone, Copy)]
    struct Sender;

    #[cfg(debug_assertions)]
    impl<T> p3_air::BaseAir<T> for Sender {
        fn width(&self) -> usize {
            1
        }
    }

    #[cfg(debug_assertions)]
    impl<AB> p3_air::Air<AB> for Sender
    where
        AB: p3_air::PermutationAirBuilder + p3_lookup::InteractionBuilder,
    {
        fn eval(&self, builder: &mut AB) {
            use p3_air::WindowAccess;
            let v = builder.main().current_slice()[0];
            builder.push_interaction("b", [v.into()], 1);
        }
    }

    /// `Sender`'s masked permutation trace with the accumulator started at
    /// `acc0`, the terminal that matches it, and `[alpha, beta, gamma]`.
    #[cfg(debug_assertions)]
    fn sender_permutation(acc0: EF, height: usize) -> (RowMajorMatrix<EF>, EF, alloc::vec::Vec<EF>) {
        let alpha = EF::from_u32(0x1234_5678) + EF::GENERATOR;
        let beta = EF::from_u32(99);
        let gamma = EF::from_u32(0x0765_4321) * EF::GENERATOR;
        let mut values = alloc::vec::Vec::with_capacity(2 * height);
        let mut acc = acc0;
        for r in 0..height {
            let f = (alpha - EF::from_usize(r)).inverse();
            values.extend([acc, f]);
            acc += f;
        }
        // acc - acc0 is the bus sum; the masked binding wants bus + gamma * acc0.
        let terminal = acc - acc0 + gamma * acc0;
        (RowMajorMatrix::new(values, 2), terminal, vec![alpha, beta, gamma])
    }

    #[cfg(debug_assertions)]
    fn check_sender(offset: EF, acc0: EF) {
        use p3_lookup::Lookups;

        use super::MaskedAir;
        use crate::check_constraints::check_constraints;

        let height = 8;
        let air = MaskedAir::new(Sender, 4);
        let main = with_offset_columns(
            &RowMajorMatrix::new((0..height).map(F::from_usize).collect(), 1),
            offset,
        );
        let lookups = Lookups::<F>::from_air::<EF, _>(&air);
        let (perm, terminal, challenges) = sender_permutation(acc0, height);
        check_constraints::<F, EF, _, _>(
            &air,
            &main,
            &None,
            &perm,
            &challenges,
            &[terminal],
            &[],
            (&lookups, &BatchLogUp::new(true)),
        );
    }

    /// The masked constraints accept an accumulator anchored at the offset
    /// the main trace carries.
    #[cfg(debug_assertions)]
    #[test]
    fn anchored_accumulator_satisfies_the_masked_constraints() {
        let d = EF::from_u32(5) + EF::GENERATOR;
        check_sender(d, d);
    }

    /// An accumulator (and terminal) built for another offset than the main
    /// trace carries fails the first-row anchor: the offset bound by the main
    /// commitment is the one the terminal must use.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "constraints not satisfied on row 0")]
    fn accumulator_off_the_main_offset_is_rejected() {
        let d = EF::from_u32(5) + EF::GENERATOR;
        check_sender(d, d + EF::ONE);
    }
}
