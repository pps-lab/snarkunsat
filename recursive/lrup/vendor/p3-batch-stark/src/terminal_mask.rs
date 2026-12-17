//! Fork (hiding PCS only): LogUp terminal masking.
//!
//! Backport of Plonky3 PR #2591 (fixing issue #2590), restricted to hiding configurations.
//!
//! # Problem
//!
//! Every AIR with lookups publishes one terminal, its LogUp bus sum
//! `sum_rows sum_c V_c / U_c`. The pair `(alpha, beta)` it is taken under is recomputable from
//! the public transcript, so the terminal is a deterministic function of the witness, published
//! in the clear even when the PCS hides every commitment and opening.
//!
//! # Fix (as upstream)
//!
//! Each accumulator starts at a free offset `d_i` instead of zero, committed with the
//! permutation trace. A terminal-mask challenge `gamma` is drawn after the permutation
//! commitment, and before any terminal is absorbed. The accumulator constraints become
//!
//! ```text
//!     transition:  acc[r+1] = acc[r] + sum_c f_c[r]
//!     last row:    terminal = acc[n-1] + sum_c f_c[n-1] + (gamma - 1) * acc[0]
//! ```
//!
//! (no first-row anchor; on the last row the next row wraps to row 0), so
//! `terminal_i = bus_sum_i + gamma * d_i`. The prover draws the offsets of the AIRs with lookups
//! uniformly subject to `sum_i d_i = 0`, so the terminals are uniform subject to summing to zero
//! and the cross-AIR check is unchanged.
//!
//! # Fork restriction
//!
//! Upstream applies this to every proof. This fork applies it only when the PCS hides
//! (`Pcs::ZK`); otherwise [`BatchLogUp`] emits exactly `LogUpGadget`'s constraints, the transcript
//! has no mask step, and every proof is byte-identical to rc.2. The Plonky3-recursion circuit
//! verifier replays the rc.2 transcript and constraints of non-hiding proofs only.
//!
//! Upstream draws the offsets from the PCS's hiding RNG (a new `Pcs::sample_hiding_values`).
//! This fork draws them from OS entropy instead, so no PCS crate needs patching.
//!
//! # Soundness
//!
//! `sum_i terminal_i = sum_i bus_sum_i + gamma * sum_i d_i`, with both sums fixed by the
//! permutation commitment before `gamma` is drawn. Offsets that do not sum to zero cancel an
//! unbalanced bus only at one value of `gamma`: `+1/|EF|` soundness error, not boosted by any
//! grind. No column, opening, or opening point is added (the accumulator's next-row opening
//! already exists), so the hiding budget is unchanged.

use alloc::vec::Vec;

use p3_air::{ExtensionBuilder, PermutationAirBuilder, WindowAccess};
use p3_field::{ExtensionField, Field, PrimeCharacteristicRing, PrimeField64};
use p3_lookup::logup::LogUpGadget;
use p3_lookup::{Lookup, LookupError, LookupProtocol, LookupTerminal};
use p3_matrix::dense::RowMajorMatrix;
use rand::TryRng;
use rand::rngs::SysRng;

/// The batch prover's and verifier's LogUp gadget.
///
/// Unmasked, it is `LogUpGadget` exactly. Masked (hiding PCS), the accumulator starts at a free
/// offset and the last-row binding reads the terminal-mask challenge, which follows every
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

    /// Whether the terminals are masked.
    #[must_use]
    pub const fn is_masked(&self) -> bool {
        self.masked
    }

    /// Permutation challenges an AIR with `num_lookups` lookups reads, the mask included.
    #[must_use]
    pub fn num_permutation_challenges(&self, num_lookups: usize) -> usize {
        if num_lookups == 0 {
            0
        } else {
            num_lookups * LogUpGadget.num_challenges() + usize::from(self.masked)
        }
    }

    /// Shift the accumulator (column 0) of a generated permutation trace by `offset`.
    pub fn offset_accumulator<EF: Field>(permutation: &mut RowMajorMatrix<EF>, offset: EF) {
        if offset.is_zero() {
            return;
        }
        let width = permutation.width;
        permutation
            .values
            .iter_mut()
            .step_by(width)
            .for_each(|acc| *acc += offset);
    }

    /// The terminal the last-row binding gives for a bus sum whose accumulator starts at
    /// `offset`: `bus_sum + gamma * offset`.
    #[must_use]
    pub fn masked_terminal<EF: Field>(
        bus_sum: LookupTerminal<EF>,
        offset: EF,
        gamma: EF,
    ) -> LookupTerminal<EF> {
        LookupTerminal(bus_sum.0 + gamma * offset)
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

            // The terminal mask follows every lookup's challenge pair.
            let challenges = builder.permutation_randomness();
            let mask_index = lookups.len() * LogUpGadget.num_challenges();
            assert!(
                challenges.len() > mask_index,
                "Missing terminal-mask challenge"
            );
            gamma = challenges[mask_index].into();
        }

        // Transition: acc[r+1] = acc[r] + row_sum[r] for r in 0..n-1.
        builder
            .when_transition()
            .assert_zero_ext(acc_next.clone() - acc_local.clone() - row_sum.clone());

        // Terminal binding on the last row, where the next row wraps to acc[0]:
        //
        //     terminal = acc[n-1] + row_sum[n-1] + (gamma - 1) * acc[0]
        //              = sum_rows row_sum + gamma * acc[0]
        builder
            .when_last_row()
            .assert_zero_ext(terminal - acc_local - row_sum - (gamma - AB::ExprEF::ONE) * acc_next);
    }

    fn generate_permutation<F: Field, EF: ExtensionField<F>>(
        &self,
        main: &RowMajorMatrix<F>,
        preprocessed: &Option<RowMajorMatrix<F>>,
        public_values: &[F],
        lookups: &[Lookup<F>],
        challenges: &[EF],
    ) -> (RowMajorMatrix<EF>, Option<LookupTerminal<EF>>) {
        // The accumulator starts at zero: the bus sum. The prover shifts it by the offset with
        // [`Self::offset_accumulator`] and the terminal with [`Self::masked_terminal`].
        LogUpGadget.generate_permutation(main, preprocessed, public_values, lookups, challenges)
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

/// Starting offset of every instance's accumulator.
///
/// Masked: the offsets of the instances with lookups are uniform subject to summing to zero,
/// drawn from `sample`. Every other offset, and every offset when unmasked, is zero (and
/// `sample` is never called).
pub(crate) fn accumulator_offsets<EF: Field>(
    masked: bool,
    has_lookups: impl IntoIterator<Item = bool>,
    mut sample: impl FnMut() -> EF,
) -> Vec<EF> {
    let has_lookups: Vec<bool> = has_lookups.into_iter().collect();
    let mut offsets = EF::zero_vec(has_lookups.len());
    if !masked {
        return offsets;
    }
    let with_lookups: Vec<usize> = (0..has_lookups.len()).filter(|&i| has_lookups[i]).collect();
    let Some((&last, rest)) = with_lookups.split_last() else {
        return offsets;
    };
    // Every offset but the last is uniform; the last cancels their sum.
    for &i in rest {
        let value = sample();
        offsets[i] = value;
        offsets[last] -= value;
    }
    offsets
}

/// A uniform extension-field element from OS entropy.
///
/// Each base coefficient is rejection-sampled from the smallest power-of-two range covering
/// the field, so it is exactly uniform.
///
/// # Panics
///
/// When the OS has no entropy to give. Masking with predictable offsets would void the hiding.
pub(crate) fn os_uniform<F: PrimeField64, EF: ExtensionField<F>>() -> EF {
    EF::from_basis_coefficients_fn(|_| {
        uniform_base::<F>(&mut || {
            SysRng
                .try_next_u64()
                .expect("OS entropy unavailable for LogUp terminal masking")
        })
    })
}

/// A uniform element of `F` from a stream of uniform `u64`s (rejection sampling).
fn uniform_base<F: PrimeField64>(next_u64: &mut impl FnMut() -> u64) -> F {
    let order = F::ORDER_U64;
    let mask = u64::MAX >> (order - 1).leading_zeros();
    loop {
        let x = next_u64() & mask;
        if x < order {
            return F::from_u64(x);
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::vec;
    use alloc::vec::Vec;

    use p3_air::symbolic::AirLayout;
    use p3_air::{Air, AirBuilder, BaseAir, PermutationAirBuilder, WindowAccess};
    use p3_baby_bear::{BabyBear, Poseidon2BabyBear};
    use p3_challenger::DuplexChallenger;
    use p3_commit::ExtensionMmcs;
    use p3_dft::Radix2DitParallel;
    use p3_field::extension::BinomialExtensionField;
    use p3_field::{Field, PrimeCharacteristicRing};
    use p3_fri::{FriParameters, HidingFriPcs};
    use p3_lookup::logup::LogUpGadget;
    use p3_lookup::{Count, InteractionBuilder, LookupError, LookupProtocol, Lookups};
    use p3_matrix::dense::RowMajorMatrix;
    use p3_merkle_tree::MerkleTreeHidingMmcs;
    use p3_symmetric::{PaddingFreeSponge, TruncatedPermutation};
    use p3_uni_stark::StarkConfig;
    use rand::SeedableRng;
    use rand::rngs::{SmallRng, StdRng};

    use super::{BatchLogUp, accumulator_offsets, uniform_base};
    use crate::check_constraints::check_constraints;
    use crate::error::BatchVerificationError;
    use crate::prover::{StarkInstance, prove_batch_inner};
    use crate::symbolic::{get_symbolic_constraints, symbolic_constraints_with_challenges};
    use crate::{ProverData, StarkGenericConfig, verify_batch};

    type Val = BabyBear;
    type EF = BinomialExtensionField<Val, 4>;
    type Perm = Poseidon2BabyBear<16>;
    type MyHash = PaddingFreeSponge<Perm, 16, 8, 8>;
    type MyCompress = TruncatedPermutation<Perm, 2, 8, 16>;
    type HidingValMmcs = MerkleTreeHidingMmcs<
        <Val as Field>::Packing,
        <Val as Field>::Packing,
        MyHash,
        MyCompress,
        StdRng,
        2,
        8,
        4,
    >;
    type HidingChallengeMmcs = ExtensionMmcs<Val, EF, HidingValMmcs>;
    type HidingPcs =
        HidingFriPcs<Val, Radix2DitParallel<Val>, HidingValMmcs, HidingChallengeMmcs, StdRng>;
    type HidingConfig = StarkConfig<HidingPcs, EF, DuplexChallenger<Val, Perm, 16, 8>>;

    fn hiding_config() -> HidingConfig {
        let mut rng = SmallRng::seed_from_u64(1);
        let perm = Perm::new_from_rng_128(&mut rng);
        let val_mmcs = HidingValMmcs::new(
            MyHash::new(perm.clone()),
            MyCompress::new(perm.clone()),
            2,
            StdRng::seed_from_u64(1),
        );
        let fri_params = FriParameters::new_testing(HidingChallengeMmcs::new(val_mmcs.clone()), 2);
        let pcs = HidingPcs::new(
            Radix2DitParallel::default(),
            val_mmcs,
            fri_params,
            4,
            StdRng::seed_from_u64(2),
        );
        StarkConfig::new(pcs, DuplexChallenger::new(perm))
    }

    const LOG_HEIGHT: usize = 8;
    const HEIGHT: usize = 1 << LOG_HEIGHT;

    /// Upstream PR #2591's test AIRs: a sender of one secret byte and a byte table, on bus `byte`.
    #[derive(Clone, Copy, Debug)]
    enum ByteBusAir {
        Sender,
        Table,
    }

    impl<F> BaseAir<F> for ByteBusAir {
        fn width(&self) -> usize {
            2
        }

        fn main_next_row_columns(&self) -> Vec<usize> {
            vec![]
        }
    }

    impl<AB> Air<AB> for ByteBusAir
    where
        AB: AirBuilder + PermutationAirBuilder + InteractionBuilder,
    {
        fn eval(&self, builder: &mut AB) {
            let main = builder.main();
            let local = main.current_slice();
            let (value, count) = (local[0], local[1]);
            match self {
                Self::Sender => {
                    builder.assert_bool(count);
                    builder.push_interaction(
                        "byte",
                        [value.into()],
                        Count::bounded(count.into(), 1),
                    );
                }
                Self::Table => {
                    let count: AB::Expr = count.into();
                    builder.push_interaction("byte", [value.into()], Count::provided(-count));
                }
            }
        }
    }

    fn sender_trace(secret: u8) -> RowMajorMatrix<Val> {
        let mut values = Val::zero_vec(HEIGHT * 2);
        values[0] = Val::from_u8(secret);
        values[1] = Val::ONE;
        RowMajorMatrix::new(values, 2)
    }

    fn table_trace(secret: u8) -> RowMajorMatrix<Val> {
        let mut values = Val::zero_vec(HEIGHT * 2);
        for row in 0..HEIGHT {
            values[2 * row] = Val::from_usize(row);
        }
        values[2 * usize::from(secret) + 1] = Val::ONE;
        RowMajorMatrix::new(values, 2)
    }

    const PAIR: [u32; 2] = [0x1234_5678, 0x0765_4321];
    const MASK: u32 = 13;
    const OFFSET: u32 = 0x00de_cade;

    /// The sender's permutation trace with its accumulator shifted by `OFFSET`, its bus sum, and
    /// the challenges `[alpha, beta, mask]`.
    fn offset_sender() -> (Lookups<Val>, RowMajorMatrix<EF>, EF, Vec<EF>) {
        let lookups = Lookups::<Val>::from_air::<EF, _>(&ByteBusAir::Sender);
        let mut challenges: Vec<EF> = PAIR.iter().map(|&c| EF::from_u32(c)).collect();
        let gadget = BatchLogUp::new(true);
        let (mut perm, bus_sum) = gadget.generate_permutation::<Val, EF>(
            &sender_trace(0x5a),
            &None,
            &[],
            &lookups,
            &challenges,
        );
        BatchLogUp::offset_accumulator(&mut perm, EF::from_u32(OFFSET));
        challenges.push(EF::from_u32(MASK));
        (lookups, perm, bus_sum.unwrap().0, challenges)
    }

    #[test]
    fn an_offset_accumulator_binds_the_masked_terminal() {
        // Ported from upstream PR #2591 (p3-lookup tests).
        //
        //     acc[0]    = d
        //     terminal  = bus sum + mask * d
        let (lookups, perm, bus_sum, challenges) = offset_sender();
        assert_eq!(perm.values[0], EF::from_u32(OFFSET) + EF::ZERO);
        let terminal = BatchLogUp::masked_terminal(
            p3_lookup::LookupTerminal(bus_sum),
            EF::from_u32(OFFSET),
            EF::from_u32(MASK),
        );
        check_constraints(
            &ByteBusAir::Sender,
            &sender_trace(0x5a),
            &None,
            &perm,
            &challenges,
            &[terminal.0],
            &[],
            (&lookups, &BatchLogUp::new(true)),
        );
    }

    #[test]
    #[should_panic(expected = "constraints not satisfied on row 255")]
    fn an_offset_accumulator_rejects_the_unmasked_terminal() {
        // The accumulator starts at d, but the terminal omits the mask: bus sum + d.
        let (lookups, perm, bus_sum, challenges) = offset_sender();
        check_constraints(
            &ByteBusAir::Sender,
            &sender_trace(0x5a),
            &None,
            &perm,
            &challenges,
            &[bus_sum + EF::from_u32(OFFSET)],
            &[],
            (&lookups, &BatchLogUp::new(true)),
        );
    }

    #[test]
    #[should_panic(expected = "constraints not satisfied on row 0")]
    fn the_unmasked_gadget_still_anchors_the_accumulator_at_zero() {
        // Without a hiding PCS, an offset accumulator violates rc.2's first-row anchor.
        let (lookups, perm, bus_sum, mut challenges) = offset_sender();
        challenges.pop();
        check_constraints(
            &ByteBusAir::Sender,
            &sender_trace(0x5a),
            &None,
            &perm,
            &challenges,
            &[bus_sum + EF::from_u32(OFFSET)],
            &[],
            (&lookups, &BatchLogUp::new(false)),
        );
    }

    #[test]
    fn the_unmasked_gadget_emits_exactly_rc2_constraints_and_masking_keeps_the_degree() {
        for air in [ByteBusAir::Sender, ByteBusAir::Table] {
            let lookups = Lookups::<Val>::from_air::<EF, _>(&air);
            let layout = AirLayout::from_air::<Val>(&air);
            let rc2 =
                get_symbolic_constraints::<Val, EF, _, _>(&air, layout, &lookups, &LogUpGadget);
            let unmasked = get_symbolic_constraints::<Val, EF, _, _>(
                &air,
                layout,
                &lookups,
                &BatchLogUp::new(false),
            );
            assert_eq!(format!("{rc2:?}"), format!("{unmasked:?}"));

            let masked_gadget = BatchLogUp::new(true);
            assert_eq!(
                masked_gadget.num_permutation_challenges(lookups.len()),
                lookups.len() * 2 + 1
            );
            assert_eq!(BatchLogUp::new(false).num_permutation_challenges(0), 0);
            assert_eq!(masked_gadget.num_permutation_challenges(0), 0);
            let masked = symbolic_constraints_with_challenges::<Val, EF, _, _>(
                &air,
                layout,
                &lookups,
                &masked_gadget,
                masked_gadget.num_permutation_challenges(lookups.len()),
            );
            assert_ne!(format!("{rc2:?}"), format!("{masked:?}"));
            let degree = |(b, e): &(Vec<_>, Vec<_>)| {
                b.iter()
                    .map(p3_air::symbolic::SymbolicExpression::<Val>::degree_multiple)
                    .chain(
                        e.iter()
                            .map(|c: &p3_air::symbolic::SymbolicExpressionExt<Val, EF>| {
                                c.degree_multiple()
                            }),
                    )
                    .max()
                    .unwrap()
            };
            assert_eq!(degree(&rc2), degree(&masked), "masking changed the degree");
        }
    }

    #[test]
    fn offsets_sum_to_zero_over_the_airs_with_lookups() {
        let mut next = 0u32;
        let mut sample = || {
            next += 1;
            EF::from_u32(next * 1000)
        };
        let offsets = accumulator_offsets(true, [true, false, true, true], &mut sample);
        assert_eq!(offsets[1], EF::ZERO);
        assert_eq!(offsets.iter().copied().sum::<EF>(), EF::ZERO);
        assert_eq!(offsets[0], EF::from_u32(1000));
        assert_eq!(offsets[2], EF::from_u32(2000));
        assert_eq!(next, 2, "k AIRs with lookups take k - 1 samples");

        // Unmasked, or with one AIR with lookups, every offset is zero and nothing is sampled.
        let mut never = || -> EF { panic!("sampled without masking") };
        assert!(
            accumulator_offsets(false, [true, true], &mut never)
                .iter()
                .all(|o| *o == EF::ZERO)
        );
        assert!(
            accumulator_offsets(true, [false, true], &mut never)
                .iter()
                .all(|o| *o == EF::ZERO)
        );
    }

    #[test]
    fn uniform_base_rejects_out_of_range_draws() {
        // BabyBear's order is just below 2^31: draws are masked to 31 bits, and the order itself
        // and everything above it are redrawn.
        let mut stream = [u64::MAX, (1 << 31) - 1, 0x7800_0001, 5].into_iter();
        let x = uniform_base::<Val>(&mut || stream.next().unwrap());
        assert_eq!(x, Val::from_u32(5));
        assert!(stream.next().is_none());
    }

    /// Prove the byte bus under the hiding config with the given accumulator offsets.
    fn prove_with_offsets(
        offsets: Option<Vec<EF>>,
    ) -> Result<(), BatchVerificationError<crate::PcsError<HidingConfig>>> {
        let config = hiding_config();
        let airs = [ByteBusAir::Sender, ByteBusAir::Table];
        let degree_bits = LOG_HEIGHT + config.is_zk();
        let prover_data =
            ProverData::from_airs_and_degrees(&config, &airs, &[degree_bits, degree_bits]).unwrap();
        let (sender, table) = (sender_trace(0x5a), table_trace(0x5a));
        let traces = [&sender, &table];
        let public_values: Vec<Vec<Val>> = vec![vec![], vec![]];
        let instances = StarkInstance::new_multiple(&airs, &traces, &public_values);
        let proof = prove_batch_inner(&config, &instances, &prover_data, None, offsets).unwrap();
        verify_batch(&config, &airs, &proof, &public_values, &prover_data.common)
    }

    #[test]
    fn offsets_that_do_not_cancel_are_rejected() {
        // Offsets summing to zero verify, whatever they are; the prover's own draw verifies.
        let d = EF::from_u32(OFFSET);
        prove_with_offsets(Some(vec![d, -d])).unwrap();
        prove_with_offsets(None).unwrap();

        // Every constraint holds per AIR with any offsets, but offsets that do not sum to zero
        // leave mask * sum(d) in the cross-AIR sum, and the batch is rejected.
        let err = prove_with_offsets(Some(vec![d, EF::ZERO])).unwrap_err();
        assert!(
            matches!(
                err,
                BatchVerificationError::Lookup(LookupError::TerminalSumNonZero)
            ),
            "{err:?}"
        );
    }
}
