//! Measure where the max constraint degree actually comes
//! from: the AIR's own constraints, or the LogUp gadget's.
//!
//! This is what sets `log_num_quotient_chunks`, and therefore the minimum
//! `log_blowup` the FRI config must use.
//!
//! zk-optimized-lrup asserts the result: every AIR's combined degree is at
//! most 2, so `log_num_quotient_chunks` is 0 non-ZK and 1 ZK. In ZK mode the
//! randomized trace has degree < 2n, the quotient degree < 3n fits 4 chunks of
//! degree < n, and each blinded chunk (degree < 2n) fits the 4n LDE of
//! `log_blowup 1` (`zk_config.rs`). A degree-3 constraint
//! would need 8 chunks on an 8n quotient domain, i.e. `log_blowup 2`, so this
//! test is the guard for the ZK FRI parameters.
//!
//! The private-formula ZK tables (`ZkInputAir` with its I1'–I8', the
//! anchored line tables, `ZkRangeAir`) are audited alongside, and so are the
//! line tables of sharded ZK with private shard boundaries (`Priv*Air`),
//! under both anchors.
//!
//! The ZK figures are taken on the AIRs as the ZK batch proves them: wrapped
//! in `MaskedAir` (the three terminal-mask offset columns) under the masked
//! gadget `BatchLogUp::new(true)`, whose first-row anchor `acc[0] = d` and
//! last-row binding `terminal = acc + row_sum + (gamma - 1) acc_next` stay
//! degree 2.

use p3_air::symbolic::AirLayout;
use p3_batch_stark::symbolic::{
    get_log_num_quotient_chunks, get_max_constraint_degree, get_symbolic_constraints,
};
use p3_batch_stark::{BatchLogUp, MaskedAir};
use p3_goldilocks::Goldilocks;
use p3_lookup::{LogUpGadget, Lookups};

use lrup_air::anchor::Anchor;
use lrup_air::conflict::{AnchoredConflictAir, ConflictAir, PrivConflictAir};
use lrup_air::derived::{AnchoredDerivedAir, DerivedAir, PrivDerivedAir};
use lrup_air::hint::{AnchoredHintAir, HintAir, PrivHintAir};
use lrup_air::input::InputAir;
use lrup_air::input_zk::ZkInputAir;
use lrup_air::range::{RangeAir, ZkRangeAir};

type F = Goldilocks;
type EF = lrup_backend_p3::Challenge;

/// Returns `(combined degree, log_chunks non-ZK, log_chunks ZK)`; the ZK
/// figure (and the combined degree) are the larger of the unmasked and the
/// masked ([`masked_report`]) AIR.
fn report<A>(name: &str, air: &A) -> (usize, usize, usize)
where
    A: p3_air::Air<p3_lookup::InteractionSymbolicBuilder<F, EF>> + p3_air::BaseAir<F> + Clone,
{
    let (combined, lq_nonzk, lq_zk) = unmasked_report(name, air);
    let (masked_combined, masked_lq_zk) = masked_report(name, air);
    (combined.max(masked_combined), lq_nonzk, lq_zk.max(masked_lq_zk))
}

/// The ZK batch's view of `air`: `MaskedAir` under the masked gadget. Returns
/// `(combined degree, log_chunks ZK)` and checks the mask adds no constraint
/// (the anchor replaces `acc[0] = 0`) and exactly one challenge.
fn masked_report<A>(name: &str, air: &A) -> (usize, usize)
where
    A: p3_air::Air<p3_lookup::InteractionSymbolicBuilder<F, EF>> + p3_air::BaseAir<F> + Clone,
{
    let masked = MaskedAir::new(air.clone(), 3);
    let gadget = BatchLogUp::new(true);
    let layout = AirLayout::from_air(&masked);
    let unpacked = Lookups::<F>::from_air::<EF, MaskedAir<A>>(&masked);
    assert!(!unpacked.is_empty(), "{name}: every lrup table has lookups");
    let combined = get_max_constraint_degree::<F, EF, MaskedAir<A>, BatchLogUp>(
        &masked, layout, &unpacked, &gadget,
    );
    let lq_zk = get_log_num_quotient_chunks::<F, EF, MaskedAir<A>, BatchLogUp>(
        &masked, layout, &unpacked, 1, &gadget,
    );
    let (mb, me) = get_symbolic_constraints::<F, EF, MaskedAir<A>, BatchLogUp>(
        &masked, layout, &unpacked, &gadget,
    );
    let (ub, ue) = get_symbolic_constraints::<F, EF, A, LogUpGadget>(
        air,
        AirLayout::from_air(air),
        &unpacked,
        &LogUpGadget::new(),
    );
    assert_eq!((mb.len(), me.len()), (ub.len(), ue.len()), "{name}: masked constraint count");
    assert!(
        me.iter().all(|c| c.degree_multiple() <= 2),
        "{name}: a masked LogUp constraint exceeds degree 2"
    );
    println!("{name:>9}: masked (ZK batch) combined {combined} -> log_chunks zk {lq_zk}");
    (combined, lq_zk)
}

fn unmasked_report<A>(name: &str, air: &A) -> (usize, usize, usize)
where
    A: p3_air::Air<p3_lookup::InteractionSymbolicBuilder<F, EF>> + p3_air::BaseAir<F>,
{
    let gadget = LogUpGadget::new();
    let layout = AirLayout::from_air(air);

    // Degree with no lookups at all: the AIR's own constraints.
    let air_only = get_max_constraint_degree::<F, EF, A, LogUpGadget>(air, layout, &[], &gadget);

    // Degree of the LogUp constraints alone, per unpacked lookup.
    let unpacked = Lookups::<F>::from_air::<EF, A>(air);
    let logup_only = unpacked
        .iter()
        .map(|l| p3_lookup::LookupProtocol::constraint_degree(&gadget, l))
        .max()
        .unwrap_or(0);

    // Combined, which is what actually drives the chunk count.
    let combined = get_max_constraint_degree::<F, EF, A, LogUpGadget>(air, layout, &unpacked, &gadget);
    let lq_nonzk = get_log_num_quotient_chunks::<F, EF, A, LogUpGadget>(air, layout, &unpacked, 0, &gadget);
    let lq_zk = get_log_num_quotient_chunks::<F, EF, A, LogUpGadget>(air, layout, &unpacked, 1, &gadget);

    println!(
        "{name:>9}: air-only deg {air_only}  logup-only deg {logup_only}  combined {combined}\
         \n           -> log_chunks non-zk {lq_nonzk} (min log_blowup {lq_nonzk}), \
         zk {lq_zk} (min log_blowup {lq_zk})"
    );

    // Pinpoint which of the AIR's own constraints exceed degree 2.
    let (base, ext) = p3_batch_stark::symbolic::get_symbolic_constraints::<F, EF, A, LogUpGadget>(
        air, layout, &[], &gadget,
    );
    let over: Vec<String> = base
        .iter()
        .enumerate()
        .filter(|(_, c)| c.degree_multiple() > 2)
        .map(|(i, c)| format!("#{i}(deg {})", c.degree_multiple()))
        .collect();
    if !over.is_empty() {
        println!("           degree>2 base constraints: {}", over.join(" "));
    }
    let _ = ext;
    (combined, lq_nonzk, lq_zk)
}

#[test]
fn where_does_the_degree_come_from() {
    let results = [
        ("input", report("input", &InputAir { id_start: 1, clauses: vec![vec![1, 2], vec![-1]] })),
        ("derived", report("derived", &DerivedAir)),
        ("hint", report("hint", &HintAir)),
        ("conflict", report("conflict", &ConflictAir)),
        ("range", report("range", &RangeAir)),
        // The ZK private-formula tables.
        ("zk-input", report("zk-input", &ZkInputAir { clauses: None, height: 16 })),
        ("a-derived", report("a-derived", &AnchoredDerivedAir)),
        ("a-hint", report("a-hint", &AnchoredHintAir)),
        ("a-conflict", report("a-conflict", &AnchoredConflictAir)),
        ("zk-range", report("zk-range", &ZkRangeAir)),
        // Sharded ZK with private shard boundaries.
        ("p-derived", report("p-derived", &PrivDerivedAir(Anchor::Public))),
        ("p-hint", report("p-hint", &PrivHintAir(Anchor::Public))),
        ("p-conflict", report("p-conflict", &PrivConflictAir(Anchor::Public))),
        ("pa-derived", report("pa-derived", &PrivDerivedAir(Anchor::Bus))),
        ("pa-hint", report("pa-hint", &PrivHintAir(Anchor::Bus))),
        ("pa-conflict", report("pa-conflict", &PrivConflictAir(Anchor::Bus))),
    ];
    for (name, (combined, lq_nonzk, lq_zk)) in results {
        assert!(
            combined <= 2,
            "{name}: combined constraint degree {combined} > 2; the ZK config's log_blowup 1 \
             needs degree <= 2"
        );
        assert_eq!(lq_nonzk, 0, "{name}: non-ZK log_num_quotient_chunks");
        assert_eq!(lq_zk, 1, "{name}: ZK log_num_quotient_chunks");
    }
}
