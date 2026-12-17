//! Measure where the max constraint degree actually comes
//! from: the AIR's own constraints, or the LogUp gadget's.
//!
//! This is what sets `log_num_quotient_chunks`, and therefore the minimum
//! `log_blowup` the FRI config must use.

use p3_air::symbolic::AirLayout;
use p3_batch_stark::symbolic::{get_log_num_quotient_chunks, get_max_constraint_degree};
use p3_goldilocks::Goldilocks;
use p3_lookup::{LogUpGadget, Lookups};

use lrup_air::conflict::ConflictAir;
use lrup_air::derived::DerivedAir;
use lrup_air::hint::HintAir;
use lrup_air::input::InputAir;
use lrup_air::range::RangeAir;

type F = Goldilocks;
type EF = lrup_backend_p3::Challenge;

fn report<A>(name: &str, air: &A)
where
    A: p3_air::Air<p3_lookup::InteractionSymbolicBuilder<F, EF>> + p3_air::BaseAir<F>,
{
    let gadget = LogUpGadget::new();
    let layout = AirLayout::from_air(air);
    // No lrup AIR has periodic columns, so the degree does not depend on the
    // trace length (p3 0.9 takes it for periodic-column degrees).
    let n = 1 << 16;

    // Degree with no lookups at all: the AIR's own constraints.
    let air_only = get_max_constraint_degree::<F, EF, A, LogUpGadget>(air, layout, n, &[], &gadget);

    // Degree of the LogUp constraints alone, per unpacked lookup.
    let unpacked = Lookups::<F>::from_air::<EF, A>(air);
    let logup_only = unpacked
        .iter()
        .map(|l| p3_lookup::LookupProtocol::constraint_degree(&gadget, l))
        .max()
        .unwrap_or(0);

    // Combined, which is what actually drives the chunk count.
    let combined = get_max_constraint_degree::<F, EF, A, LogUpGadget>(air, layout, n, &unpacked, &gadget);
    let lq_nonzk = get_log_num_quotient_chunks::<F, EF, A, LogUpGadget>(air, layout, n, &unpacked, 0, &gadget);
    let lq_zk = get_log_num_quotient_chunks::<F, EF, A, LogUpGadget>(air, layout, n, &unpacked, 1, &gadget);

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
}

#[test]
fn where_does_the_degree_come_from() {
    report("input", &InputAir { id_start: 1, clauses: vec![vec![1, 2], vec![-1]] });
    report("derived", &DerivedAir);
    report("hint", &HintAir);
    report("conflict", &ConflictAir);
    report("range", &RangeAir);
}
