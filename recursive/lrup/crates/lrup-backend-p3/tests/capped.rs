//! Cap-driven sharded proving: every line-indexed table of every
//! shard padded to exactly its cap, beyond its next power of two, so all
//! shards share one shape. The pad fills of spec §3 are defined row by row,
//! so the AIRs must accept any amount of padding; these proofs check it.

mod common;

use lrup_backend_p3::{
    Padding, ShardLayout, ShardedCertificate, ShardedProveError, prove_sharded_capped,
    prove_sharded_layout, verify_sharded, verify_sharded_parts,
};
use lrup_core::{Proof, parse_dimacs, parse_lrup};
use lrup_air::range::RANGE_BITS;
use lrup_shard::{CapPlan, ShardCaps, plan_caps};
use lrup_trace::TraceSource;

const TINY: &str = "\
p cnf 4 8
1 1 2 -3 0
2 -1 -2 3 0
3 2 3 -4 0
4 -2 -3 4 0
5 -1 -3 -4 0
6 1 3 4 0
7 -1 2 4 0
8 1 -2 -4 0
9 1 2 0 1 6 3 0
10 1 3 0 9 8 6 0
11 1 0 10 9 4 8 0
12 2 0 11 7 5 3 0
13 0 11 12 2 4 5 0
";

fn clauses(proof: &Proof) -> Vec<Vec<i32>> {
    proof.inputs.iter().map(|c| c.lits.clone()).collect()
}

/// Prove along `plan`, round-trip the certificate, verify from the formula,
/// and check every shard's line-indexed tables sit exactly at the caps.
fn prove_and_check(proof: &Proof, cnf: &str, plan: &CapPlan) -> ShardedCertificate {
    let (cert, _) = prove_sharded_capped(proof, plan);
    let cert = ShardedCertificate::from_bytes(&cert.to_bytes()).unwrap();
    assert_eq!(cert.id_ends(), plan.id_ends());

    let caps = &plan.caps;
    let log = |c: u64| c.trailing_zeros() as usize;
    let want = [log(caps.derived), log(caps.hint), log(caps.conflict)];
    for (i, shard) in cert.shards.iter().enumerate() {
        let db = &shard.batch_proof.degree_bits;
        // [input,] derived, hint, conflict, range
        let first = if i == 0 { 1 } else { 0 };
        assert_eq!(db.len(), first + 4, "shard {i} instance count");
        assert_eq!(db[first..first + 3], want, "shard {i} line-table heights");
        assert_eq!(db[first + 3], RANGE_BITS, "shard {i} T_range");
        if i == 0 {
            assert_eq!(db[0], log(plan.padded_input_rows()), "T_input at its power of two");
        }
    }
    // Every shard after the first has one shape.
    let shapes: Vec<&Vec<usize>> = cert.shards[1..].iter().map(|s| &s.batch_proof.degree_bits).collect();
    assert!(shapes.windows(2).all(|w| w[0] == w[1]), "middle shards share one shape");

    let id_end = *plan.id_ends().last().unwrap();
    verify_sharded(&parse_dimacs(cnf, id_end), &cert).expect("capped certificate must verify");
    cert
}

/// The chain refutation into 4 shards of one shape, each padded to
/// T_derived 2, T_hint 2, T_conflict 4.
#[test]
fn chain_four_shards_one_shape() {
    let (lrup, cnf) = common::chain(8);
    let proof = parse_lrup(&lrup);
    let plan = plan_caps(&proof, &ShardCaps::from_log2(1, 1, 2)).unwrap();
    assert_eq!(plan.id_ends(), [11, 13, 15, 17]);
    prove_and_check(&proof, &cnf, &plan);
}

/// Caps well beyond the next power of two of every table: the chain in two
/// shards, T_derived/T_hint at 8 rows holding 3-4 real rows each.
#[test]
fn chain_padded_beyond_next_power_of_two() {
    let (lrup, cnf) = common::chain(8);
    let proof = parse_lrup(&lrup);
    let plan = plan_caps(&proof, &ShardCaps::from_log2(3, 3, 3)).unwrap();
    assert_eq!(plan.shards.len(), 2);
    for s in &plan.shards {
        assert!(s.rows.derived.next_power_of_two() < plan.caps.derived, "{s:?}");
        assert!(s.rows.hint.next_power_of_two() < plan.caps.hint, "{s:?}");
    }
    prove_and_check(&proof, &cnf, &plan);
}

/// One shard (the whole refutation) with every table at 4x its minimum.
#[test]
fn tiny_single_shard_padded_4x() {
    let proof = parse_lrup(TINY);
    let rows = lrup_shard::line_rows(&proof);
    let total = |f: fn(&lrup_shard::LineRows) -> u64| rows.iter().map(f).sum::<u64>();
    let caps = ShardCaps::new(
        4 * total(|r| r.derived).next_power_of_two(),
        4 * total(|r| r.hint).next_power_of_two(),
        4 * total(|r| r.conflict).next_power_of_two(),
    )
    .unwrap();
    let plan = plan_caps(&proof, &caps).unwrap();
    assert_eq!(plan.shards.len(), 1);
    const TINY_CNF: &str = "p cnf 4 8\n1 2 -3 0\n-1 -2 3 0\n2 3 -4 0\n-2 -3 4 0\n\
                            -1 -3 -4 0\n1 3 4 0\n-1 2 4 0\n1 -2 -4 0\n";
    prove_and_check(&proof, TINY_CNF, &plan);
}

/// A layout whose shard does not fit the caps is refused, not padded short.
#[test]
fn shard_over_its_cap_is_refused() {
    let proof = parse_lrup(TINY);
    let source = TraceSource::new(&proof);
    let layout = ShardLayout {
        id_ends: vec![13],
        padding: Padding::Caps(ShardCaps::from_log2(1, 1, 1)),
    };
    let r = prove_sharded_layout(&clauses(&proof), 1, &layout, |spec| {
        source.shard(spec.id_start..=spec.id_end, spec.with_input)
    });
    match r {
        Err(ShardedProveError::OverCap { shard: 0, .. }) => {}
        Err(e) => panic!("expected OverCap, got {e}"),
        Ok(_) => panic!("an over-cap shard was proved"),
    }
}

/// Padding is the prover's choice and does not change the statement: the
/// same split at minimum and at capped heights both verify.
#[test]
fn padding_is_not_part_of_the_statement() {
    let (lrup, _) = common::chain(8);
    let proof = parse_lrup(&lrup);
    let source = TraceSource::new(&proof);
    let shard = |spec: &lrup_backend_p3::ShardSpec| {
        source.shard(spec.id_start..=spec.id_end, spec.with_input)
    };
    for padding in [Padding::Pow2, Padding::Caps(ShardCaps::from_log2(4, 4, 4))] {
        let layout = ShardLayout { id_ends: vec![12, 17], padding };
        let (cert, _) = prove_sharded_layout(&clauses(&proof), 1, &layout, shard).unwrap();
        verify_sharded_parts(&clauses(&proof), 1, &cert)
            .unwrap_or_else(|e| panic!("{padding:?}: {e}"));
    }
}
