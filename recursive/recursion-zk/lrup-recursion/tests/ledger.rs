//! The per-layer error ledger (`lrup_recursion::ledger`, whose module docs
//! give every formula) as a test. It fails if any configured layer drops below its target: a
//! lowered query count or query proof of work, a smaller blowup at the same queries, or a field
//! term above 2^-148 at the largest shape.
//!
//! Layers: lrup's shard proofs (`FriParams::LRUP_INNER`, which `tests/fixtures.rs` ties to
//! lrup's `make_config`), every recursion preset (`FriParams::RECURSION_PRESETS`), and the outer
//! hiding wrap (`OuterZkConfig::PRODUCTION`, the fork's `GoldilocksD3W12ZkParams::outer_wrap`, at
//! `ShapeBound::OUTER_WRAP`, which `tests/outer_zk.rs` checks against the real wrap proofs).
//!
//! Run with `--nocapture` to print the ledger.

use lrup_recursion::config::FriParams;
use lrup_recursion::fixtures::{Hole7, LoadedCertificate, hole7_input};
use lrup_recursion::ledger::{
    FIELD_TERM_MAX_LOG2, Fri, LOG2_MAX_PROOFS, Layer, ProofShape, SYSTEM_BITS, ShapeBound,
    TARGET_BITS, layers,
};
use lrup_recursion::statement::{MonoStatement, shard_statements};
use p3_circuit_prover::config::GoldilocksD3W12ZkParams;

fn print(layer: &Layer) {
    let fri = layer.fri;
    eprintln!(
        "{}: log_blowup {}, {} queries x {:.4} bits + {} PoW = {:.2} FRI bits",
        layer.name,
        fri.log_blowup,
        fri.num_queries,
        fri.bits_per_query(),
        fri.query_pow_bits,
        fri.bits()
    );
    for (name, t) in layer.field_terms().iter() {
        eprintln!("    {name:<13} 2^{t:.1}");
    }
    eprintln!("    per proof     2^{:.3}", layer.error_log2());
}

/// The FRI query term alone reaches 140 bits in every layer.
#[test]
fn every_layer_reaches_the_target() {
    let layers = layers();
    // lrup's shard proofs, both recursion presets, the outer wrap.
    assert_eq!(layers.len(), 2 + FriParams::RECURSION_PRESETS.len());
    for layer in &layers {
        print(layer);
        let bits = layer.fri.bits();
        assert!(
            bits >= TARGET_BITS,
            "{}: {bits:.2} FRI bits < {TARGET_BITS}",
            layer.name
        );
    }
}

/// The configured values and their exact bits: rate 1/2 with
/// 285 queries for lrup, rate 1/4 with 175 or rate 1/8 with 143 for the recursion layers, rate
/// 1/8 with 143 for the outer wrap, 22 bits of query proof of work everywhere.
#[test]
fn configured_parameters() {
    let bits = |fri: Fri| (fri.bits() * 100.0).round() / 100.0;
    let inner = Fri::from_params(FriParams::LRUP_INNER);
    assert_eq!((inner.log_blowup, inner.query_pow_bits), (1, 22));
    assert_eq!(bits(inner), 140.29);
    let provisional = Fri::from_params(FriParams::RECURSION_PROVISIONAL);
    assert_eq!(
        (provisional.log_blowup, provisional.query_pow_bits),
        (2, 22)
    );
    assert_eq!(bits(provisional), 140.66);
    let rate_8 = Fri::from_params(FriParams::RECURSION_RATE_1_8);
    assert_eq!((rate_8.log_blowup, rate_8.query_pow_bits), (3, 22));
    assert_eq!(bits(rate_8), 140.70);
    let outer = Fri::from_zk(GoldilocksD3W12ZkParams::outer_wrap());
    assert_eq!((outer.log_blowup, outer.query_pow_bits), (3, 22));
    assert_eq!(bits(outer), 140.70);
    // Hiding covers every opening at 143 queries: 2 * (143 + 3 * 2) = 298 values, 512 rows.
    let wrap = GoldilocksD3W12ZkParams::outer_wrap();
    assert_eq!(wrap.hiding_budget(), Some(298));
    assert_eq!(wrap.min_trace_height(), Some(512));
}

/// At the largest shapes every field term is at most 2^-148, each proof's whole error at most
/// 2^-140, and the union bound over 2^10 proofs leaves at least 130 bits (128 + 2 of headroom).
#[test]
fn field_terms_at_the_largest_shapes() {
    let mut worst = f64::NEG_INFINITY;
    for layer in layers() {
        print(&layer);
        for (name, t) in layer.field_terms().iter() {
            assert!(
                t <= FIELD_TERM_MAX_LOG2,
                "{}: {name} 2^{t:.2} > 2^{FIELD_TERM_MAX_LOG2}",
                layer.name
            );
        }
        let error = layer.error_log2();
        assert!(
            error <= -TARGET_BITS,
            "{}: per-proof error 2^{error:.3}",
            layer.name
        );
        worst = worst.max(error);
    }
    let certificate = -(worst + f64::from(LOG2_MAX_PROOFS));
    eprintln!("union bound over 2^{LOG2_MAX_PROOFS} proofs: {certificate:.2} bits");
    assert!(certificate >= SYSTEM_BITS + 2.0, "{certificate:.2}");
}

/// The lrup bound's height-independent inputs cover lrup's real proofs: every hole7 fixture proof
/// (monolithic and each shard of K = 2 and K = 5) lies within it. The widest proof (with T_input)
/// has 180 batched openings, under spec-v4 §1's 186 (which counts every main column at both
/// points); every proof sends COPY's 4-tuple, the widest message.
#[test]
fn lrup_proofs_lie_within_their_bound() {
    let bound = ShapeBound::LRUP_INNER;
    let log_blowup = FriParams::LRUP_INNER.log_blowup;
    let mut widest = 0;
    for fixture in Hole7::ALL {
        let cert = fixture.load().unwrap();
        let input = hole7_input(cert.id_end().unwrap()).unwrap();
        let shapes: Vec<ProofShape> = match cert {
            LoadedCertificate::Mono(cert) => {
                let st = MonoStatement::new(&input);
                let common = st.common(&cert.batch_proof.degree_bits);
                vec![ProofShape::of(&cert.batch_proof, &common, log_blowup)]
            }
            LoadedCertificate::Sharded(cert) => {
                let statements = shard_statements(&input, &cert).unwrap();
                cert.shards
                    .iter()
                    .zip(&statements)
                    .map(|(shard, st)| {
                        let common = st.common(&shard.batch_proof.degree_bits);
                        ProofShape::of(&shard.batch_proof, &common, log_blowup)
                    })
                    .collect()
            }
        };
        for (i, shape) in shapes.iter().enumerate() {
            eprintln!("{fixture:?} proof {i}: {shape:?}");
            shape
                .check_within(&bound)
                .unwrap_or_else(|e| panic!("{fixture:?} proof {i}: {e}"));
            assert_eq!(shape.message_width, bound.message_width);
            widest = widest.max(shape.batched_openings);
        }
    }
    assert_eq!(widest, 180);
}
