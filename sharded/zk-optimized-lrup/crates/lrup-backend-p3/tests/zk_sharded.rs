//! Sharded zero-knowledge proving: uniform caps,
//! cross-shard terminal mask, replayed randomness, hiding, the private
//! formula (`com_F` in shard 0), private shard boundaries (no `id_end` in
//! the certificate; T_conflict tied to T_derived on the MEM bus).
//!
//! Every ZK shard is ≥ 5.5 GB of prover memory (T_range alone, 2^20 rows):
//! run with `--test-threads=1`. The hooks (`with_perturbed_offsets`,
//! `with_phase2_seed_divergence`) are process-global, which one thread also
//! keeps safe. The hole7 test reads `tests/fixtures/hole7.{lrup,cnf}`.
//!
//! Rejection is a verifier error or a panic, as in `sharded.rs`, except
//! where a test asks for a specific error.

use std::collections::BTreeSet;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::OnceLock;

use p3_air::BaseAir;
use p3_batch_stark::{
    BatchLogUp, BatchTranscript, BatchVerificationError, BusLayout, CommonData, ProverData,
    StarkGenericConfig, sample_shared_lookup_challenges, shard_binding,
};
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64};
use p3_lookup::logup::LogUpGadget;
use p3_lookup::{LookupError, LookupProtocol};

use lrup_backend_p3::test_hooks::{
    ZkConfig, make_zk_verifier_config, with_perturbed_offsets, with_phase2_seed_divergence,
    zk_shard_batch,
};
use lrup_backend_p3::{
    CertificateKind, Challenge, ShardedCertificate, ShardedVerifyError, ZK_MIN_HEIGHT,
    ZkShardedCertificate, certificate_kind, prove_sharded, prove_zk_sharded,
    prove_zk_sharded_parts, shard_specs, verify_zk_sharded, zk_layout, zk_layout_id_ends,
};
use lrup_core::{Proof, parse_dimacs, parse_lrup};
use lrup_shard::{LineRows, ZkCaps};
use lrup_trace::TraceSource;

type Val = p3_goldilocks::Goldilocks;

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

const TINY_CNF: &str = "\
p cnf 4 8
1 2 -3 0
-1 -2 3 0
2 3 -4 0
-2 -3 4 0
-1 -3 -4 0
1 3 4 0
-1 2 4 0
1 -2 -4 0
";

/// `log2(ZK_MIN_HEIGHT) + 1`: ZK `degree_bits` are extended degrees.
const FLOOR_BITS: usize = 11;
const RANGE_BITS_EXT: usize = lrup_air::range::RANGE_BITS + 1;

fn tiny() -> Proof {
    parse_lrup(TINY)
}

fn clauses(proof: &Proof) -> Vec<Vec<i32>> {
    proof.inputs.iter().map(|c| c.lits.clone()).collect()
}

fn round_trip(cert: &ZkShardedCertificate) -> ZkShardedCertificate {
    let bytes = cert.to_bytes();
    assert_eq!(certificate_kind(&bytes), CertificateKind::ZkSharded);
    ZkShardedCertificate::from_bytes(&bytes).expect("certificate round-trip failed")
}

/// TINY in the canonical layout of `m` lines per shard.
fn prove_tiny(m: usize) -> ZkShardedCertificate {
    let proof = tiny();
    round_trip(&prove_zk_sharded(&proof, &zk_layout(&proof, m, None)).0)
}

/// The canonical caps of an explicit cut (`lrup_shard::zk_caps`).
fn canonical_caps(proof: &Proof, id_ends: &[u32]) -> ZkCaps {
    let lines = lrup_shard::line_rows(proof);
    let mut rows = Vec::new();
    let mut acc = LineRows::default();
    let mut ends = id_ends.iter().peekable();
    for (line, r) in proof.lrup_lines.iter().zip(&lines) {
        acc = LineRows {
            derived: acc.derived + r.derived,
            hint: acc.hint + r.hint,
            conflict: acc.conflict + r.conflict,
        };
        if ends.peek() == Some(&&line.id) {
            rows.push(acc);
            acc = LineRows::default();
            ends.next();
        }
    }
    lrup_shard::zk_caps(&rows, ZK_MIN_HEIGHT as u64)
}

/// TINY cut at `id_ends`, with that cut's canonical caps.
fn prove_tiny_ends(id_ends: &[u32]) -> ZkShardedCertificate {
    let proof = tiny();
    let source = TraceSource::new(&proof);
    let caps = canonical_caps(&proof, id_ends);
    let (cert, _, _) =
        prove_zk_sharded_parts(&clauses(&proof), id_ends, &caps, ZK_MIN_HEIGHT, |spec| {
            source.shard(spec.id_start..=spec.id_end, spec.with_input)
        });
    round_trip(&cert)
}

fn verify(cert: &ZkShardedCertificate) -> Result<(), ShardedVerifyError> {
    verify_zk_sharded(&cert.formula, cert).map(|_| ())
}

fn expect_reject(name: &str, run: impl FnOnce() -> Result<(), ShardedVerifyError>) {
    let outcome = catch_unwind(AssertUnwindSafe(run));
    assert!(!matches!(outcome, Ok(Ok(_))), "{name}: ACCEPTED");
}

fn terminals(cert: &ZkShardedCertificate, s: usize) -> Vec<Challenge> {
    cert.shards[s]
        .batch_proof
        .lookup_terminals
        .iter()
        .map(|t| t.expect("every lrup table has lookups").0)
        .collect()
}

/// The canonical shape: every shard's line tables (and T_range) at the same
/// `degree_bits`, T_input in shard 0 only.
fn assert_canonical(cert: &ZkShardedCertificate) {
    let line_bits: Vec<&[usize]> = cert
        .shards
        .iter()
        .enumerate()
        .map(|(s, shard)| {
            let db = &shard.batch_proof.degree_bits;
            assert_eq!(db.len(), if s == 0 { 5 } else { 4 }, "shard {s}: T_input in shard 0 only");
            &db[db.len() - 4..]
        })
        .collect();
    for (s, bits) in line_bits.iter().enumerate() {
        assert_eq!(*bits, line_bits[0], "shard {s}: line tables off the common caps");
        assert_eq!(bits[3], RANGE_BITS_EXT);
        assert!(bits.iter().all(|&b| b >= FLOOR_BITS), "shard {s}: below the hiding floor");
    }
    assert!(cert.shards[0].batch_proof.degree_bits[0] >= FLOOR_BITS);
}

/// Sum of every shard's terminals.
fn global_terminal_sum(cert: &ZkShardedCertificate) -> Challenge {
    (0..cert.shards.len()).flat_map(|s| terminals(cert, s)).sum()
}

/// M = 3 on TINY: lines 9..=10 (the remainder, first) and 11..=13. Shared
/// by the tests that only read or tamper with it.
fn two_shards() -> &'static ZkShardedCertificate {
    static CERT: OnceLock<ZkShardedCertificate> = OnceLock::new();
    CERT.get_or_init(|| prove_tiny(3))
}

fn copy(cert: &ZkShardedCertificate) -> ZkShardedCertificate {
    ZkShardedCertificate::from_bytes(&cert.to_bytes()).unwrap()
}

// --- Layout ----------------------------------------------------------------

/// M ≥ L: one shard, the whole refutation, at the floor. Verified from the
/// serialized `.fcom` and certificate bytes (the CLI path); `--check-formula`
/// recomputes `com_F` from the DIMACS formula and the opening.
#[test]
fn tiny_one_shard_verifies() {
    let proof = tiny();
    let layout = zk_layout(&proof, 5, None);
    assert_eq!(zk_layout_id_ends(&proof, &layout), [13]);
    let (cert, opening, _) = prove_zk_sharded(&proof, &layout);
    let cert = round_trip(&cert);
    assert_eq!(
        cert.shards[0].batch_proof.degree_bits,
        [FLOOR_BITS, FLOOR_BITS, FLOOR_BITS, FLOOR_BITS, RANGE_BITS_EXT]
    );
    assert_eq!(global_terminal_sum(&cert), Challenge::ZERO);
    let fcom = lrup_backend_p3::FormulaCommitment::from_bytes(&cert.formula.to_bytes()).unwrap();
    verify_zk_sharded(&fcom, &cert).expect("one-shard ZK TINY must verify");
    let cnf = parse_dimacs(TINY_CNF, 13).clauses;
    assert!(lrup_backend_p3::check_formula(&cnf, &opening, &fcom));
}

/// M = 3: two shards, the remainder first. Line 11 cites 9 and 10, so the
/// shards balance only together.
#[test]
fn tiny_two_shards_verify() {
    let proof = tiny();
    let layout = zk_layout(&proof, 3, None);
    assert_eq!(layout.shards, [0..2, 2..5], "chunks aligned to the end");
    assert_eq!(zk_layout_id_ends(&proof, &layout), [10, 13]);

    let cert = two_shards();
    assert_canonical(cert);
    assert_eq!(global_terminal_sum(cert), Challenge::ZERO);
    for s in 0..2 {
        let shard_sum: Challenge = terminals(cert, s).iter().copied().sum();
        assert_ne!(shard_sum, Challenge::ZERO, "shard {s} balances alone");
    }
    verify(cert).expect("two-shard ZK TINY must verify");
}

/// M = 1: four shards (9, 10, 11, 12..=13), all at one shape.
#[test]
fn tiny_four_shards_canonical() {
    let proof = tiny();
    assert_eq!(zk_layout_id_ends(&proof, &zk_layout(&proof, 1, None)), [9, 10, 11, 13]);
    let cert = prove_tiny(1);
    assert_eq!(cert.shards.len(), 4);
    assert_canonical(&cert);
    verify(&cert).expect("four-shard ZK TINY must verify");
}

/// Three shards (9, 10..=11, 12..=13) — no M gives K = 3 on five lines —
/// through the parts API with that cut's canonical caps: a middle shard,
/// neither first nor final. The verifier accepts any layout.
#[test]
fn tiny_three_shards_verify() {
    let cert = prove_tiny_ends(&[9, 11, 13]);
    assert_eq!(cert.shards.len(), 3);
    assert_canonical(&cert);
    verify(&cert).expect("three-shard ZK TINY must verify");
}

/// hole7 at two shards (M = ⌈L/2⌉), verified from its DIMACS formula.
#[test]
fn hole7_two_shards_verify() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");
    let lrup = std::fs::read_to_string(format!("{dir}/hole7.lrup")).expect("tests/fixtures/hole7.lrup");
    let cnf = std::fs::read_to_string(format!("{dir}/hole7.cnf")).expect("tests/fixtures/hole7.cnf");
    let proof = parse_lrup(&lrup);
    let lines = proof.lrup_lines.len();
    let layout = zk_layout(&proof, lines.div_ceil(2), None);
    assert_eq!(layout.num_shards(), 2);
    let (cert, opening, _) = prove_zk_sharded(&proof, &layout);
    let cert = round_trip(&cert);
    assert_canonical(&cert);
    let caps = &layout.caps;
    let bits = |h: u64| h.trailing_zeros() as usize + 1;
    for shard in &cert.shards {
        let db = &shard.batch_proof.degree_bits;
        assert_eq!(
            db[db.len() - 4..db.len() - 1],
            [bits(caps.derived), bits(caps.hint), bits(caps.conflict)]
        );
    }
    verify_zk_sharded(&cert.formula, &cert).expect("two-shard ZK hole7 must verify");
    let cnf = parse_dimacs(&cnf, 0).clauses;
    assert!(lrup_backend_p3::check_formula(&cnf, &opening, &cert.formula));
}

// --- Private shard boundaries --------------------------

const FLOOR_CAPS: ZkCaps = ZkCaps {
    derived: ZK_MIN_HEIGHT as u64,
    hint: ZK_MIN_HEIGHT as u64,
    conflict: ZK_MIN_HEIGHT as u64,
};

/// TINY cut at `id_ends` with every table at the floor; `tamper` edits each
/// shard's trace (shard index, trace) before it is committed.
fn prove_tiny_tampered(
    id_ends: &[u32],
    tamper: impl Fn(usize, &mut lrup_trace::Trace),
) -> ZkShardedCertificate {
    let proof = tiny();
    let source = TraceSource::new(&proof);
    let specs = shard_specs(9, id_ends);
    let (cert, _, _) =
        prove_zk_sharded_parts(&clauses(&proof), id_ends, &FLOOR_CAPS, ZK_MIN_HEIGHT, |spec| {
            let mut trace = source.shard(spec.id_start..=spec.id_end, spec.with_input);
            tamper(specs.iter().position(|s| s == spec).unwrap(), &mut trace);
            trace
        });
    round_trip(&cert)
}

/// The traces [`prove_tiny_tampered`] commits, in shard order.
fn tampered_traces(
    id_ends: &[u32],
    tamper: impl Fn(usize, &mut lrup_trace::Trace),
) -> Vec<lrup_trace::Trace> {
    let proof = tiny();
    let source = TraceSource::new(&proof);
    shard_specs(9, id_ends)
        .iter()
        .enumerate()
        .map(|(i, spec)| {
            let mut trace = source.shard(spec.id_start..=spec.id_end, spec.with_input);
            tamper(i, &mut trace);
            trace
        })
        .collect()
}

/// Whether COPY and MEM balance over the **real** rows of all shards
/// (tuple multisets, by original ids): what the tampering tests keep intact,
/// so that only the padding rows' MEM tuples can be out of balance.
fn real_rows_balance(traces: &[lrup_trace::Trace]) -> bool {
    use std::collections::BTreeMap;
    let mut copy: BTreeMap<(u32, u32, i32, bool), i64> = BTreeMap::new();
    let mut mem: BTreeMap<(u32, i64, i32), i64> = BTreeMap::new();
    for t in traces {
        for r in &t.input_rows {
            *copy.entry((r.id, r.pos, r.lit, r.is_last)).or_default() += i64::from(r.use_count);
        }
        for r in &t.derived_rows {
            *copy.entry((r.id, r.pos, r.lit, r.is_last)).or_default() += i64::from(r.use_count);
            *mem.entry((r.id, 0, r.lit)).or_default() += i64::from(r.mult);
        }
        for r in &t.hint_rows {
            *copy.entry((r.h, r.pos, r.lit, r.last)).or_default() -= 1;
            if r.is_unit {
                *mem.entry((r.line, i64::from(r.hidx), -r.lit)).or_default() += i64::from(r.mult);
            } else {
                *mem.entry((r.line, r.s_u, r.lit)).or_default() -= 1;
            }
        }
        for r in &t.conflict_rows {
            *copy.entry((r.h, r.pos, r.lit, r.last)).or_default() -= 1;
            *mem.entry((r.line, i64::from(r.s_u), r.lit)).or_default() -= 1;
        }
    }
    copy.values().all(|&v| v == 0) && mem.values().all(|&v| v == 0)
}

/// The tampering tests' rejection must be the global bus balance (every
/// per-shard constraint holds on the forged traces), not a prover panic.
fn expect_unbalanced(name: &str, cert: &ZkShardedCertificate) {
    let err = verify(cert).expect_err(name);
    let msg = format!("{err:?}");
    assert!(msg.contains("TerminalSumNonZero"), "{name}: rejected for another reason: {msg}");
}

/// The bases come from the heights: shard 1 of a floor-height layout starts
/// at `H_input + max(line table heights of shard 0) = 2048`, whatever the cut.
#[test]
fn bases_are_a_function_of_the_heights() {
    let floor = [ZK_MIN_HEIGHT as u64; 3];
    let specs = lrup_backend_p3::zk_shard_specs(ZK_MIN_HEIGHT as u64, &[floor, floor]).unwrap();
    assert_eq!(specs.iter().map(|s| s.id_start).collect::<Vec<_>>(), [0, 2048]);
    let ids = lrup_backend_p3::IdMap::new(&shard_specs(9, &[10, 13]), &specs);
    assert_eq!([8, 9, 10, 11, 13].map(|i| ids.apply(i)), [8, 9, 10, 2048, 2050]);
    let ids = lrup_backend_p3::IdMap::new(&shard_specs(9, &[11, 13]), &specs);
    assert_eq!([8, 9, 11, 12, 13].map(|i| ids.apply(i)), [8, 9, 11, 2048, 2049]);
}

/// Two different cuts of TINY under the same caps both verify and have the
/// same public shape: same degree bits, same serialized length. Nothing in
/// the certificate says where the refutation was cut.
#[test]
fn the_cut_is_not_in_the_certificate() {
    let a = prove_tiny_tampered(&[10, 13], |_, _| ());
    let b = prove_tiny_tampered(&[11, 13], |_, _| ());
    verify(&a).expect("cut 9..=10 | 11..=13 must verify");
    verify(&b).expect("cut 9..=11 | 12..=13 must verify");
    for s in 0..2 {
        assert_eq!(a.shards[s].batch_proof.degree_bits, b.shards[s].batch_proof.degree_bits);
    }
    assert_eq!(a.to_bytes().len(), b.to_bytes().len());
}

/// Remove the conflict copy of `line` (the last one of T_conflict) from its
/// shard's trace and release the MEM demand of its literals on their base
/// rows. Returns the cited clause, whose COPY use [`uncite`] releases in the
/// trace that provides it. What is left is a T_conflict that ends one line
/// early, with every other bus balanced.
fn drop_conflict_copy(t: &mut lrup_trace::Trace, line: u32) -> u32 {
    let copy: Vec<_> = t.conflict_rows.iter().filter(|r| r.line == line).cloned().collect();
    assert!(!copy.is_empty() && t.conflict_rows.last().unwrap().line == line);
    t.conflict_rows.retain(|r| r.line != line);
    for c in &copy {
        if c.s_u == 0 {
            let base = t.derived_rows.iter_mut().find(|r| r.id == line && r.lit == c.lit);
            base.expect("clause literal").mult -= 1;
        } else {
            let unit = t
                .hint_rows
                .iter_mut()
                .find(|r| r.line == line && r.hidx == c.s_u && r.is_unit && r.lit == -c.lit);
            unit.expect("unit row").mult -= 1;
        }
    }
    copy[0].h
}

/// One citation less of clause `h`, in the trace that provides it.
fn uncite(t: &mut lrup_trace::Trace, h: u32) {
    let mut rows = 0;
    for r in t.input_rows.iter_mut().filter(|r| r.id == h) {
        r.use_count -= 1;
        rows += 1;
    }
    for r in t.derived_rows.iter_mut().filter(|r| r.id == h) {
        r.use_count -= 1;
        rows += 1;
    }
    assert!(rows > 0, "clause {h} is not provided by this trace");
}

/// A non-final shard whose T_conflict stops one line before its T_derived:
/// clause 10 is provided (and cited by shard 1) but never checked. COPY and
/// MEM stay balanced over the real rows, so the rejection is the boundary
/// binding: T_conflict's padding looks up line 10, T_derived's padding
/// provides 11.
#[test]
fn conflict_ending_before_derived_rejected() {
    let tamper = |s: usize, t: &mut lrup_trace::Trace| {
        if s == 0 {
            // Line 10's conflict cites input clause 6 (T_input, shard 0).
            let h = drop_conflict_copy(t, 10);
            assert_eq!(h, 6);
            uncite(t, h);
        }
    };
    assert!(real_rows_balance(&tampered_traces(&[10, 13], |_, _| ())), "honest traces balance");
    let forged = tampered_traces(&[10, 13], tamper);
    assert_eq!(forged[0].conflict_rows.last().unwrap().line, 9);
    assert_eq!(forged[0].derived_rows.last().unwrap().id, 10);
    assert!(real_rows_balance(&forged), "the forgery keeps the real rows balanced");
    // Without the repair the real rows do not balance (the check is live).
    assert!(!real_rows_balance(&tampered_traces(&[10, 13], |s, t| {
        if s == 0 {
            drop_conflict_copy(t, 10);
        }
    })));
    expect_unbalanced("unchecked last clause of shard 0", &prove_tiny_tampered(&[10, 13], tamper));
}

/// The final shard without its terminal conflict: T_conflict ends on the
/// last derived clause (12), not one line later. Its padding looks up line
/// 13; the final shard's T_derived padding provides 14.
#[test]
fn final_shard_without_terminal_rejected() {
    let tamper = |s: usize, t: &mut lrup_trace::Trace| {
        if s == 1 {
            assert_eq!(drop_conflict_copy(t, 13), 5);
        } else {
            // The terminal's conflict cites input clause 5 (shard 0).
            uncite(t, 5);
        }
    };
    let forged = tampered_traces(&[10, 13], tamper);
    assert_eq!(forged[1].conflict_rows.last().unwrap().line, 12);
    assert_eq!(forged[1].derived_rows.last().unwrap().id, 12);
    assert!(real_rows_balance(&forged), "the forgery keeps the real rows balanced");
    expect_unbalanced("no terminal conflict", &prove_tiny_tampered(&[10, 13], tamper));
}

// --- Cross-shard negatives ---------------------------------------------------

#[test]
fn reordered_shards_rejected() {
    expect_reject("swapped shards", || {
        let mut cert = copy(two_shards());
        cert.shards.swap(0, 1);
        verify(&cert)
    });
}

#[test]
fn dropped_shard_rejected() {
    expect_reject("final shard dropped", || {
        let mut cert = copy(two_shards());
        cert.shards.pop();
        verify(&cert)
    });
    expect_reject("first shard dropped", || {
        let mut cert = copy(two_shards());
        cert.shards.remove(0);
        verify(&cert)
    });
}

/// `+delta` on shard 0's T_hint terminal, `-delta` on shard 1's: the global
/// sum is unchanged, so the rejection must come from the per-shard
/// bindings (the last-row constraint and the transcript), not the sum.
#[test]
fn cross_shard_terminal_shift_rejected() {
    let mut cert = copy(two_shards());
    let delta = Challenge::from_u32(0x1234_5678) + Challenge::GENERATOR;
    cert.shards[0].batch_proof.lookup_terminals[2].as_mut().unwrap().0 += delta;
    cert.shards[1].batch_proof.lookup_terminals[1].as_mut().unwrap().0 -= delta;
    assert_eq!(global_terminal_sum(&cert), Challenge::ZERO);
    let err = verify(&cert).expect_err("shifted terminals must be rejected");
    assert!(
        !matches!(
            err,
            ShardedVerifyError::Batch(BatchVerificationError::Lookup(LookupError::TerminalSumNonZero))
        ),
        "the shift keeps the sum zero, so the rejection must come from elsewhere: {err:?}"
    );
}

/// Shard 1's T_hint mask column opened at `zeta` no longer matches its
/// commitment.
#[test]
fn tampered_mask_opening_rejected() {
    let mut cert = copy(two_shards());
    let ov = &mut cert.shards[1].batch_proof.opened_values.instances[1].base_opened_values;
    *ov.trace_local.last_mut().unwrap() += Challenge::ONE;
    verify(&cert).expect_err("a tampered mask-column opening must be rejected");
}

/// Offsets that do not cancel over the run (shard 1's first offset + 1, in
/// both phases): every shard verifies, the global terminal sum does not.
#[test]
fn offsets_not_summing_to_zero_rejected() {
    let cert = with_perturbed_offsets(1, || prove_tiny(3));
    assert_ne!(global_terminal_sum(&cert), Challenge::ZERO);
    match verify(&cert) {
        Err(ShardedVerifyError::Batch(BatchVerificationError::Lookup(
            LookupError::TerminalSumNonZero,
        ))) => {}
        other => panic!("expected TerminalSumNonZero, got {other:?}"),
    }
}

/// A phase-2 config from another seed recommits differently: the prover's
/// replay assertion trips.
#[test]
fn phase2_seed_divergence_trips_the_recommit_assert() {
    let Err(err) = catch_unwind(AssertUnwindSafe(|| {
        with_phase2_seed_divergence(0, || prove_tiny(5))
    })) else {
        panic!("a diverging phase-2 seed must not produce a certificate");
    };
    let msg = err
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| err.downcast_ref::<&str>().copied())
        .unwrap_or("");
    assert!(msg.contains("diverged from its phase-1 commitment"), "{msg}");
}

/// Non-ZK and ZK sharded certificates are told apart by their magic and
/// refused cleanly (an error, not a panic) by the other kind's decoder.
#[test]
fn certificate_kinds_refused_across_modes() {
    let nonzk = prove_sharded(&tiny(), &[10, 13]).0.to_bytes();
    let zk = two_shards().to_bytes();
    assert_eq!(&nonzk[..8], b"LRUPSHD1");
    assert_eq!(&zk[..8], b"LRUPZKS4");
    assert_eq!(certificate_kind(&nonzk), CertificateKind::Sharded);
    assert_eq!(certificate_kind(&zk), CertificateKind::ZkSharded);
    let to_zk = catch_unwind(|| ZkShardedCertificate::from_bytes(&nonzk).is_err());
    assert!(matches!(to_zk, Ok(true)), "non-ZK bytes must not decode as ZK");
    let to_nonzk = catch_unwind(|| ShardedCertificate::from_bytes(&zk).is_err());
    assert!(matches!(to_nonzk, Ok(true)), "ZK bytes must not decode as non-ZK");
    assert!(lrup_backend_p3::ZkCertificate::from_bytes(&zk).is_err());
    assert!(lrup_backend_p3::Certificate::from_bytes(&zk).is_err());
}

// --- Hiding -------------------------------------------------------------------

fn base(x: Val) -> u64 {
    x.as_canonical_u64()
}

fn ext(x: Challenge) -> [u64; 3] {
    let c: &[Val] = x.as_basis_coefficients_slice();
    [base(c[0]), base(c[1]), base(c[2])]
}

/// Witness- or randomness-dependent values a certificate discloses:
/// commitment roots (main, permutation, quotient, randomization, FRI
/// layers), terminals, and out-of-domain openings of the private rounds
/// (the public preprocessed openings excluded).
#[derive(Default)]
struct Disclosed {
    roots: Vec<[u64; 6]>,
    terminals: Vec<[u64; 3]>,
    opened: Vec<[u64; 3]>,
}

fn disclosed(cert: &ZkShardedCertificate) -> Disclosed {
    let mut out = Disclosed::default();
    out.roots.push(cert.formula.root);
    for shard in &cert.shards {
        let p = &shard.batch_proof;
        let c = &p.commitments;
        let mut caps = vec![&c.main, &c.quotient_chunks];
        caps.extend(c.permutation.as_ref());
        caps.extend(c.random.as_ref());
        caps.extend(p.opening_proof.1.commit_phase_commits.iter());
        for cap in caps {
            out.roots.extend(cap.roots().iter().map(|d| d.map(base)));
        }
        out.terminals.extend(p.lookup_terminals.iter().flatten().map(|t| ext(t.0)));
        for inst in &p.opened_values.instances {
            let v = &inst.base_opened_values;
            let mut ood: Vec<Challenge> = v.trace_local.clone();
            ood.extend(v.trace_next.iter().flatten());
            ood.extend(v.quotient_chunks.iter().flatten());
            ood.extend(v.random.iter().flatten());
            ood.extend(&inst.permutation_local);
            ood.extend(&inst.permutation_next);
            out.opened.extend(ood.into_iter().map(ext));
        }
    }
    out
}

fn assert_disjoint<T: Ord + Clone + std::fmt::Debug>(what: &str, a: &[T], b: &[T]) -> usize {
    assert!(!a.is_empty(), "{what}: nothing to compare");
    let a_set: BTreeSet<_> = a.iter().cloned().collect();
    let shared: Vec<_> = b.iter().filter(|x| a_set.contains(x)).collect();
    assert!(
        shared.is_empty(),
        "{what}: {} of {} values shared, e.g. {:?}",
        shared.len(),
        b.len(),
        shared.first()
    );
    a.len()
}

/// Two sharded ZK certificates of the same refutation and layout share no
/// commitment root, no terminal and no opened value.
#[test]
fn two_certificates_share_nothing() {
    let a = two_shards();
    let b = prove_tiny(3);
    verify(&b).expect("second certificate must verify");
    for s in 0..2 {
        assert_eq!(a.shards[s].batch_proof.degree_bits, b.shards[s].batch_proof.degree_bits);
    }
    let (da, db) = (disclosed(a), disclosed(&b));
    let counts = [
        assert_disjoint("commitment roots", &da.roots, &db.roots),
        assert_disjoint("LogUp terminals", &da.terminals, &db.terminals),
        assert_disjoint("opened values", &da.opened, &db.opened),
    ];
    eprintln!(
        "disjoint: {} roots, {} terminals, {} opened values",
        counts[0], counts[1], counts[2]
    );
}

/// Replay the public cross-shard transcript to `(alpha, beta, gamma)`, then
/// recompute every shard's bus sums from the honest shard traces (what an
/// observer who knew the witness could compute). No published terminal is
/// its bus sum; the differences are `gamma * d_{s,i}` with offsets that
/// cancel over the run but not within any shard.
#[test]
fn terminals_are_not_the_unmasked_bus_sums() {
    let proof = tiny();
    let cert = two_shards();
    // The prover's (private) cut of `two_shards`.
    let specs = shard_specs(9, &[10, 13]);
    let source = TraceSource::new(&proof);
    let config: ZkConfig = make_zk_verifier_config();

    // The verifier's statements, with zero offsets (the bus sums do not
    // read the mask columns).
    let mut statements = Vec::new();
    let mut bindings = Vec::new();
    for (i, (spec, shard)) in specs.iter().zip(&cert.shards).enumerate() {
        let db = &shard.batch_proof.degree_bits;
        let h = |b: usize| 1u64 << (b - 1);
        let n = db.len();
        let caps = ZkCaps { derived: h(db[n - 4]), hint: h(db[n - 3]), conflict: h(db[n - 2]) };
        let trace = source.shard(spec.id_start..=spec.id_end, spec.with_input);
        let zero = vec![Challenge::ZERO; n];
        let (airs, traces, pvs) =
            zk_shard_batch(&clauses(&proof), &specs, i, &caps, ZK_MIN_HEIGHT, &trace, &zero);
        // Shard 0's preprocessed root is the statement com_F.
        let common = if spec.with_input {
            CommonData::from_airs_and_degrees_committed(&config, &airs, db, cert.formula.cap())
        } else {
            ProverData::from_airs_and_degrees(&config, &airs, db).common
        };
        bindings.push(
            shard_binding(&config, &airs, &shard.batch_proof, &pvs, &common)
                .expect("honest shard has a valid shape"),
        );
        statements.push((airs, traces, pvs, common));
    }
    let layout = BusLayout::from_lookups(
        statements.iter().flat_map(|(_, _, _, c)| c.lookups.iter().flat_map(|l| l.iter())),
    );
    let shared = sample_shared_lookup_challenges(&config, &bindings, layout);
    let gamma = shared.gamma.expect("hiding config squeezes gamma");
    assert!(!gamma.is_zero());

    let mut all_d = Challenge::ZERO;
    let mut all_bus = Challenge::ZERO;
    for (s, (airs, traces, pvs, common)) in statements.iter().enumerate() {
        let mut transcript = BatchTranscript::<ZkConfig>::new(config.initialise_challenger());
        let challenges =
            transcript.observe_shared_perm_challenges(&shared, &common.lookups, &BatchLogUp::new(true));
        let t = terminals(cert, s);
        let mut shard_d = Challenge::ZERO;
        let mut shard_bus = Challenge::ZERO;
        for i in 0..airs.len() {
            let lookups = &common.lookups[i];
            let pairs = 2 * lookups.len();
            assert_eq!(challenges[i].len(), pairs + 1);
            assert_eq!(challenges[i][pairs], gamma, "gamma is the shared third challenge");
            let (_, bus) = LogUpGadget::new().generate_permutation::<ZkConfig>(
                &traces[i],
                &BaseAir::<Val>::preprocessed_trace(&airs[i]),
                &pvs[i],
                lookups,
                &challenges[i][..pairs],
            );
            let bus = bus.expect("table has lookups").0;
            assert_ne!(t[i], bus, "shard {s} table {i}: terminal is the unmasked bus sum");
            let d = (t[i] - bus) * gamma.inverse();
            shard_d += d;
            shard_bus += bus;
        }
        assert_ne!(shard_d, Challenge::ZERO, "shard {s}: offsets cancel within the shard");
        assert_ne!(
            t.iter().copied().sum::<Challenge>(),
            shard_bus,
            "shard {s}: the published terminals reveal the shard's bus sum"
        );
        all_d += shard_d;
        all_bus += shard_bus;
    }
    assert_eq!(all_bus, Challenge::ZERO, "honest buses balance over the run");
    assert_eq!(all_d, Challenge::ZERO, "offsets cancel over the run");
}
