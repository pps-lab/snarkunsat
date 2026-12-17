//! Sharded zero-knowledge proving: the two-phase
//! flow of `sharded.rs` under the hiding config, with the LogUp terminal
//! mask spread over all shards and a private formula.
//!
//! **Private shard boundaries.** The certificate
//! carries no `id_end`s. Every shard's first derived id (its base) is a
//! function of the declared table heights (`zk_ids::zk_shard_specs`: T_input's
//! height plus, per earlier shard, its tallest line table), the prover
//! renumbers its derived lines into those ranges (`zk_ids::IdMap`), and where
//! a shard's lines end inside its range is private. The line tables are the
//! `Priv*` AIRs: no public end binding; T_conflict's padding rows look up the
//! MEM tuple `(last line + 1, ·, ·, is_real = 0)`, which only T_derived's
//! padding rows provide, so T_conflict ends no earlier than T_derived (one
//! line later in the final shard, on the terminal ⊥).
//!
//! **Layout (prover-side leakage policy).** The prover cuts the refutation
//! wherever it likes (`lrup_shard::ZkLayout`: by row weight, or every `M`
//! lines) and pads every shard's T_derived / T_hint / T_conflict to the same
//! caps, so a certificate reveals the shard count `K`, the caps and T_input's
//! size bucket: not where the refutation is cut, not its line count, not the
//! clause count. The verifier accepts any heights.
//!
//! **Private formula.** Shard 0 holds T_input (`ZkInputAir`), whose skeleton
//! is the shard's only preprocessed matrix, committed by the prover as the
//! hiding preprocessed round: the root is `com_F`, carried once in the
//! certificate. Shard 0's line tables are anchored by the ANCHOR bus
//! (their public `id_start` is 0, unread); shards ≥ 1 are anchored by their
//! public base and have no preprocessed round. T_range is `ZkRangeAir`
//! (value column in the main trace) in every shard.
//!
//! **Randomness.** One secret 32-byte run seed per prove
//! (`zk_config::fresh_run_seed`, never serialized). Shard `s` proves under
//! `zk_config::shard_zk_config(seed, s)` (salt stream `("SALT", s)`, blinding
//! stream `("BLND", s)`); the terminal-mask offsets of every (shard, table)
//! come from stream `("OFFS", 0)` and sum to zero over all shards
//! (`zk_config::run_terminal_offsets`); the formula seed (the `.fopen`
//! opening) is the first 32 bytes of stream `("FSED", 0)`
//! (`zk_config::formula_seed_of_run`), and `com_F` is committed under
//! `formula_commit_config(formula seed)`. Each phase rebuilds every config
//! from the seed, so the phase-2 main commitment and `com_F` replay phase 1
//! bit for bit (asserted).
//!
//! **Protocol.** Phase 1 commits every shard's main traces (offsets
//! included) and keeps the bindings (shard 0's includes `com_F`);
//! `(alpha, beta, gamma)` are squeezed from all bindings
//! (`sample_shared_lookup_challenges`); phase 2 rebuilds and proves each
//! shard under them. The verifier requires the sum over all shards'
//! terminals to be zero.

use std::cell::Cell;
use std::time::{Duration, Instant};

use p3_batch_stark::{
    BusLayout, ShardBinding, StarkInstance, check_shared_multiplicity_height_bound, commit_main,
    prove_batch_shared, sample_shared_lookup_challenges, shard_binding, verify_batch_shared,
};
use p3_field::PrimeCharacteristicRing;
use p3_lookup::LookupError;
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;

use lrup_air::input_zk::ZkInputAir;
use lrup_core::Proof;
use lrup_shard::{ZkCaps, ZkLayout};
use lrup_trace::{Trace, TraceSource};

use crate::air::ZkProofAir;
use crate::caps::check_cap_sizes;
use crate::config::{Challenge, Val};
use crate::hiding_shape::check_hidden_openings;
use crate::sharded::{
    ShardSpec, ShardedVerifyError, ZkShardCertificate, ZkShardedCertificate, check_logup_size,
    shard_specs,
};
use crate::zk::{
    FormulaCommitment, FormulaOpening, check_formula_statement, check_zk_degree_bits,
    formula_of, validate_zk_inputs, zk_priv_airs, zk_priv_pvs, zk_priv_traces, zk_prover_data,
    zk_verifier_common,
};
use crate::zk_ids::{IdMap, ZkShardSpec, line_table_heights, zk_shard_specs};
use crate::zk_config::{
    RunSeed, ZK_MIN_HEIGHT, ZkConfig, formula_seed_of_run, fresh_run_seed,
    make_zk_verifier_config, run_terminal_offsets, shard_zk_config,
};
use crate::{ProveStats, validate_proof_shape};

/// The sharded-ZK layout of `proof` cut every `lines_per_shard` lines
/// (`lrup_shard::ZkLayout::new`: T_input and caps at least [`ZK_MIN_HEIGHT`],
/// T_input at least `input_cap`). `lrup_shard::plan_zk` cuts by row weight
/// instead.
pub fn zk_layout(proof: &Proof, lines_per_shard: usize, input_cap: Option<usize>) -> ZkLayout {
    ZkLayout::new(
        &lrup_shard::line_rows(proof),
        lrup_shard::input_rows(proof),
        lines_per_shard,
        ZK_MIN_HEIGHT as u64,
        input_cap.map(|c| c as u64),
    )
}

/// The last original line id of every shard of a layout of `proof`: the
/// prover's private cut points (they are not in the certificate).
pub fn zk_layout_id_ends(proof: &Proof, layout: &ZkLayout) -> Vec<u32> {
    layout
        .shards
        .iter()
        .map(|c| proof.lrup_lines[c.end - 1].id)
        .collect()
}

/// Prove a parsed refutation as a sharded ZK certificate in `layout`
/// (normally [`zk_layout`] or `lrup_shard::plan_zk`), with a private
/// formula: the certificate (carrying `com_F`) and the opening of `com_F`.
///
/// As with [`crate::prove_sharded`], each shard's trace is generated from the
/// proof when that shard is committed or proved and dropped right after, so
/// prover memory peaks at one shard (shard 0, which also carries T_input).
pub fn prove_zk_sharded(
    proof: &Proof,
    layout: &ZkLayout,
) -> (ZkShardedCertificate, FormulaOpening, ProveStats) {
    validate_proof_shape(proof);
    validate_zk_inputs(proof);
    let id_ends = zk_layout_id_ends(proof, layout);

    let t0 = Instant::now();
    let source = TraceSource::new(proof);
    let trace_gen = Cell::new(t0.elapsed());

    let clauses: Vec<Vec<i32>> = proof.inputs.iter().map(|c| c.lits.clone()).collect();
    let (cert, opening, total) = prove_zk_sharded_parts(
        &clauses,
        &id_ends,
        &layout.caps,
        layout.input_height as usize,
        |spec| {
            let t = Instant::now();
            let trace = source.shard(spec.id_start..=spec.id_end, spec.with_input);
            trace_gen.set(trace_gen.get() + t.elapsed());
            trace
        },
    );

    let trace_gen = trace_gen.get();
    (
        cert,
        opening,
        ProveStats {
            trace_gen,
            prove: total.saturating_sub(trace_gen),
        },
    )
}

/// Core sharded ZK prover over raw parts (input clause ids `1..=n`): shards
/// ending at the original line ids `id_ends` (private: the certificate holds
/// the lines renumbered into the id ranges the caps reserve, and no
/// `id_end`), every line table committed at exactly its cap in
/// `caps` (powers of two, at least [`ZK_MIN_HEIGHT`]), T_input (shard 0) at
/// `input_height`. `shard_trace` is called twice per shard, once per phase,
/// and must return the same trace both times.
///
/// Draws a fresh secret run seed from OS entropy.
///
/// # Panics
///
/// On a bad layout ([`shard_specs`]), a final shard holding only the
/// terminal line, a cap that is not a power of two at least
/// [`ZK_MIN_HEIGHT`], a shard whose rows exceed the caps, a phase-2
/// recommit that differs from phase 1, or when the cross-shard multiplicity
/// bound or the LogUp size cap fails.
pub fn prove_zk_sharded_parts(
    clauses: &[Vec<i32>],
    id_ends: &[u32],
    caps: &ZkCaps,
    input_height: usize,
    shard_trace: impl Fn(&ShardSpec) -> Trace,
) -> (ZkShardedCertificate, FormulaOpening, Duration) {
    prove_zk_sharded_seeded(
        clauses,
        id_ends,
        caps,
        input_height,
        &fresh_run_seed(),
        shard_trace,
    )
}

/// The three line-table caps, as `zk_traces` takes them.
fn line_heights(caps: &ZkCaps) -> [usize; 3] {
    for (name, cap) in [
        ("T_derived", caps.derived),
        ("T_hint", caps.hint),
        ("T_conflict", caps.conflict),
    ] {
        assert!(
            cap.is_power_of_two() && cap >= ZK_MIN_HEIGHT as u64,
            "{name} cap {cap} must be a power of two of at least {ZK_MIN_HEIGHT} rows"
        );
    }
    [caps.derived as usize, caps.hint as usize, caps.conflict as usize]
}

/// What the verifier derives of the prover's shards `specs` (original line
/// ranges) when every shard commits its line tables at `caps` and shard 0
/// commits T_input at `input_height`: each shard's base
/// ([`zk_shard_specs`]), and the renumbering of the lines into those ranges.
///
/// # Panics
///
/// When the ranges end above `2^ZK_ID_SPACE_BITS`.
pub(crate) fn zk_private_layout(
    specs: &[ShardSpec],
    caps: &ZkCaps,
    input_height: usize,
) -> (Vec<ZkShardSpec>, IdMap) {
    let heights = vec![[caps.derived, caps.hint, caps.conflict]; specs.len()];
    let zk_specs = zk_shard_specs(input_height as u64, &heights)
        .unwrap_or_else(|e| panic!("this layout cannot be proved: {e}"));
    let ids = IdMap::new(specs, &zk_specs);
    (zk_specs, ids)
}

/// One shard's ZK batch: masked AIRs, main traces (offsets in the last three
/// columns of each, line tables at exactly the caps, ids renumbered by
/// `ids`), public values. `spec` is the shard's original line range,
/// `zk_spec` its verifier-side layout; `offsets` are the shard's, one per
/// table in batch order.
pub(crate) fn zk_shard_batch(
    clauses: &[Vec<i32>],
    spec: &ShardSpec,
    zk_spec: &ZkShardSpec,
    ids: &IdMap,
    caps: &ZkCaps,
    input_height: usize,
    trace: &Trace,
    offsets: &[Challenge],
) -> (Vec<ZkProofAir>, Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>) {
    let heights = line_heights(caps);
    let input = spec.with_input.then(|| ZkInputAir {
        clauses: Some(clauses.to_vec()),
        height: input_height,
    });
    let airs = zk_priv_airs(input);
    let traces = zk_priv_traces(
        trace,
        spec.with_input.then_some((clauses, input_height)),
        ids,
        heights,
        offsets,
    );
    // The canonical shape: every line table exactly at its cap.
    let line_tables = &traces[traces.len() - 4..traces.len() - 1];
    for ((t, &cap), name) in line_tables
        .iter()
        .zip(&heights)
        .zip(["T_derived", "T_hint", "T_conflict"])
    {
        assert_eq!(
            t.height(),
            cap,
            "shard {}..={}: {name} needs {} rows, over its cap of {cap}",
            spec.id_start,
            spec.id_end,
            t.height()
        );
    }
    (airs, traces, zk_priv_pvs(zk_spec))
}

fn instances<'a>(
    airs: &'a [ZkProofAir],
    traces: &'a [RowMajorMatrix<Val>],
    pvs: &[Vec<Val>],
) -> Vec<StarkInstance<'a, ZkConfig, ZkProofAir>> {
    airs.iter()
        .zip(traces)
        .zip(pvs)
        .map(|((air, trace), pv)| StarkInstance {
            air,
            trace,
            public_values: pv.clone(),
        })
        .collect()
}

/// [`prove_zk_sharded_parts`] under an explicit run seed. Private: the seed
/// is the whole secret of the run.
fn prove_zk_sharded_seeded(
    clauses: &[Vec<i32>],
    id_ends: &[u32],
    caps: &ZkCaps,
    input_height: usize,
    seed: &RunSeed,
    shard_trace: impl Fn(&ShardSpec) -> Trace,
) -> (ZkShardedCertificate, FormulaOpening, Duration) {
    let id_start = (clauses.len() + 1) as u32;
    let specs = shard_specs(id_start, id_ends);
    let last = specs.last().unwrap();
    assert!(
        last.id_end > last.id_start,
        "the final shard must hold more than the terminal line"
    );
    line_heights(caps);
    let (zk_specs, ids) = zk_private_layout(&specs, caps, input_height);
    let opening = FormulaOpening { seed: formula_seed_of_run(seed) };

    // Terminal-mask offsets for every (shard, table), cancelling only over
    // the whole shard set; fixed for both phases.
    let tables: Vec<usize> = specs.iter().map(|s| if s.with_input { 5 } else { 4 }).collect();
    let mut offsets = run_terminal_offsets(seed, &tables);
    if let Some(s) = crate::test_hooks::perturbed_offsets_shard() {
        offsets[s][0] += Challenge::ONE;
    }

    let batch = |i: usize, spec: &ShardSpec| {
        zk_shard_batch(
            clauses,
            spec,
            &zk_specs[i],
            &ids,
            caps,
            input_height,
            &shard_trace(spec),
            &offsets[i],
        )
    };
    let prover_data = |spec: &ShardSpec, airs: &[ZkProofAir], traces: &[RowMajorMatrix<Val>]| {
        zk_prover_data(airs, traces, spec.with_input.then_some(&opening.seed))
    };

    let t0 = Instant::now();
    let n = specs.len();

    // Phase 1: commit each shard's main traces under its seeded config.
    let mut bindings: Vec<ShardBinding<ZkConfig>> = Vec::with_capacity(n);
    let mut lookups = Vec::with_capacity(n);
    let mut heights: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut formula = None;
    for (i, spec) in specs.iter().enumerate() {
        let t = Instant::now();
        let (airs, traces, pvs) = batch(i, spec);
        let instances = instances(&airs, &traces, &pvs);
        let prover_data = prover_data(spec, &airs, &traces);
        if spec.with_input {
            formula = Some(formula_of(&prover_data, input_height.trailing_zeros()));
        }
        let config = shard_zk_config(seed, i as u32);
        bindings.push(commit_main(&config, &instances, &prover_data));
        // True trace heights (not the ZK extended degree).
        heights.push(traces.iter().map(|t| t.height()).collect());
        lookups.push(prover_data.common.lookups);
        println!(
            "  commit shard {}/{n} ({}..={}) in {:.3?}",
            i + 1,
            spec.id_start,
            spec.id_end,
            t.elapsed()
        );
    }
    let formula = formula.expect("shard 0 holds T_input");

    check_shared_multiplicity_height_bound(
        lookups.iter().zip(&heights).map(|(l, h)| (l.as_slice(), h.as_slice())),
    )
    .expect("LogUp multiplicity height-bound violated across shards");
    check_logup_size(lookups.iter().zip(&heights).map(|(l, h)| (l.as_slice(), h.as_slice())))
        .expect("LogUp size cap violated across shards (LOGUP_ROWS_BITS)");

    let layout = BusLayout::from_lookups(lookups.iter().flatten().flat_map(|l| l.iter()));
    let shared = sample_shared_lookup_challenges(&make_zk_verifier_config(), &bindings, layout);
    assert!(shared.gamma.is_some(), "the hiding PCS squeezes the terminal-mask gamma");

    // Phase 2: rebuild, recommit under the same seed, prove under the
    // shared (alpha, beta, gamma).
    let shards = specs
        .iter()
        .zip(&bindings)
        .enumerate()
        .map(|(i, (spec, binding))| {
            let t = Instant::now();
            let (airs, traces, pvs) = batch(i, spec);
            let instances = instances(&airs, &traces, &pvs);
            let prover_data = prover_data(spec, &airs, &traces);

            let mut shard_seed = *seed;
            if crate::test_hooks::phase2_divergent_shard() == Some(i) {
                shard_seed[0] ^= 1;
            }
            let config = shard_zk_config(&shard_seed, i as u32);
            let batch_proof = prove_batch_shared(&config, &instances, &prover_data, &shared);
            assert!(
                batch_proof.commitments.main == binding.main_commitment,
                "phase-2 recommit of shard ending at {} diverged from its phase-1 commitment",
                spec.id_end
            );
            println!("  prove shard {}/{n} in {:.3?}", i + 1, t.elapsed());
            ZkShardCertificate { batch_proof }
        })
        .collect();

    (ZkShardedCertificate { formula, shards }, opening, t0.elapsed())
}

/// Verify a sharded ZK certificate against the statement `com_F` (no CNF):
/// on success, the formula committed in `com_F` is UNSAT.
///
/// As [`crate::verify_sharded_parts`], under the hiding config: the
/// certificate's `com_F` must equal `fcom`; every shard's statement (masked
/// AIRs; shard 0 with T_input at `fcom`'s height and its preprocessed root
/// `com_F`, never recomputed; shards ≥ 1 without a preprocessed round) is
/// rebuilt; the shared `(alpha, beta, gamma)` are re-derived from all
/// shards' bindings; each shard verifies under them; the terminals of all
/// shards must sum to zero; and the cross-shard multiplicity bound and
/// LogUp size cap hold at the true heights `2^(degree_bits - 1)`.
///
/// Layout: from the declared table heights only ([`zk_shard_specs`]). Shard
/// 0's `id_start` is private (its line tables are anchored by ANCHOR to
/// T_input); shard `s ≥ 1` starts at its base, T_input's height plus the
/// tallest line table of every earlier shard. Any heights are accepted
/// (uniform caps are the prover's leakage policy) as long as the id ranges
/// end at or below `2^ZK_ID_SPACE_BITS`.
pub fn verify_zk_sharded(
    fcom: &FormulaCommitment,
    cert: &ZkShardedCertificate,
) -> Result<Duration, ShardedVerifyError> {
    check_formula_statement(fcom, &cert.formula)?;
    if cert.shards.is_empty() {
        return Err(ShardedVerifyError::Batch(
            p3_uni_stark::InvalidProofShapeError::InstanceCountMismatch.into(),
        ));
    }
    let config = make_zk_verifier_config();
    let t0 = Instant::now();

    for shard in &cert.shards {
        check_cap_sizes(&shard.batch_proof.commitments, &shard.batch_proof.opening_proof.1)?;
    }

    // The statement AIRs (shard 0 with T_input at `fcom`'s height) and the
    // declared heights, validated before any id arithmetic.
    let mut airs_of = Vec::with_capacity(cert.shards.len());
    let mut line_heights = Vec::with_capacity(cert.shards.len());
    for (i, shard) in cert.shards.iter().enumerate() {
        let with_input = i == 0;
        let input = ZkInputAir { clauses: None, height: fcom.height() };
        let airs = zk_priv_airs(with_input.then_some(input));
        check_zk_degree_bits(&airs, &shard.batch_proof.degree_bits)?;
        line_heights.push(line_table_heights(with_input, &shard.batch_proof.degree_bits));
        airs_of.push(airs);
    }
    // Shard 0's id_start is private: 0, never read. Shard s >= 1 starts at
    // its base.
    let specs = zk_shard_specs(fcom.height() as u64, &line_heights)?;

    let mut statements = Vec::with_capacity(specs.len());
    let mut bindings = Vec::with_capacity(specs.len());
    for ((spec, airs), shard) in specs.iter().zip(airs_of).zip(&cert.shards) {
        let pvs = zk_priv_pvs(spec);
        let degree_bits = &shard.batch_proof.degree_bits;

        let common = zk_verifier_common(&airs, degree_bits, spec.with_input.then_some(fcom));
        check_hidden_openings(&airs, &common, &shard.batch_proof.opening_proof.0)?;
        bindings.push(shard_binding(&config, &airs, &shard.batch_proof, &pvs, &common)?);
        statements.push((airs, pvs, common));
    }

    // ZK degree bits are extended degrees: the trace heights are half.
    let heights: Vec<Vec<usize>> = cert
        .shards
        .iter()
        .map(|s| s.batch_proof.degree_bits.iter().map(|&b| 1 << (b - 1)).collect())
        .collect();
    check_shared_multiplicity_height_bound(
        statements
            .iter()
            .zip(&heights)
            .map(|((_, _, common), h)| (common.lookups.as_slice(), h.as_slice())),
    )?;
    check_logup_size(
        statements
            .iter()
            .zip(&heights)
            .map(|((_, _, common), h)| (common.lookups.as_slice(), h.as_slice())),
    )?;

    let layout = BusLayout::from_lookups(
        statements
            .iter()
            .flat_map(|(_, _, common)| common.lookups.iter().flat_map(|l| l.iter())),
    );
    let shared = sample_shared_lookup_challenges(&config, &bindings, layout);

    let mut terminal_sum = Challenge::ZERO;
    for ((airs, pvs, common), shard) in statements.iter().zip(&cert.shards) {
        terminal_sum +=
            verify_batch_shared(&config, airs, &shard.batch_proof, pvs, common, &shared)?;
    }
    if terminal_sum != Challenge::ZERO {
        return Err(LookupError::TerminalSumNonZero.into());
    }
    Ok(t0.elapsed())
}
