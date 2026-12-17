//! The streaming prover, its memory budget and checkpoints, end to end on
//! hole7. Run in release with one test thread: each proving test holds a full pipeline, and the
//! `--zk` one peaks near 8 GiB.
//!
//! ```text
//! cargo test --release --locked --test pipeline -- --test-threads=1 --nocapture
//! ```

use std::collections::HashSet;
use std::ops::ControlFlow;
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::sync::OnceLock;

use lrup_backend_p3::binding_tree::split_point;
use lrup_backend_p3::{ShardedCertificate, shard_specs};
use lrup_core::Proof;
use lrup_recursion::formula::private_formula_root;
use lrup_recursion::{FormulaMode, OutputMode};
use lrup_recursion::budget::{
    self, BudgetError, PlanReport, Sizing, Stage, StageModel, current_rss,
};
use lrup_recursion::config::{D3Config, FriParams};
use lrup_recursion::fixtures::{Hole7, hole7_input};
use lrup_recursion::keys::{KeyTower, Retain, formula_input_degree_bits};
use lrup_recursion::node::RootOutputs;
use lrup_recursion::outer_zk::OuterZkConfig;
use lrup_recursion::pipeline::{
    self, MiMalloc, OutputProof, PipelineError, PipelineOutput, ProveOptions, ShardCaps, StageKind,
    StageReport, pending_shape, shard_statement_for,
};
use lrup_recursion::statement::shard_statements;
use lrup_shard::fmt_bytes;
use p3_field::PrimeCharacteristicRing;

#[global_allocator]
static GLOBAL: MiMalloc = MiMalloc;

const GIB: u64 = 1 << 30;

fn hole7() -> &'static Proof {
    static PROOF: OnceLock<Proof> = OnceLock::new();
    PROOF.get_or_init(|| {
        let text =
            std::fs::read_to_string(lrup_recursion::fixtures::dir().join("hole7.lrup")).unwrap();
        lrup_core::parse_lrup(&text)
    })
}

/// Caps that cut hole7 into 3 shards, and into 5 (the K5 fixture's).
const CAPS_K3: (u32, u32, u32) = (15, 18, 14);
const CAPS_K5: (u32, u32, u32) = (14, 17, 13);

fn caps((d, h, c): (u32, u32, u32)) -> ShardCaps {
    ShardCaps::from_log2(d, h, c)
}

fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("pipeline-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

/// The native root statement of hole7 under `k` shards: the formula root, `n`, `K`.
fn expected_root(k: usize, header_formula_root: [lrup_recursion::config::F; 6]) -> RootOutputs {
    let input = hole7_input(hole7().lrup_lines.last().unwrap().id).unwrap();
    RootOutputs {
        formula_root: header_formula_root,
        n: input.clauses.len() as u32,
        num_shards: k as u32,
    }
}

/// The formula root as the outer verifier recomputes it from the CNF: shard 0's preprocessed
/// commitment (T_input at the formula's height, T_range).
fn formula_root() -> [lrup_recursion::config::F; 6] {
    let cert = sharded(Hole7::K2);
    let input = hole7_input(cert.shards.last().unwrap().id_end).unwrap();
    let st = shard_statements(&input, &cert).unwrap();
    let common = st[0].common(&cert.shards[0].batch_proof.degree_bits);
    common.preprocessed.unwrap().commitment.roots()[0]
}

fn sharded(f: Hole7) -> ShardedCertificate {
    f.load().unwrap().into_sharded().unwrap()
}

/// Verify `out` as the outer verifier would: a SNARK with keys from the header and
/// the CNF; a `--zk` output with keys from its ZK header alone (private formula mode), and its
/// commitment opened against the formula.
fn verify_output(out: &PipelineOutput) {
    let input = hole7_input(hole7().lrup_lines.last().unwrap().id).unwrap();
    let layer = D3Config::recursion_layer(FriParams::recursion_from_env()).unwrap();
    match &out.proof {
        OutputProof::Snark(proof) => {
            assert_eq!(out.mode, OutputMode::Snark);
            assert!(out.zk.is_none());
            assert_eq!(
                out.statement,
                expected_root(out.header.num_shards, formula_root())
            );
            let tower = KeyTower::derive(
                &out.header,
                formula_input_degree_bits(&input),
                &layer,
                Retain::KeysOnly,
            )
            .unwrap();
            tower
                .root_key()
                .verifier()
                .verify(proof, &out.statement.to_statement())
                .expect("the root proof verifies against the derived root key");
            let mut wrong = out.statement.clone();
            wrong.n += 1;
            assert!(
                tower
                    .root_key()
                    .verifier()
                    .verify(proof, &wrong.to_statement())
                    .is_err()
            );
        }
        OutputProof::Zk(proof) => {
            assert_eq!(out.mode, OutputMode::Zk);
            let zk = out.zk.as_ref().expect("a --zk output carries its ZK parts");
            assert_eq!(zk.header.tower, out.header);
            // The root's (secret) statement: the private formula root at the header's T_input
            // height, `n`, `K`.
            let s0 = out.header.shard0;
            let root = private_formula_root(
                &input.clauses,
                zk.header.input_degree_bits,
                [s0.derived, s0.hint, s0.conflict],
            )
            .unwrap();
            assert_eq!(out.statement, expected_root(out.header.num_shards, root));
            assert_ne!(root, formula_root(), "the private root is not the public one");
            // The public statement is the commitment to it under the opening, and `K`.
            assert_eq!(zk.opening.n, out.statement.n);
            assert_eq!(
                zk.statement.formula_commitment,
                zk.opening.commitment(&out.statement.formula_root)
            );
            assert_eq!(zk.statement.num_shards, out.statement.num_shards);
            let tower = KeyTower::derive_in(
                FormulaMode::Private,
                &zk.header.tower,
                zk.header.input_degree_bits,
                &layer,
                Retain::KeysOnly,
            )
            .unwrap();
            let verifier = tower.wrap_verifier(&OuterZkConfig::PRODUCTION).unwrap();
            verifier
                .verify(proof, &zk.statement)
                .expect("the wrap verifies against the wrap key derived from the ZK header");
            let mut wrong = zk.statement.clone();
            wrong.num_shards += 1;
            assert!(verifier.verify(proof, &wrong).is_err());
            let mut wrong = zk.statement.clone();
            wrong.formula_commitment[0] += lrup_recursion::config::F::ONE;
            assert!(verifier.verify(proof, &wrong).is_err());
        }
    }
}

/// Every stage report, and the plan.
#[derive(Default)]
struct Log {
    plan: Option<PlanReport>,
    stages: Vec<StageReport>,
}

fn run(
    opts: &ProveOptions,
    log: &mut Log,
    mut stop: impl FnMut(&StageReport) -> bool,
) -> Result<PipelineOutput, PipelineError> {
    pipeline::prove_with_progress(
        hole7(),
        opts,
        &mut |p| {
            eprintln!("{p}");
            log.plan = Some(p.clone());
        },
        &mut |r| {
            eprintln!(
                "  {:?} in {:.2?}{}",
                r.stage,
                r.elapsed,
                r.peak_rss
                    .map(|p| format!(" | peak {}", fmt_bytes(p)))
                    .unwrap_or_default()
            );
            log.stages.push(*r);
            if stop(r) {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        },
    )
}

// ---------------------------------------------------------------------------------------------
// No proving

/// The pipeline's per-shard statement equals `statement::shard_statements` on the K5 fixture.
#[test]
fn shard_statement_parity() {
    let cert = sharded(Hole7::K5);
    let input = hole7_input(cert.shards.last().unwrap().id_end).unwrap();
    let expected = shard_statements(&input, &cert).unwrap();
    let specs = shard_specs(input.id_start, &cert.id_ends()).unwrap();
    for (i, spec) in specs.into_iter().enumerate() {
        let got = shard_statement_for(hole7(), spec);
        assert_eq!(got.spec, expected[i].spec);
        assert_eq!(got.public_values, expected[i].public_values);
        assert_eq!(got.airs.len(), expected[i].airs.len());
        let bits = &cert.shards[i].batch_proof.degree_bits;
        assert_eq!(
            got.common(bits).preprocessed.unwrap().commitment,
            expected[i].common(bits).preprocessed.unwrap().commitment
        );
    }
}

/// The RFC 6962 tree's nodes over `start..start + len`.
fn rfc_nodes(start: usize, len: usize, out: &mut HashSet<(usize, usize)>) {
    out.insert((start, len));
    if len > 1 {
        let k = split_point(len);
        rfc_nodes(start, k, out);
        rfc_nodes(start + k, len - k, out);
    }
}

/// The binary counter merges only RFC 6962 nodes, holds at most `⌊log2 K⌋ + 1` subtrees, and its
/// final merges from the top end at the whole tree.
#[test]
fn binary_counter_follows_rfc6962() {
    for k in 1..=70usize {
        let mut nodes = HashSet::new();
        rfc_nodes(0, k, &mut nodes);
        for next in 0..=k {
            let stack = pending_shape(next, k);
            assert!(stack.len() < budget::max_pending(k), "K {k} next {next}");
            let mut at = 0;
            for &(s, l) in &stack {
                assert_eq!(s, at, "contiguous");
                assert!(
                    nodes.contains(&(s, l)),
                    "K {k}: ({s}, {l}) is not an RFC 6962 node"
                );
                at += l;
            }
            assert_eq!(at, next);
        }
        // Final merges from the top.
        let mut stack = pending_shape(k, k);
        while stack.len() > 1 {
            let (rs, rl) = stack.pop().unwrap();
            let (ls, ll) = stack.pop().unwrap();
            assert_eq!(rs, ls + ll);
            assert_eq!(
                split_point(ll + rl),
                ll,
                "K {k}: final merge ({ls}, {ll}) + ({rs}, {rl})"
            );
            assert!(nodes.contains(&(ls, ll + rl)));
            stack.push((ls, ll + rl));
        }
        assert_eq!(stack, [(0, k)]);
    }
}

/// The caps used below cut hole7 as the tests expect.
#[test]
fn test_caps_cut_hole7() {
    for (c, k) in [(CAPS_K3, 3), (CAPS_K5, 5)] {
        let p = lrup_shard::plan_caps(hole7(), &caps(c)).unwrap();
        assert_eq!(p.shards.len(), k, "caps {c:?}");
    }
}

/// The plan refuses a budget below the leaf, node or wrap minimum, naming it, even when
/// the shard prover alone fits; the report's stage peaks are sane.
#[test]
fn budget_refuses_below_minima_and_reports_stages() {
    let resident = 64 << 20;
    let sizing = |budget: u64| Sizing {
        budget: Some(budget),
        caps: None,
    };
    // A generous budget: one shard, every stage reported, all under the budget.
    for mode in [OutputMode::Snark, OutputMode::Zk] {
        let p = budget::plan(hole7(), &sizing(32 * GIB), mode, resident).unwrap();
        eprintln!("{p}");
        assert_eq!(p.num_shards(), 1);
        assert!(p.per_worker_peak <= 32 * GIB);
        let stages: Vec<Stage> = p.stages.iter().map(|s| s.stage).collect();
        assert!(stages.contains(&Stage::Leaf) && stages.contains(&Stage::Node));
        assert_eq!(stages.contains(&Stage::Wrap), mode.is_zk());
        assert!(!stages.contains(&Stage::ShardMiddle));
        for s in &p.stages {
            assert!(s.held >= resident && s.working > 0, "{s:?}");
        }
        assert_eq!(p.per_worker_peak, p.peak_stage().total());
        if mode.is_zk() {
            assert_eq!(p.peak_stage().stage, Stage::Wrap);
        }
    }

    // Below the node minimum (the shard prover alone would fit at the smallest caps).
    let m = StageModel::MEASURED;
    let shard_floor = lrup_backend_p3::cost_model().capped_shard_bytes(
        &ShardCaps::from_log2(13, 16, 12),
        Some(lrup_shard::input_rows(hole7())),
    );
    let node_floor = resident + m.node;
    assert!(shard_floor + resident < node_floor);
    let e = budget::plan(
        hole7(),
        &sizing(node_floor - 1),
        OutputMode::Snark,
        resident,
    )
    .unwrap_err();
    eprintln!("{e}");
    let BudgetError::BelowStageMinimum { stage, minimum, .. } = e else {
        panic!("{e:?}");
    };
    assert_eq!(stage, Stage::Node);
    assert!(minimum > node_floor);
    assert!(e.to_string().contains(&fmt_bytes(minimum)));
    // At the minimum the SNARK plan exists (shards cut to fit).
    let p = budget::plan(hole7(), &sizing(minimum), OutputMode::Snark, resident);
    // The shard prover's floor may sit above the recursion minimum: then it is that error.
    match p {
        Ok(p) => assert!(p.per_worker_peak <= minimum),
        Err(BudgetError::ShardOverBudget { minimum: m2, .. }) => assert!(m2 > minimum),
        Err(e) => panic!("{e}"),
    }

    // `--zk`: a budget the SNARK accepts but below the wrap.
    let snark = budget::plan(hole7(), &sizing(6 * GIB), OutputMode::Snark, resident).unwrap();
    assert!(snark.per_worker_peak <= 6 * GIB);
    let e = budget::plan(hole7(), &sizing(6 * GIB), OutputMode::Zk, resident).unwrap_err();
    eprintln!("{e}");
    assert!(matches!(
        e,
        BudgetError::BelowStageMinimum {
            stage: Stage::Wrap,
            ..
        }
    ));

    // A tight budget forces several shards, every shard stage within it.
    let p = budget::plan(
        hole7(),
        &sizing(snark.stage_minimum.1 + GIB / 2),
        OutputMode::Snark,
        resident,
    );
    if let Ok(p) = p {
        eprintln!("{p}");
        assert!(p.per_worker_peak <= snark.stage_minimum.1 + GIB / 2);
    }

    // Explicit caps over a budget are refused with the plan's peak; without a budget, reported.
    let explicit = Sizing {
        budget: None,
        caps: Some(caps(CAPS_K5)),
    };
    let p = budget::plan(hole7(), &explicit, OutputMode::Snark, resident).unwrap();
    assert_eq!(p.num_shards(), 5);
    // Workers: one worker is the per-worker peak; W workers need more, but at most W times it.
    assert_eq!(p.total_peak(1), p.per_worker_peak);
    for w in 2..=8u64 {
        let total = p.total_peak(w as usize);
        assert!(total > p.total_peak(w as usize - 1), "W {w}");
        assert!(total <= w * p.per_worker_peak, "W {w}");
    }
    let e = budget::plan(
        hole7(),
        &Sizing {
            budget: Some(p.per_worker_peak - 1),
            caps: Some(caps(CAPS_K5)),
        },
        OutputMode::Snark,
        resident,
    )
    .unwrap_err();
    assert!(matches!(e, BudgetError::PlanOverBudget { .. }), "{e:?}");
    assert!(matches!(
        budget::plan(
            hole7(),
            &Sizing {
                budget: None,
                caps: None
            },
            OutputMode::Snark,
            resident
        ),
        Err(BudgetError::NoSizing)
    ));
}

// ---------------------------------------------------------------------------------------------
// Proving

/// Print each measured stage against the plan's prediction, and assert the run's peak stays
/// within the predicted per-worker peak.
fn compare_with_plan(log: &Log) {
    let plan = log.plan.as_ref().unwrap();
    let predicted = |s: Stage| plan.stages.iter().find(|p| p.stage == s).copied();
    let mut worst = 0u64;
    eprintln!(
        "{:<18} {:>11} {:>11} {:>11} {:>11} {:>11}",
        "stage", "rss before", "peak", "working", "pred. work", "pred. peak"
    );
    for r in &log.stages {
        let (Some(before), Some(peak)) = (r.rss_before, r.peak_rss) else {
            continue;
        };
        worst = worst.max(peak);
        let stage = match r.stage {
            StageKind::PhaseA { .. } => Some(Stage::PhaseA),
            StageKind::Tower { .. } => Some(Stage::Tower),
            StageKind::Shard { index: 0 } => Some(Stage::Shard0),
            StageKind::Shard { .. } => Some(Stage::ShardMiddle),
            StageKind::Leaf { .. } => Some(Stage::Leaf),
            StageKind::Node { .. } | StageKind::Root => Some(Stage::Node),
            StageKind::Wrap => Some(Stage::Wrap),
            _ => None,
        };
        let p = stage.and_then(predicted);
        eprintln!(
            "{:<18} {:>11} {:>11} {:>11} {:>11} {:>11}",
            format!("{:?}", r.stage)
                .chars()
                .take(18)
                .collect::<String>(),
            fmt_bytes(before),
            fmt_bytes(peak),
            fmt_bytes(peak.saturating_sub(before)),
            p.map(|p| fmt_bytes(p.working)).unwrap_or_default(),
            p.map(|p| fmt_bytes(p.total())).unwrap_or_default(),
        );
    }
    eprintln!(
        "run peak {} | predicted per-worker peak {}",
        fmt_bytes(worst),
        fmt_bytes(plan.per_worker_peak)
    );
    assert!(
        worst <= plan.per_worker_peak,
        "measured peak {} above the plan's {}",
        fmt_bytes(worst),
        fmt_bytes(plan.per_worker_peak)
    );
}

/// hole7 cut into 5 shards (odd K; nodes N(L0,LM), N(LM,LM), N(N,N) and a root over
/// (4, 1)), SNARK mode: the root statement is the native one and verifies against the root key
/// a verifier derives from the header and the CNF. Peak RSS per stage is compared with the budget model.
#[test]
fn k5_snark_end_to_end() {
    let mut opts = ProveOptions::with_caps(OutputMode::Snark, caps(CAPS_K5));
    opts.measure_rss = true;
    let mut log = Log::default();
    let out = run(&opts, &mut log, |_| false).unwrap();
    assert_eq!(out.header.num_shards, 5);
    let nodes: Vec<(usize, usize)> = log
        .stages
        .iter()
        .filter_map(|r| match r.stage {
            StageKind::Node { start, len } => Some((start, len)),
            _ => None,
        })
        .collect();
    assert_eq!(nodes, [(0, 2), (2, 2), (0, 4)]);
    assert_eq!(
        log.stages
            .iter()
            .filter(|r| r.stage == StageKind::Root)
            .count(),
        1
    );
    verify_output(&out);
    compare_with_plan(&log);
}

/// With a budget: a generous budget cuts hole7 as one shard (`K = 1`: a root over the one
/// leaf), and the run stays within the budget.
#[test]
fn k1_budget_snark_end_to_end() {
    let mut opts = ProveOptions::with_budget(OutputMode::Snark, 8 * GIB);
    opts.measure_rss = true;
    let mut log = Log::default();
    let out = run(&opts, &mut log, |_| false).unwrap();
    assert_eq!(out.header.num_shards, 1);
    assert!(out.header.middle.is_none());
    assert!(
        log.stages
            .iter()
            .all(|r| !matches!(r.stage, StageKind::Node { .. }))
    );
    verify_output(&out);
    compare_with_plan(&log);
    let peak = log.stages.iter().filter_map(|r| r.peak_rss).max().unwrap();
    assert!(peak <= 8 * GIB);
}

/// Checkpoints: a K = 3 run interrupted after two leaves resumes to the same root statement; tampered,
/// swapped or foreign checkpoints are refused; the files are 0600 and removed on success.
#[test]
fn k3_checkpoint_resume_and_tamper() {
    let dir = scratch("k3-checkpoint");
    let mut opts = ProveOptions::with_caps(OutputMode::Snark, caps(CAPS_K3));
    opts.checkpoint = Some(dir.clone());

    // Interrupted after leaf 1: the stack holds the merged (0, 2).
    let mut log = Log::default();
    let e = run(&opts, &mut log, |r| r.stage == StageKind::Leaf { index: 1 })
        .err()
        .expect("interrupted");
    assert!(
        matches!(e, PipelineError::Interrupted { next_shard: 2 }),
        "{e}"
    );
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    assert_eq!(names, ["phase-a.bin", "state.bin", "subtree-0-2.bin"]);
    assert_eq!(
        std::fs::metadata(&dir).unwrap().permissions().mode() & 0o777,
        0o700
    );
    for n in &names {
        let mode = std::fs::metadata(dir.join(n)).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600, "{n}");
    }
    let pristine = scratch("k3-pristine");
    copy_dir(&dir, &pristine);

    // Another mode (or refutation, parameters, caps) is refused, the files untouched.
    let mut other = opts.clone();
    other.mode = OutputMode::Zk;
    let e = run(&other, &mut Log::default(), |_| false).err().unwrap();
    eprintln!("other mode: {e}");
    assert!(matches!(
        e,
        PipelineError::Checkpoint(lrup_recursion::checkpoint::CheckpointError::OtherRun(_))
    ));
    let mut other = opts.clone();
    other.caps = Some(caps(CAPS_K5));
    assert!(run(&other, &mut Log::default(), |_| false).is_err());

    // A subtree proof with one byte changed: refused (it no longer decodes, or no longer
    // verifies against its tower key).
    let file = dir.join("subtree-0-2.bin");
    let mut bytes = std::fs::read(&file).unwrap();
    let at = bytes.len() / 2;
    bytes[at] ^= 0x10;
    std::fs::write(&file, &bytes).unwrap();
    let e = run(&opts, &mut Log::default(), |_| false).err().unwrap();
    eprintln!("flipped byte: {e}");
    assert!(matches!(e, PipelineError::Checkpoint(_)), "{e}");

    // A subtree file moved to another place in the stack.
    copy_dir(&pristine, &dir);
    std::fs::rename(dir.join("subtree-0-2.bin"), dir.join("subtree-0-1.bin")).unwrap();
    let e = run(&opts, &mut Log::default(), |_| false).err().unwrap();
    eprintln!("renamed subtree: {e}");
    assert!(matches!(e, PipelineError::Checkpoint(_)), "{e}");

    // A manifest claiming another stack shape.
    copy_dir(&pristine, &dir);
    let e = {
        let mut bytes = std::fs::read(dir.join("state.bin")).unwrap();
        // `next_shard` (u64 after the 8-byte magic, the 4-byte version and the 32-byte digest).
        let at = 8 + 4 + 32;
        bytes[at] = 1;
        std::fs::write(dir.join("state.bin"), &bytes).unwrap();
        run(&opts, &mut Log::default(), |_| false).err().unwrap()
    };
    eprintln!("bad manifest: {e}");
    assert!(matches!(e, PipelineError::Checkpoint(_)), "{e}");

    // Phase A with a changed binding digest.
    copy_dir(&pristine, &dir);
    let e = {
        let file = dir.join("phase-a.bin");
        let mut bytes = std::fs::read(&file).unwrap();
        let n = bytes.len();
        bytes[n - 60] ^= 1;
        std::fs::write(&file, &bytes).unwrap();
        run(&opts, &mut Log::default(), |_| false).err().unwrap()
    };
    eprintln!("bad phase A: {e}");
    assert!(matches!(e, PipelineError::Checkpoint(_)), "{e}");

    // The pristine checkpoint resumes: no Phase A, two leaves restored, one more leaf.
    copy_dir(&pristine, &dir);
    let mut log = Log::default();
    let out = run(&opts, &mut log, |_| false).unwrap();
    assert!(
        log.stages
            .iter()
            .all(|r| !matches!(r.stage, StageKind::PhaseA { .. }))
    );
    assert!(log.stages.iter().any(|r| r.stage
        == StageKind::Resumed {
            next_shard: 2,
            pending: 1
        }));
    let leaves: Vec<usize> = log
        .stages
        .iter()
        .filter_map(|r| match r.stage {
            StageKind::Leaf { index } => Some(index),
            _ => None,
        })
        .collect();
    assert_eq!(leaves, [2]);
    assert_eq!(out.header.num_shards, 3);
    verify_output(&out);
    // Removed on success.
    assert!(std::fs::read_dir(&dir).unwrap().next().is_none());
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&pristine).unwrap();
}

fn copy_dir(from: &PathBuf, to: &PathBuf) {
    let _ = std::fs::remove_dir_all(to);
    std::fs::create_dir_all(to).unwrap();
    std::fs::set_permissions(to, std::fs::Permissions::from_mode(0o700)).unwrap();
    for e in std::fs::read_dir(from).unwrap() {
        let e = e.unwrap();
        let dest = to.join(e.file_name());
        std::fs::copy(e.path(), &dest).unwrap();
        std::fs::set_permissions(&dest, std::fs::Permissions::from_mode(0o600)).unwrap();
    }
}

fn stage_order(log: &Log) -> (Vec<usize>, Vec<(usize, usize)>) {
    let leaves = log
        .stages
        .iter()
        .filter_map(|r| match r.stage {
            StageKind::Leaf { index } => Some(index),
            _ => None,
        })
        .collect();
    let nodes = log
        .stages
        .iter()
        .filter_map(|r| match r.stage {
            StageKind::Node { start, len } => Some((start, len)),
            _ => None,
        })
        .collect();
    (leaves, nodes)
}

/// K = 3 SNARK with workers. Two workers interrupted after leaf 1, resumed with three,
/// give the header and statement one worker gives without interruption, and the proof
/// verifies; leaves and merges are reported in shard order. (Proof bytes differ between any two
/// runs: PoW grinding keeps the first witness any thread finds.)
#[test]
fn k3_workers_interrupt_resume_match_one_worker() {
    let one = ProveOptions::with_caps(OutputMode::Snark, caps(CAPS_K3));
    let mut log = Log::default();
    let expected = run(&one, &mut log, |_| false).unwrap();
    let (leaves, nodes) = stage_order(&log);
    assert_eq!((leaves, nodes), (vec![0, 1, 2], vec![(0, 2)]));

    let dir = scratch("k3-workers");
    let mut two = one.clone();
    two.workers = 2;
    two.checkpoint = Some(dir.clone());
    two.measure_rss = true;
    let mut log = Log::default();
    let e = run(&two, &mut log, |r| r.stage == StageKind::Leaf { index: 1 })
        .err()
        .expect("interrupted");
    assert!(
        matches!(e, PipelineError::Interrupted { next_shard: 2 }),
        "{e}"
    );
    assert_eq!(stage_order(&log), (vec![0, 1], vec![(0, 2)]));
    // VmHWM is process-wide: no per-stage RSS with several workers.
    assert!(log.stages.iter().all(|r| r.peak_rss.is_none()));

    let mut three = two.clone();
    three.workers = 3;
    let mut log = Log::default();
    let out = run(&three, &mut log, |_| false).unwrap();
    assert_eq!(stage_order(&log), (vec![2], vec![]));
    verify_output(&out);
    assert_eq!(out.header, expected.header);
    assert_eq!(out.statement, expected.statement);
    assert!(std::fs::read_dir(&dir).unwrap().next().is_none());
    std::fs::remove_dir_all(&dir).unwrap();
}

/// K = 5 SNARK with three workers: the merges are the sequential run's, the output
/// verifies, and the whole process stays within the plan's predicted total for three workers.
#[test]
fn k5_workers_snark_within_total_peak() {
    let mut opts = ProveOptions::with_caps(OutputMode::Snark, caps(CAPS_K5));
    opts.workers = 3;
    pipeline::release_memory();
    budget::reset_peak_rss();
    let mut log = Log::default();
    let out = run(&opts, &mut log, |_| false).unwrap();
    let peak = budget::peak_rss();
    assert_eq!(out.header.num_shards, 5);
    assert_eq!(
        stage_order(&log),
        (vec![0, 1, 2, 3, 4], vec![(0, 2), (2, 2), (0, 4)])
    );
    verify_output(&out);
    let plan = log.plan.as_ref().unwrap();
    eprintln!("{}", pipeline::workers_line(plan, 3));
    eprintln!("measured process peak {}", fmt_bytes(peak));
    assert!(
        peak <= plan.total_peak(3),
        "measured peak {} above the plan's total {} for 3 workers",
        fmt_bytes(peak),
        fmt_bytes(plan.total_peak(3))
    );
}

/// `--zk` with two workers: K = 3, the wrap verifies.
#[test]
fn k3_zk_workers() {
    let free = free_gib();
    assert!(free >= 15, "{free} GiB available; the wrap needs ~8 GiB");
    let mut opts = ProveOptions::with_caps(OutputMode::Zk, caps(CAPS_K3));
    opts.workers = 2;
    let out = run(&opts, &mut Log::default(), |_| false).unwrap();
    assert_eq!(out.header.num_shards, 3);
    assert!(matches!(out.proof, OutputProof::Zk(_)));
    verify_output(&out);
}

/// `--zk`: K = 3, the wrap verifies against the wrap key a verifier derives from the header.
#[test]
fn k3_zk_end_to_end() {
    let free = free_gib();
    assert!(free >= 15, "{free} GiB available; the wrap needs ~8 GiB");
    let mut opts = ProveOptions::with_caps(OutputMode::Zk, caps(CAPS_K3));
    opts.measure_rss = true;
    let mut log = Log::default();
    let out = run(&opts, &mut log, |_| false).unwrap();
    assert_eq!(out.header.num_shards, 3);
    assert!(matches!(out.proof, OutputProof::Zk(_)));
    verify_output(&out);
    compare_with_plan(&log);
    eprintln!("rss at end {}", fmt_bytes(current_rss()));
}

fn free_gib() -> u64 {
    std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|s| {
            let l = s
                .lines()
                .find(|l| l.starts_with("MemAvailable:"))?
                .to_owned();
            l.split_whitespace().nth(1)?.parse::<u64>().ok()
        })
        .map_or(u64::MAX, |kib| kib >> 20)
}
