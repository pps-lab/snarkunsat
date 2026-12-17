use std::env;
use std::fs;
use std::process;

use lrup_backend_p3::{
    Certificate, CertificateKind, FormulaCommitment, FormulaOpening, ShardedCertificate,
    ZK_MIN_HEIGHT, ZkCertificate, ZkShardedCertificate,
};
use lrup_core::Proof;
use lrup_shard::{CostModel, LineRows, Plan, ZkLayout};

const USAGE: &str = "\
Usage:
  zk-starkunsat --prove [--zk [--input-cap <rows>]] [--mem-budget <size> | --shard-ends <id,...> | --shard-lines <M>] <proof.lrup> -o <certificate>
  zk-starkunsat --verify <formula.cnf> <certificate>
  zk-starkunsat --verify --zk <certificate.fcom> <certificate>
  zk-starkunsat --check-formula <formula.cnf> <certificate.fopen> <certificate.fcom>
  zk-starkunsat --plan [--zk [--input-cap <rows>]] <proof.lrup> [--mem-budget <size> | --shard-lines <M>]

Modes:
  --prove   Run the STARK prover on an LRUP unsatisfiability proof and
            write the certificate to the -o output file.
  --verify  Check a STARK certificate (monolithic or sharded, detected
            from the file) against the original DIMACS CNF formula; with
            --zk, against the formula commitment (.fcom) instead: the formula
            is private, and the verdict is that the formula committed in
            the .fcom is UNSAT.
  --check-formula
            Recompute the formula commitment from a CNF and the secret
            opening (.fopen) and report whether it matches the .fcom: how a
            designated verifier learns which formula a ZK certificate is
            about. The CNF must list the proof's input clauses in order.
  --plan    Dry run of the shard planner: split the proof into shards whose
            predicted prover peak fits the memory budget, and print the plan.

Options:
  --zk      Use the zero-knowledge configuration: the certificate hides the
            refutation (derived clauses, hints, propagation trace) and the
            formula itself (literals, variable and clause counts). Public: the
            padded size bucket of T_input and, for a sharded certificate, the
            shard count and the padded table heights (not where the shards
            are cut, nor the line count); for a monolithic one, id_end.
            --prove --zk -o C writes C, the formula commitment C.fcom
            (the public statement) and its opening C.fopen (SECRET: with the
            CNF it identifies the formula; give it only to a designated
            verifier). Input clause ids must be 1..n and no literal may be 0.
            A certificate must be verified in the same mode it
            was proved in: --verify --zk refuses a non-ZK sharded
            certificate, --verify without --zk refuses a ZK sharded one.
  --input-cap <rows>
            With --zk: commit T_input at least this many rows (a power of
            two, e.g. 65536 or 2^16), so the certificate reveals only that
            bucket of the formula size. Refused if the formula does not fit
            (its literals plus one pad row).
  --mem-budget <size>
            Peak-memory budget for the prover, e.g. 8G or 512M (binary
            units). With --prove: split the proof into shards that fit the
            budget and write a sharded certificate; with --zk, shards cut
            by row weight (each filled until a table reaches its cap),
            every shard padded to the same caps, as few as fit the budget.
            With --plan: defaults to the system's available memory.
  --shard-ends <id,id,...>
            With --prove (non-ZK only: explicit cut points would reveal
            where the refutation is dense): write a sharded certificate
            whose shards end at these derived line ids (increasing; the
            last must be the terminal line's).
  --shard-lines <M>
            With --zk: cut the proof every M derived lines (a lone terminal
            remainder joins the previous chunk), every shard padded to the
            caps of the densest chunk. --mem-budget cuts by weight instead.
            Either way a sharded ZK certificate reveals only the shard
            count and the caps: the cut points are private.

Both modes report runtime and peak memory.";

/// A `kB` field from a /proc file, e.g. `VmHWM:` from /proc/self/status.
fn proc_kb(file: &str, key: &str) -> u64 {
    fs::read_to_string(file)
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with(key))
                .and_then(|l| l.split_whitespace().nth(1))
                .and_then(|v| v.parse().ok())
        })
        .unwrap_or(0)
}

fn peak_rss_kb() -> u64 {
    proc_kb("/proc/self/status", "VmHWM:")
}

fn peak_rss_gb() -> f64 {
    peak_rss_kb() as f64 / (1024.0 * 1024.0)
}

fn read_file(path: &str) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("error reading {path}: {e}");
        process::exit(1);
    })
}

fn main() {
    let args: Vec<String> = env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("--prove") => run_prove(&args[2..]),
        Some("--verify") => run_verify(&args[2..]),
        Some("--plan") => run_plan(&args[2..]),
        Some("--check-formula") => run_check_formula(&args[2..]),
        Some("-h" | "--help") => println!("{USAGE}"),
        _ => {
            eprintln!("{USAGE}");
            process::exit(2);
        }
    }
}

fn run_prove(args: &[String]) {
    let mut proof_path = None;
    let mut cert_path = None;
    let mut zk = false;
    let mut budget = None;
    let mut shard_ends: Option<Vec<u32>> = None;
    let mut shard_lines = None;
    let mut input_cap = None;
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--mem-budget" => budget = Some(parse_budget(it.next())),
            "--shard-ends" => shard_ends = Some(parse_shard_ends(it.next())),
            "--shard-lines" => shard_lines = Some(parse_shard_lines(it.next())),
            "--input-cap" => input_cap = Some(parse_input_cap(it.next())),
            "-o" | "--output" => {
                cert_path = Some(it.next().unwrap_or_else(|| {
                    eprintln!("-o requires an output path");
                    process::exit(2);
                }));
            }
            "--zk" => zk = true,
            _ if proof_path.is_none() => proof_path = Some(arg),
            _ => {
                eprintln!("unexpected argument: {arg}");
                process::exit(2);
            }
        }
    }
    let (Some(proof_path), Some(cert_path)) = (proof_path, cert_path) else {
        eprintln!("{USAGE}");
        process::exit(2);
    };
    if zk && shard_ends.is_some() {
        eprintln!(
            "--shard-ends is non-ZK only: explicit cut points would reveal where the refutation \
             is dense; with --zk use --shard-lines or --mem-budget"
        );
        process::exit(2);
    }
    if !zk && shard_lines.is_some() {
        eprintln!("--shard-lines cuts a sharded-ZK proof every M lines; it needs --zk");
        process::exit(2);
    }
    if !zk && input_cap.is_some() {
        eprintln!("--input-cap pads the private formula's T_input; it needs --zk");
        process::exit(2);
    }
    if [budget.is_some(), shard_ends.is_some(), shard_lines.is_some()]
        .iter()
        .filter(|&&b| b)
        .count()
        > 1
    {
        eprintln!("--mem-budget, --shard-ends and --shard-lines are mutually exclusive");
        process::exit(2);
    }

    let proof = lrup_core::parse_lrup(&read_file(proof_path));
    println!(
        "parsed: {} input clauses, {} derived lines",
        proof.inputs.len(),
        proof.lrup_lines.len()
    );

    if zk {
        lrup_backend_p3::validate_proof_shape(&proof);
        lrup_backend_p3::validate_zk_inputs(&proof);
        if let Some(cap) = input_cap {
            check_input_cap(&proof, cap);
        }
    }
    let zk_layout = if !zk {
        None
    } else if let Some(m) = shard_lines {
        Some(zk_planned_lines(&proof, m, None, input_cap))
    } else if let Some(budget) = budget {
        Some(zk_plan_for_budget(&proof, budget, input_cap))
    } else {
        None
    };

    // ZK: the formula commitment (public statement) and its opening (secret).
    let mut formula: Option<(FormulaCommitment, FormulaOpening)> = None;
    let (bytes, stats) = if let Some(planned) = zk_layout {
        print_zk_plan(&proof, &planned);
        let (cert, opening, stats) = lrup_backend_p3::prove_zk_sharded(&proof, &planned.layout);
        formula = Some((cert.formula, opening));
        (cert.to_bytes(), stats)
    } else if let Some(id_ends) = shard_ends {
        lrup_backend_p3::validate_proof_shape(&proof);
        let (cert, stats) = lrup_backend_p3::prove_sharded(&proof, &id_ends);
        (cert.to_bytes(), stats)
    } else if let Some(budget) = budget {
        lrup_backend_p3::validate_proof_shape(&proof);
        let planned = plan_for_budget(&proof, budget);
        print_plan(&proof, &planned);
        let id_ends: Vec<u32> = planned
            .plan
            .shards
            .iter()
            .map(|s| proof.lrup_lines[s.lines.end - 1].id)
            .collect();
        let (cert, stats) = lrup_backend_p3::prove_sharded(&proof, &id_ends);
        (cert.to_bytes(), stats)
    } else if zk {
        let (cert, opening, stats) = lrup_backend_p3::prove_zk(&proof, input_cap);
        formula = Some((cert.formula, opening));
        (cert.to_bytes(), stats)
    } else {
        let (cert, stats) = lrup_backend_p3::prove(&proof);
        (cert.to_bytes(), stats)
    };

    fs::write(cert_path, &bytes).unwrap_or_else(|e| {
        eprintln!("error writing {cert_path}: {e}");
        process::exit(1);
    });
    if let Some((fcom, opening)) = &formula {
        let fcom_path = format!("{cert_path}.fcom");
        let fopen_path = format!("{cert_path}.fopen");
        write_or_exit(&fcom_path, &fcom.to_bytes());
        write_or_exit(&fopen_path, &opening.to_bytes());
        println!(
            "  formula commitment (public statement) -> {fcom_path}; T_input 2^{} rows",
            fcom.log_height
        );
        println!("  formula opening (SECRET: identifies the formula) -> {fopen_path}");
    }

    let total = stats.trace_gen + stats.prove;
    let cert_kb = bytes.len() as f64 / 1024.0;
    let mode = if zk { " (zk)" } else { "" };
    println!("PROVED{mode} in {total:.3?}  peak RSS {:.2} GB", peak_rss_gb());
    println!(
        "  trace: {:.3?}  prove: {:.3?}  certificate: {cert_kb:.1} kB -> {cert_path}",
        stats.trace_gen, stats.prove
    );
}

fn write_or_exit(path: &str, bytes: &[u8]) {
    fs::write(path, bytes).unwrap_or_else(|e| {
        eprintln!("error writing {path}: {e}");
        process::exit(1);
    });
}

fn read_bytes(path: &str) -> Vec<u8> {
    fs::read(path).unwrap_or_else(|e| {
        eprintln!("error reading {path}: {e}");
        process::exit(1);
    })
}

/// `--input-cap`: a power of two, written `65536` or `2^16`.
fn parse_input_cap(v: Option<&String>) -> usize {
    let v = v.unwrap_or_else(|| {
        eprintln!("--input-cap requires a row count, e.g. 65536 or 2^16");
        process::exit(2);
    });
    let t = v.trim();
    let n = match t.strip_prefix("2^") {
        Some(k) => k.parse::<u32>().ok().filter(|&k| k < 31).map(|k| 1usize << k),
        None => t.parse::<usize>().ok(),
    };
    match n {
        Some(n) if n.is_power_of_two() => n,
        _ => {
            eprintln!("invalid --input-cap {v:?}; expected a power of two, e.g. 65536 or 2^16");
            process::exit(2);
        }
    }
}

/// Refuse a cap the formula does not fit (a silently exceeded cap would leak).
fn check_input_cap(proof: &Proof, cap: usize) {
    let rows = lrup_shard::input_rows(proof) as usize;
    if rows >= cap {
        eprintln!(
            "--input-cap {cap} is too small: T_input needs {} rows ({rows} literals and a pad row)",
            rows + 1
        );
        process::exit(2);
    }
}

fn read_fcom(path: &str) -> FormulaCommitment {
    FormulaCommitment::from_bytes(&read_bytes(path)).unwrap_or_else(|e| {
        eprintln!(
            "{path}: {e}. With --zk the formula is private: verify against the formula \
             commitment written by --prove --zk (<certificate>.fcom), not a CNF"
        );
        process::exit(2);
    })
}

fn run_check_formula(args: &[String]) {
    let [cnf_path, fopen_path, fcom_path] = args else {
        eprintln!("{USAGE}");
        process::exit(2);
    };
    let input = lrup_core::parse_dimacs(&read_file(cnf_path), 0);
    let opening = FormulaOpening::from_bytes(&read_bytes(fopen_path)).unwrap_or_else(|e| {
        eprintln!("{fopen_path}: {e}");
        process::exit(2);
    });
    let fcom = read_fcom(fcom_path);
    if lrup_backend_p3::check_formula(&input.clauses, &opening, &fcom) {
        println!(
            "FORMULA MATCHES: {fcom_path} commits to {cnf_path} ({} clauses)",
            input.clauses.len()
        );
    } else {
        println!("FORMULA DOES NOT MATCH: {fcom_path} is not {cnf_path} under {fopen_path}");
        process::exit(1);
    }
}

fn parse_shard_ends(v: Option<&String>) -> Vec<u32> {
    let v = v.unwrap_or_else(|| {
        eprintln!("--shard-ends requires a list of line ids, e.g. 10,13");
        process::exit(2);
    });
    v.split(',')
        .map(|t| {
            t.trim().parse().unwrap_or_else(|_| {
                eprintln!("invalid --shard-ends {v:?}; expected e.g. 10,13");
                process::exit(2);
            })
        })
        .collect()
}

fn parse_shard_lines(v: Option<&String>) -> usize {
    let v = v.unwrap_or_else(|| {
        eprintln!("--shard-lines requires a line count, e.g. 4096");
        process::exit(2);
    });
    match v.trim().parse() {
        Ok(m) if m >= 1 => m,
        _ => {
            eprintln!("invalid --shard-lines {v:?}; expected a positive line count");
            process::exit(2);
        }
    }
}

fn parse_budget(v: Option<&String>) -> u64 {
    let v = v.unwrap_or_else(|| {
        eprintln!("--mem-budget requires a size, e.g. 8G");
        process::exit(2);
    });
    lrup_shard::parse_bytes(v).unwrap_or_else(|| {
        eprintln!("invalid --mem-budget {v:?}; expected e.g. 8G, 512M, 1.5G");
        process::exit(2);
    })
}

/// A shard plan for `proof` under `budget`, with what it was planned from.
struct Planned {
    plan: Plan,
    budget: u64,
    /// Process RSS when planning: the parsed proof, which stays resident for
    /// the whole sharded prove and is charged against the budget first.
    resident: u64,
    model: CostModel,
    lines: Vec<LineRows>,
    input_rows: u64,
}

/// Plan shards for `budget`, or exit with the smallest budget that works.
/// The proof must already be validated.
fn plan_for_budget(proof: &Proof, budget: u64) -> Planned {
    let resident = proc_kb("/proc/self/status", "VmRSS:") * 1024;
    let model = lrup_backend_p3::cost_model();
    let lines = lrup_shard::line_rows(proof);
    let input_rows = lrup_shard::input_rows(proof);
    let fmt = lrup_shard::fmt_bytes;

    match lrup_shard::plan(&lines, input_rows, &model, budget.saturating_sub(resident)) {
        Ok(plan) => Planned {
            plan,
            budget,
            resident,
            model,
            lines,
            input_rows,
        },
        Err(lrup_shard::PlanError::OverBudget { min_budget, .. }) => {
            eprintln!(
                "budget {} is too small for this proof; the minimum is {}",
                fmt(budget),
                fmt(min_budget + resident)
            );
            process::exit(1);
        }
    }
}

/// A sharded-ZK layout for `proof`, with what it was planned from.
struct ZkPlanned {
    layout: ZkLayout,
    /// The budget it was planned for (`--mem-budget`), if any.
    budget: Option<u64>,
    /// Process RSS when planning (the parsed proof), charged first.
    resident: u64,
    model: CostModel,
    lines: Vec<LineRows>,
    input_rows: u64,
    input_cap: Option<usize>,
}

fn zk_planned_lines(proof: &Proof, m: usize, budget: Option<u64>, input_cap: Option<usize>) -> ZkPlanned {
    let lines = lrup_shard::line_rows(proof);
    let input_rows = lrup_shard::input_rows(proof);
    let layout = ZkLayout::new(&lines, input_rows, m, ZK_MIN_HEIGHT as u64, input_cap.map(|c| c as u64));
    ZkPlanned {
        layout,
        budget,
        resident: proc_kb("/proc/self/status", "VmRSS:") * 1024,
        model: lrup_backend_p3::zk_cost_model(),
        lines,
        input_rows,
        input_cap,
    }
}

/// The ZK layout cut by row weight (`lrup_shard::plan_zk`) that fits `budget`,
/// or exit with the smallest budget that works. The proof must already be
/// validated.
fn zk_plan_for_budget(proof: &Proof, budget: u64, input_cap: Option<usize>) -> ZkPlanned {
    let resident = proc_kb("/proc/self/status", "VmRSS:") * 1024;
    let model = lrup_backend_p3::zk_cost_model();
    let lines = lrup_shard::line_rows(proof);
    let input_rows = lrup_shard::input_rows(proof);
    let min = ZK_MIN_HEIGHT as u64;
    let cap = input_cap.map(|c| c as u64);
    match lrup_shard::plan_zk(&lines, input_rows, &model, min, cap, budget.saturating_sub(resident)) {
        Ok(layout) => ZkPlanned {
            layout,
            budget: Some(budget),
            resident,
            model,
            lines,
            input_rows,
            input_cap,
        },
        Err(lrup_shard::PlanError::OverBudget { min_budget, .. }) => {
            eprintln!(
                "budget {} is too small for this proof under --zk; the minimum is {} \
                 (the caps of one line per shard; T_range alone needs ~{} per shard)",
                lrup_shard::fmt_bytes(budget),
                lrup_shard::fmt_bytes(min_budget + resident),
                lrup_shard::fmt_bytes(model.capped_shard_bytes(
                    &lrup_shard::ZkCaps { derived: 0, hint: 0, conflict: 0 },
                    None
                )),
            );
            process::exit(1);
        }
    }
}

fn print_zk_plan(proof: &Proof, p: &ZkPlanned) {
    let fmt = lrup_shard::fmt_bytes;
    let l = &p.layout;
    let pow2 = |h: u64| h.trailing_zeros();
    let mono = ZkLayout::new(
        &p.lines,
        p.input_rows,
        p.lines.len(),
        ZK_MIN_HEIGHT as u64,
        p.input_cap.map(|c| c as u64),
    );
    println!(
        "{} lines, {} input rows | budget {} | resident after parse {} | monolithic --zk would need ~{}",
        p.lines.len(),
        p.input_rows,
        p.budget.map_or_else(|| "-".into(), fmt),
        fmt(p.resident),
        fmt(p.resident + mono.peak_bytes(&p.model)),
    );
    let cut = match l.cut {
        lrup_shard::ZkCut::Lines(m) => format!("cut every {m} lines"),
        lrup_shard::ZkCut::Weight => "cut by row weight".to_string(),
    };
    println!(
        "ZK layout: {} shard(s), {}; caps T_derived 2^{}, T_hint 2^{}, \
         T_conflict 2^{}; T_input 2^{} (shard 0), T_range 2^{}",
        l.num_shards(),
        cut,
        pow2(l.caps.derived),
        pow2(l.caps.hint),
        pow2(l.caps.conflict),
        pow2(l.input_height),
        lrup_shard::RANGE_ROWS.trailing_zeros(),
    );
    println!(
        "predicted peak {} (shard 0, incl. {:.0}% headroom; provisional ZK rates)",
        fmt(p.resident + l.peak_bytes(&p.model)),
        p.model.headroom * 100.0
    );
    println!(
        "{:>5}  {:>21}  {:>9} {:>9} {:>9}  (real rows; every shard padded to the caps)",
        "shard", "line ids", "derived", "hint", "conflict"
    );
    for (i, (c, r)) in l.shards.iter().zip(&l.rows).enumerate() {
        let first = proof.lrup_lines[c.start].id;
        let last = proof.lrup_lines[c.end - 1].id;
        println!(
            "{:>5}  {:>21}  {:>9} {:>9} {:>9}{}",
            i,
            format!("{first}..={last}"),
            r.derived,
            r.hint,
            r.conflict,
            if i == 0 { "  +T_input" } else { "" },
        );
    }
}

fn print_plan(proof: &Proof, p: &Planned) {
    let fmt = lrup_shard::fmt_bytes;
    let all = p.lines.iter().fold(LineRows::default(), |a, r| LineRows {
        derived: a.derived + r.derived,
        hint: a.hint + r.hint,
        conflict: a.conflict + r.conflict,
    });
    println!(
        "{} lines, {} input rows | budget {} | resident after parse {} | monolithic would need ~{}",
        p.lines.len(),
        p.input_rows,
        fmt(p.budget),
        fmt(p.resident),
        fmt(p.resident + p.model.shard_bytes(all, Some(p.input_rows))),
    );
    println!(
        "{} shard(s), predicted peak {} (incl. {:.0}% headroom)",
        p.plan.shards.len(),
        fmt(p.resident + p.plan.peak_bytes()),
        p.model.headroom * 100.0
    );
    println!(
        "{:>5}  {:>21}  {:>9} {:>9} {:>9}  {:>5}  {:>10}",
        "shard", "line ids", "derived", "hint", "conflict", "fill", "peak"
    );
    for (i, s) in p.plan.shards.iter().enumerate() {
        let first = proof.lrup_lines[s.lines.start].id;
        let last = proof.lrup_lines[s.lines.end - 1].id;
        let pow2 = |r: u64| lrup_shard::line_table_height(r).trailing_zeros();
        println!(
            "{:>5}  {:>21}  {:>9} {:>9} {:>9}  {:>4.0}%  {:>10}{}",
            i,
            format!("{first}..={last}"),
            format!("2^{}", pow2(s.rows.derived)),
            format!("2^{}", pow2(s.rows.hint)),
            format!("2^{}", pow2(s.rows.conflict)),
            100.0 * s.rows.hint as f64 / lrup_shard::line_table_height(s.rows.hint) as f64,
            fmt(p.resident + s.predicted_bytes),
            if s.has_input { "  +T_input" } else { "" },
        );
    }
}

fn run_plan(args: &[String]) {
    let mut proof_path = None;
    let mut budget = None;
    let mut zk = false;
    let mut shard_lines = None;
    let mut input_cap = None;
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--mem-budget" => budget = Some(parse_budget(it.next())),
            "--shard-lines" => shard_lines = Some(parse_shard_lines(it.next())),
            "--input-cap" => input_cap = Some(parse_input_cap(it.next())),
            "--zk" => zk = true,
            _ if proof_path.is_none() => proof_path = Some(arg),
            _ => {
                eprintln!("unexpected argument: {arg}");
                process::exit(2);
            }
        }
    }
    let Some(proof_path) = proof_path else {
        eprintln!("{USAGE}");
        process::exit(2);
    };
    if !zk && shard_lines.is_some() {
        eprintln!("--shard-lines cuts a sharded-ZK proof every M lines; it needs --zk");
        process::exit(2);
    }
    if budget.is_some() && shard_lines.is_some() {
        eprintln!("--mem-budget and --shard-lines are mutually exclusive");
        process::exit(2);
    }

    if !zk && input_cap.is_some() {
        eprintln!("--input-cap pads the private formula's T_input; it needs --zk");
        process::exit(2);
    }

    let proof = lrup_core::parse_lrup(&read_file(proof_path));
    lrup_backend_p3::validate_proof_shape(&proof);
    if let Some(cap) = input_cap {
        check_input_cap(&proof, cap);
    }
    if let Some(m) = shard_lines {
        print_zk_plan(&proof, &zk_planned_lines(&proof, m, None, input_cap));
        return;
    }
    let budget = budget.unwrap_or_else(|| proc_kb("/proc/meminfo", "MemAvailable:") * 1024);
    if zk {
        print_zk_plan(&proof, &zk_plan_for_budget(&proof, budget, input_cap));
    } else {
        print_plan(&proof, &plan_for_budget(&proof, budget));
    }
}

fn run_verify(args: &[String]) {
    let mut paths = Vec::new();
    let mut zk = false;
    for arg in args {
        match arg.as_str() {
            "--zk" => zk = true,
            _ => paths.push(arg),
        }
    }
    let [cnf_path, cert_path] = paths[..] else {
        eprintln!("{USAGE}");
        process::exit(2);
    };
    // With --zk the first path is the formula commitment (.fcom), not a CNF.
    let fcom = zk.then(|| read_fcom(cnf_path));

    let cert_bytes = fs::read(cert_path).unwrap_or_else(|e| {
        eprintln!("error reading {cert_path}: {e}");
        process::exit(1);
    });

    // A certificate only decodes and verifies in the mode that produced it;
    // pass --zk to check a zero-knowledge certificate. Sharded certificates
    // carry their kind in the magic, so a mode mismatch is refused up front:
    // a caller who asked for hiding must not accept a non-hiding proof, and
    // a ZK certificate needs the ZK config.
    let kind = lrup_backend_p3::certificate_kind(&cert_bytes);
    let verdict = if kind == CertificateKind::ZkSharded {
        if !zk {
            eprintln!(
                "{cert_path} is a zero-knowledge sharded certificate (LRUPZKS4); verify it with --zk \
                 against its formula commitment (.fcom)"
            );
            process::exit(2);
        }
        let cert = ZkShardedCertificate::from_bytes(&cert_bytes).unwrap_or_else(|e| {
            eprintln!("error decoding certificate {cert_path}: {e}");
            process::exit(1);
        });
        if cert.shards.is_empty() {
            eprintln!("certificate {cert_path} has no shards");
            process::exit(1);
        }
        println!(
            "sharded ZK certificate: {} shard(s), private line ranges; statement {cnf_path}",
            cert.shards.len()
        );
        lrup_backend_p3::verify_zk_sharded(fcom.as_ref().unwrap(), &cert)
            .map_err(|e| format!("{e:?}"))
    } else if kind == CertificateKind::Sharded {
        if zk {
            eprintln!(
                "{cert_path} is a non-ZK sharded certificate (LRUPSHD1), not a zero-knowledge \
                 one; refusing under --zk"
            );
            process::exit(2);
        }
        let cert = ShardedCertificate::from_bytes(&cert_bytes).unwrap_or_else(|e| {
            eprintln!("error decoding certificate {cert_path}: {e}");
            process::exit(1);
        });
        let Some(id_end) = cert.shards.last().map(|s| s.id_end) else {
            eprintln!("certificate {cert_path} has no shards");
            process::exit(1);
        };
        println!("sharded certificate: {} shard(s)", cert.shards.len());
        let input = parse_verifier_input(cnf_path, id_end);
        lrup_backend_p3::verify_sharded(&input, &cert).map_err(|e| format!("{e:?}"))
    } else if zk {
        let cert = ZkCertificate::from_bytes(&cert_bytes).unwrap_or_else(|e| {
            eprintln!("error decoding certificate {cert_path}: {e}");
            process::exit(1);
        });
        println!("ZK certificate claims id_end {}; statement {cnf_path}", cert.id_end);
        lrup_backend_p3::verify_zk(fcom.as_ref().unwrap(), &cert).map_err(|e| format!("{e:?}"))
    } else {
        let cert = Certificate::from_bytes(&cert_bytes).unwrap_or_else(|e| {
            eprintln!("error decoding certificate {cert_path}: {e}");
            process::exit(1);
        });
        let input = parse_verifier_input(cnf_path, cert.id_end);
        lrup_backend_p3::verify(&input, &cert).map_err(|e| format!("{e:?}"))
    };

    match verdict {
        Ok(verify_time) => {
            println!(
                "VERIFIED in {verify_time:.3?}  peak RSS {:.2} GB",
                peak_rss_gb()
            );
            if zk {
                println!("the formula committed in {cnf_path} is UNSAT");
            }
        }
        Err(e) => {
            println!("VERIFICATION FAILED  peak RSS {:.2} GB", peak_rss_gb());
            println!("{e}");
            process::exit(1);
        }
    }
}

fn parse_verifier_input(cnf_path: &str, id_end: u32) -> lrup_core::VerifierInput {
    // The CNF alone cannot say where the refutation ends; that claim comes
    // from the certificate and is bound into the proof's public values.
    let input = lrup_core::parse_dimacs(&read_file(cnf_path), id_end);
    println!(
        "parsed: {} input clauses, certificate claims id_end {id_end}",
        input.clauses.len(),
    );
    input
}
