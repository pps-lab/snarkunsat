use std::env;
use std::fs;
use std::process;

use lrup_backend_p3::{Certificate, ShardedCertificate, ZkCertificate};
use lrup_core::Proof;
use lrup_shard::{CostModel, LineRows, Plan};

const USAGE: &str = "\
Usage:
  starkunsat --prove [--zk | --mem-budget <size> | --shard-ends <id,...>] <proof.lrup> -o <certificate>
  starkunsat --verify [--zk] <formula.cnf> <certificate>
  starkunsat --plan <proof.lrup> [--mem-budget <size>]

Modes:
  --prove   Run the STARK prover on an LRUP unsatisfiability proof and
            write the certificate to the -o output file.
  --verify  Check a STARK certificate (monolithic or sharded, detected
            from the file) against the original DIMACS CNF formula.
  --plan    Dry run of the shard planner: split the proof into shards whose
            predicted prover peak fits the memory budget, and print the plan.

Options:
  --zk      Use the hiding commitment configuration. This is NOT
            zero-knowledge in this binary: each table's lookup sum is
            published unmasked and depends on the refutation (Plonky3
            issue #2590). For zero knowledge use zk-starkunsat: its
            sharded --zk certificates are also the ones the Lean verifier
            checks (starkunsat-verify-v4 --zk). A certificate must be
            verified in the same mode it was proved in.
  --mem-budget <size>
            Peak-memory budget for the prover, e.g. 8G or 512M (binary
            units). With --prove: split the proof into shards that fit the
            budget and write a sharded certificate (not available with
            --zk; for sharded zero knowledge use zk-starkunsat).
            With --plan: defaults to the system's available memory.
  --shard-ends <id,id,...>
            With --prove: write a sharded certificate whose shards end at
            these derived line ids (increasing; the last must be the
            terminal line's), instead of planning them from a budget.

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
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--mem-budget" => budget = Some(parse_budget(it.next())),
            "--shard-ends" => shard_ends = Some(parse_shard_ends(it.next())),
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
    if zk && (budget.is_some() || shard_ends.is_some()) {
        eprintln!("--mem-budget / --shard-ends (sharded proving) is not available with --zk; use zk-starkunsat");
        process::exit(2);
    }
    if budget.is_some() && shard_ends.is_some() {
        eprintln!("--mem-budget and --shard-ends are mutually exclusive");
        process::exit(2);
    }

    let proof = lrup_core::parse_lrup(&read_file(proof_path));
    println!(
        "parsed: {} input clauses, {} derived lines",
        proof.inputs.len(),
        proof.lrup_lines.len()
    );

    let (bytes, stats) = if let Some(id_ends) = shard_ends {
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
        let (cert, stats) = lrup_backend_p3::prove_zk(&proof);
        (cert.to_bytes(), stats)
    } else {
        let (cert, stats) = lrup_backend_p3::prove(&proof);
        (cert.to_bytes(), stats)
    };

    fs::write(cert_path, &bytes).unwrap_or_else(|e| {
        eprintln!("error writing {cert_path}: {e}");
        process::exit(1);
    });

    let total = stats.trace_gen + stats.prove;
    let cert_kb = bytes.len() as f64 / 1024.0;
    let mode = if zk { " (zk)" } else { "" };
    println!("PROVED{mode} in {total:.3?}  peak RSS {:.2} GB", peak_rss_gb());
    println!(
        "  trace: {:.3?}  prove: {:.3?}  certificate: {cert_kb:.1} kB -> {cert_path}",
        stats.trace_gen, stats.prove
    );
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
        let pow2 = |r: u64| r.next_power_of_two().trailing_zeros();
        println!(
            "{:>5}  {:>21}  {:>9} {:>9} {:>9}  {:>4.0}%  {:>10}{}",
            i,
            format!("{first}..={last}"),
            format!("2^{}", pow2(s.rows.derived)),
            format!("2^{}", pow2(s.rows.hint)),
            format!("2^{}", pow2(s.rows.conflict)),
            100.0 * s.rows.hint as f64 / s.rows.hint.next_power_of_two() as f64,
            fmt(p.resident + s.predicted_bytes),
            if s.has_input { "  +T_input" } else { "" },
        );
    }
}

fn run_plan(args: &[String]) {
    let mut proof_path = None;
    let mut budget = None;
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--mem-budget" => budget = Some(parse_budget(it.next())),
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
    let budget = budget.unwrap_or_else(|| proc_kb("/proc/meminfo", "MemAvailable:") * 1024);

    let proof = lrup_core::parse_lrup(&read_file(proof_path));
    lrup_backend_p3::validate_proof_shape(&proof);
    print_plan(&proof, &plan_for_budget(&proof, budget));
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

    let cert_bytes = fs::read(cert_path).unwrap_or_else(|e| {
        eprintln!("error reading {cert_path}: {e}");
        process::exit(1);
    });

    // A certificate only decodes and verifies in the mode that produced it;
    // pass --zk to check a certificate proved with --zk.
    let verdict = if ShardedCertificate::is_sharded(&cert_bytes) {
        if zk {
            eprintln!("{cert_path} is a sharded certificate; sharding is not available with --zk");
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
        let input = parse_verifier_input(cnf_path, cert.id_end);
        lrup_backend_p3::verify_zk(&input, &cert).map_err(|e| format!("{e:?}"))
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
