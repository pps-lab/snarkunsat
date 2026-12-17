//! `lrup-recursion`: prove, plan and verify recursive proofs of sharded starkunsat certificates.
//!
//! Exit codes: 0 success (verified, proved, planned); 1 failure (not verified, no plan, proving
//! failed); 2 usage.

use std::env;
use std::path::{Path, PathBuf};
use std::process;
use std::time::Instant;

use lrup_core::Proof;
use lrup_recursion::OutputMode;
use lrup_recursion::budget::{self, Sizing};
use lrup_recursion::formula::{FormulaOpening, check_formula, opening_path};
use lrup_recursion::pipeline::{self, MiMalloc, ProveOptions, ShardCaps};
use lrup_recursion::proof_file::ProofFile;
use lrup_recursion::verify::{
    VerifyParams, load_cnf, read_proof_file, verify_with, verify_zk_with,
};
use p3_field::PrimeField64;

const USAGE: &str = "\
Usage:
  lrup-recursion --prove <proof.lrup> (--mem-budget <size> | --shard-caps <d,h,c>) [--zk]
                 [--input-cap <log2>] [--workers <W>] [--checkpoint <dir>] -o <out.proof>
  lrup-recursion --plan <proof.lrup> (--mem-budget <size> | --shard-caps <d,h,c>) [--zk]
                 [--input-cap <log2>] [--workers <W>]
  lrup-recursion --verify <formula.cnf> <out.proof>
  lrup-recursion --verify --zk <out.proof>
  lrup-recursion --check-formula <formula.cnf> <out.proof.fopen> <out.proof>

Modes:
  --prove   Prove that the sharded certificate of an LRUP refutation verifies, as one
            recursive proof. Without --zk the output is the aggregation root's proof (a
            succinct SNARK, not hiding) about the public formula. With --zk the formula is
            private: the output is one hiding proof whose public statement is a salted
            commitment to the formula and K, and the commitment's opening is written to
            <out.proof>.fopen (SECRET, mode 0600).
  --plan    Dry run: the shard plan and per-stage memory peaks for the budget.
  --verify  Without --zk: check a SNARK proof file against the DIMACS CNF and print the
            verified statement (formula commitment, input-clause count n, shard count K).
            With --zk: check a zero-knowledge proof file with no CNF (the formula is hidden)
            and print what it proves: the formula committed in <commitment> is UNSAT. A SNARK
            file is refused.
  --check-formula
            Check that a --zk proof file commits to the DIMACS CNF, using the opening the
            prover wrote. This checks the opening only; verify the proof with --verify --zk.

Options:
  --zk      With --prove/--plan: prove with a private formula and output the hiding wrap.
            With --verify: require a zero-knowledge proof (and take no CNF).
  --input-cap <log2>
            With --zk: commit T_input at 2^<log2> rows (at least the formula's own height), so
            the public header shows a coarser bucket of the formula's size.
  --mem-budget <size>
            Per-worker peak-memory budget, e.g. 8G or 512M (binary units); shard caps are
            searched under it.
  --shard-caps <d,h,c>
            Explicit log2 caps of T_derived, T_hint, T_conflict (every shard padded to them).
            With --mem-budget too, the plan is also checked against the budget.
  --workers <W>
            Prove W shards and their leaves at once (default 1), each worker on an equal share
            of the threads. W workers need up to W x the per-worker budget; --plan prints the
            predicted total.
  --checkpoint <dir>
            Save progress there (created 0700) and resume from it. Its files hold
            intermediate proofs: private witnesses, never to be shared, even without --zk.

What a --zk proof reveals: the formula commitment, K, the shard caps and T_input's size bucket
(a power of two of the formula's literal count, or the --input-cap), the proof size and the
proving time. Not the formula, n or any id. The opening file reveals nothing alone, but with it
anyone can confirm a guessed formula: keep it private.

The recursion layers' FRI preset is LRUP_RECURSION_PRESET (default: provisional), as for the
prover; a proof made under another preset does not verify.";

#[global_allocator]
static GLOBAL: MiMalloc = MiMalloc;

fn usage_error(msg: &str) -> ! {
    eprintln!("{msg}\n\n{USAGE}");
    process::exit(2);
}

fn peak_rss_gib() -> f64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            let line = s.lines().find(|l| l.starts_with("VmHWM:"))?.to_owned();
            line.split_whitespace().nth(1)?.parse::<u64>().ok()
        })
        .map_or(0.0, |kib| kib as f64 / (1024.0 * 1024.0))
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("--prove") => run_prove(&args[1..]),
        Some("--plan") => run_plan(&args[1..]),
        Some("--verify") => run_verify(&args[1..]),
        Some("--check-formula") => run_check_formula(&args[1..]),
        Some("-h" | "--help") => println!("{USAGE}"),
        _ => usage_error("expected --prove, --plan, --verify or --check-formula"),
    }
}

/// The value after a flag.
fn value<'a>(it: &mut impl Iterator<Item = &'a String>, flag: &str) -> &'a str {
    it.next()
        .unwrap_or_else(|| usage_error(&format!("{flag} requires a value")))
}

fn parse_budget(v: &str) -> u64 {
    lrup_shard::parse_bytes(v).unwrap_or_else(|| {
        usage_error(&format!(
            "invalid --mem-budget {v:?}; expected e.g. 8G, 512M, 1.5G"
        ))
    })
}

fn parse_caps(v: &str) -> ShardCaps {
    let logs: Vec<u32> = v
        .split(',')
        .map(|s| {
            s.trim()
                .parse()
                .unwrap_or_else(|_| usage_error(&format!("invalid --shard-caps {v:?}")))
        })
        .collect();
    match logs[..] {
        [d, h, c] if d < 32 && h < 32 && c < 32 => ShardCaps::from_log2(d, h, c),
        _ => usage_error("--shard-caps requires three log2 caps, e.g. --shard-caps 19,23,17"),
    }
}

/// The options `--prove` and `--plan` share.
struct RunArgs {
    input: String,
    budget: Option<u64>,
    caps: Option<ShardCaps>,
    mode: OutputMode,
    output: Option<String>,
    checkpoint: Option<String>,
    workers: usize,
    /// `--input-cap`, as rows.
    input_cap: Option<usize>,
}

fn parse_run(args: &[String], prove: bool) -> RunArgs {
    let (mut input, mut budget, mut caps, mut output, mut checkpoint) =
        (None, None, None, None, None);
    let mut zk = false;
    let mut workers = 1;
    let mut input_cap = None;
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--mem-budget" => budget = Some(parse_budget(value(&mut it, arg))),
            "--shard-caps" => caps = Some(parse_caps(value(&mut it, arg))),
            "--zk" => zk = true,
            "--workers" => {
                let w = value(&mut it, arg);
                workers = match w.parse::<usize>() {
                    Ok(w) if w > 0 => w,
                    _ => usage_error(&format!("invalid --workers {w:?}; expected a count >= 1")),
                };
            }
            "--input-cap" => {
                let v = value(&mut it, arg);
                input_cap = match v.parse::<u32>() {
                    Ok(log) if log < 32 => Some(1usize << log),
                    _ => usage_error(&format!(
                        "invalid --input-cap {v:?}; expected a log2 row count, e.g. 21"
                    )),
                };
            }
            "-o" | "--output" if prove => output = Some(value(&mut it, arg).to_owned()),
            "--checkpoint" if prove => checkpoint = Some(value(&mut it, arg).to_owned()),
            _ if arg.starts_with('-') => usage_error(&format!("unknown option {arg}")),
            _ if input.is_none() => input = Some(arg.clone()),
            _ => usage_error(&format!("unexpected argument {arg}")),
        }
    }
    let Some(input) = input else {
        usage_error("expected <proof.lrup>");
    };
    if budget.is_none() && caps.is_none() {
        usage_error("pass --mem-budget or --shard-caps");
    }
    if prove && output.is_none() {
        usage_error("--prove needs -o <out.proof>");
    }
    if input_cap.is_some() && !zk {
        usage_error("--input-cap applies to --zk only");
    }
    RunArgs {
        input,
        budget,
        caps,
        mode: OutputMode::from_zk_flag(zk),
        output,
        checkpoint,
        workers,
        input_cap,
    }
}

/// Parse the refutation. With `--zk` its size is not printed (`n` is a secret of the proof).
fn load_proof(path: &str, mode: OutputMode) -> Proof {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("error reading {path}: {e}");
        process::exit(1);
    });
    let proof = lrup_core::parse_lrup(&text);
    drop(text);
    if mode.is_zk() {
        eprintln!("parsed {path} (--zk: the formula's size is not printed)");
    } else {
        eprintln!(
            "parsed {path}: {} input clauses, {} derived lines",
            proof.inputs.len(),
            proof.lrup_lines.len()
        );
    }
    proof
}

fn run_prove(args: &[String]) {
    let a = parse_run(args, true);
    let output = a.output.expect("checked");
    let proof = load_proof(&a.input, a.mode);
    let mut opts = match (a.budget, a.caps) {
        (_, Some(caps)) => {
            let mut o = ProveOptions::with_caps(a.mode, caps);
            o.mem_budget = a.budget;
            o
        }
        (Some(budget), None) => ProveOptions::with_budget(a.mode, budget),
        (None, None) => unreachable!("checked"),
    };
    opts.checkpoint = a.checkpoint.map(PathBuf::from);
    opts.workers = a.workers;
    opts.input_cap = a.input_cap;
    let t = Instant::now();
    let out = pipeline::prove(&proof, &opts).unwrap_or_else(|e| {
        eprintln!("proving failed: {e}");
        process::exit(1);
    });
    drop(proof);
    let mode = out.mode;
    let (file, opening) = out.into_parts().unwrap_or_else(|e| {
        eprintln!("assembling the proof file failed: {e}");
        process::exit(1);
    });
    let bytes = file.encode().unwrap_or_else(|e| {
        eprintln!("encoding the proof file failed: {e}");
        process::exit(1);
    });
    std::fs::write(&output, &bytes).unwrap_or_else(|e| {
        eprintln!("error writing {output}: {e}");
        process::exit(1);
    });
    println!(
        "proved ({}) in {:.1?}: {} bytes written to {output}; peak RSS {:.2} GiB",
        if mode.is_zk() { "zk" } else { "snark" },
        t.elapsed(),
        bytes.len(),
        peak_rss_gib()
    );
    if let (ProofFile::Zk { statement, .. }, Some(opening)) = (&file, opening) {
        let path = opening_path(Path::new(&output));
        opening.write(&path).unwrap_or_else(|e| {
            eprintln!("error writing the formula opening {}: {e}", path.display());
            process::exit(1);
        });
        println!("formula commitment = {}", statement.commitment_hex());
        println!(
            "formula opening written to {} (mode 0600). SECRET: it lets its holder check, and \
             confirm a guess of, the committed formula; never publish it with the proof.",
            path.display()
        );
    }
}

fn run_plan(args: &[String]) {
    let a = parse_run(args, false);
    let proof = load_proof(&a.input, a.mode);
    let sizing = Sizing {
        budget: a.budget,
        caps: a.caps,
    };
    let cap = a.input_cap.map(|c| c as u64);
    match budget::plan_for(&proof, &sizing, a.mode, cap, budget::current_rss()) {
        Ok(report) => {
            println!("{report}");
            if a.workers > 1 {
                println!("{}", pipeline::workers_line(&report, a.workers));
            }
        }
        Err(e) => {
            eprintln!("no plan: {e}");
            process::exit(1);
        }
    }
}

fn run_verify(args: &[String]) {
    let mut zk = false;
    let mut paths = Vec::new();
    for arg in args {
        match arg.as_str() {
            "--zk" => zk = true,
            _ if arg.starts_with('-') => usage_error(&format!("unknown option {arg}")),
            _ => paths.push(arg),
        }
    }
    if zk {
        let [proof_path] = paths[..] else {
            usage_error(
                "--verify --zk takes only <out.proof>: the formula is hidden (check a CNF \
                 against the proof with --check-formula)",
            );
        };
        run_verify_zk(proof_path);
        return;
    }
    let [cnf_path, proof_path] = paths[..] else {
        usage_error("--verify needs <formula.cnf> <out.proof> (or --verify --zk <out.proof>)");
    };

    let verdict = (|| {
        let cnf = load_cnf(Path::new(cnf_path))?;
        let bytes = read_proof_file(Path::new(proof_path))?;
        println!(
            "parsed: {} input clauses; proof file {} bytes",
            cnf.clauses.len(),
            bytes.len()
        );
        verify_with(&cnf, &bytes, false, &VerifyParams::from_env())
    })();

    match verdict {
        Ok(v) => {
            let mode = match v.mode {
                OutputMode::Snark => "SNARK (aggregation root proof; succinct, not hiding)",
                OutputMode::Zk => "ZK (hiding outer wrap)",
            };
            let root: Vec<String> = v
                .statement
                .formula_root
                .iter()
                .map(|e| format!("{:016x}", e.as_canonical_u64()))
                .collect();
            println!("VERIFIED {mode}");
            println!("  formula_root = {}", root.join(":"));
            println!("  n (input clauses) = {}", v.statement.n);
            println!("  K (shards) = {}", v.statement.num_shards);
            println!(
                "  checks {:.2?}, keys {:.2?}, proof {:.2?}, peak RSS {:.2} GiB",
                v.checks_time,
                v.keys_time,
                v.proof_time,
                peak_rss_gib()
            );
        }
        Err(e) => {
            println!("VERIFICATION FAILED  peak RSS {:.2} GiB", peak_rss_gib());
            println!("{e}");
            process::exit(1);
        }
    }
}

/// `--verify --zk <out.proof>`: no CNF.
fn run_verify_zk(proof_path: &str) {
    let verdict = (|| {
        let bytes = read_proof_file(Path::new(proof_path))?;
        println!("proof file {} bytes", bytes.len());
        verify_zk_with(&bytes, &VerifyParams::from_env())
    })();
    match verdict {
        Ok(v) => {
            let k = v.statement.num_shards;
            println!("VERIFIED ZK (hiding outer wrap; private formula)");
            println!(
                "  the formula committed in {} is UNSAT ({k} shard{})",
                v.statement.commitment_hex(),
                if k == 1 { "" } else { "s" }
            );
            println!(
                "  public header: K = {k}, T_input 2^{} rows (the formula's size bucket)",
                v.header.input_degree_bits
            );
            println!(
                "  checks {:.2?}, keys {:.2?}, proof {:.2?}, peak RSS {:.2} GiB",
                v.checks_time,
                v.keys_time,
                v.proof_time,
                peak_rss_gib()
            );
        }
        Err(e) => {
            println!("VERIFICATION FAILED  peak RSS {:.2} GiB", peak_rss_gib());
            println!("{e}");
            process::exit(1);
        }
    }
}

/// `--check-formula <formula.cnf> <opening> <out.proof>`: the opening check only.
fn run_check_formula(args: &[String]) {
    if let Some(opt) = args.iter().find(|a| a.starts_with('-')) {
        usage_error(&format!("unknown option {opt}"));
    }
    let [cnf_path, opening_path, proof_path] = args else {
        usage_error("--check-formula needs <formula.cnf> <out.proof.fopen> <out.proof>");
    };
    let verdict = (|| -> Result<_, String> {
        let cnf = load_cnf(Path::new(cnf_path)).map_err(|e| e.to_string())?;
        let opening = FormulaOpening::read(Path::new(opening_path)).map_err(|e| e.to_string())?;
        let bytes = read_proof_file(Path::new(proof_path)).map_err(|e| e.to_string())?;
        check_formula(&cnf, &opening, &bytes).map_err(|e| e.to_string())
    })();
    match verdict {
        Ok(c) => {
            println!("FORMULA MATCHES");
            println!(
                "  {cnf_path} ({} input clauses) is the formula committed in {}",
                c.n,
                c.statement.commitment_hex()
            );
            println!(
                "  this checks the opening only; run --verify --zk {proof_path} to check the \
                 proof that the committed formula is UNSAT"
            );
        }
        Err(e) => {
            println!("FORMULA CHECK FAILED");
            println!("{e}");
            process::exit(1);
        }
    }
}
