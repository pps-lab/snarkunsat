//! End to end through the binary, in both modes. hole7 cut by small caps into many
//! shards (`K = 19`: odd, not a power of two, so the binary counter's final merges and several
//! node classes run), proved with two workers under a per-worker budget, then verified: a SNARK
//! against the CNF; a `--zk` proof without it (`--verify --zk`), and its formula opening checked
//! against the CNF (`--check-formula`). Each run's peak RSS (the binary's VmHWM) must stay within
//! the plan's predicted total for two workers, and so within 2 × the per-worker budget.
//!
//! About 10 minutes on 32 threads; peaks near 10 GiB (the `--zk` wrap). Run alone:
//!
//! ```text
//! cargo test --release --locked --test e2e -- --test-threads=1 --nocapture
//! ```

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

const GIB: f64 = (1u64 << 30) as f64;
const CAPS: &str = "12,15,11";
const K: usize = 19;
const WORKERS: &str = "2";

struct Cli {
    code: i32,
    stdout: String,
    stderr: String,
}

fn cli(args: &[&str]) -> Cli {
    let t = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_lrup-recursion"))
        .args(args)
        .output()
        .unwrap();
    let cli = Cli {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    };
    eprintln!(
        "$ lrup-recursion {} ({:.1?}, exit {})\n{}{}",
        args.join(" "),
        t.elapsed(),
        cli.code,
        cli.stderr,
        cli.stdout
    );
    cli
}

fn fixture(name: &str) -> PathBuf {
    lrup_recursion::fixtures::dir().join(name)
}

fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("e2e-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// The number before `unit` right after `label` in `text` (e.g. "peak RSS 4.12 GiB").
fn gib_after(text: &str, label: &str) -> f64 {
    let rest = &text[text
        .find(label)
        .unwrap_or_else(|| panic!("no {label:?} in {text}"))
        + label.len()..];
    let mut words = rest.split_whitespace();
    let value: f64 = words.next().unwrap().parse().unwrap();
    match words.next().unwrap() {
        "GiB" => value,
        "MiB" => value / 1024.0,
        u => panic!("unit {u}"),
    }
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

/// `--prove` with two workers under `budget`, then `--verify` (with and without `--zk`).
fn prove_and_verify(zk: bool, budget: &str, dir: &Path) {
    let free = free_gib();
    assert!(
        free >= 24,
        "{free} GiB available; two workers need up to ~16 GiB"
    );
    let lrup = fixture("hole7.lrup");
    let cnf = fixture("hole7.cnf");
    let proof = dir.join(if zk { "zk.proof" } else { "snark.proof" });
    let (lrup, cnf, proof) = (
        lrup.to_str().unwrap(),
        cnf.to_str().unwrap(),
        proof.to_str().unwrap(),
    );
    let mut args = vec![
        "--prove",
        lrup,
        "--shard-caps",
        CAPS,
        "--mem-budget",
        budget,
        "--workers",
        WORKERS,
        "-o",
        proof,
    ];
    if zk {
        args.push("--zk");
    }
    let out = cli(&args);
    assert_eq!(out.code, 0, "proving failed");
    assert!(
        out.stderr.contains(&format!("{K} shard(s)")),
        "the caps no longer cut hole7 into {K}"
    );
    let peak = gib_after(&out.stdout, "peak RSS");
    let predicted = gib_after(&out.stderr, "predicted total peak");
    let budget_gib = lrup_shard::parse_bytes(budget).unwrap() as f64 / GIB;
    eprintln!(
        "peak {peak:.2} GiB | predicted total {predicted:.2} GiB | 2 x budget {:.2} GiB",
        2.0 * budget_gib
    );
    assert!(predicted <= 2.0 * budget_gib);
    assert!(
        peak <= predicted,
        "measured peak {peak:.2} GiB above the predicted {predicted:.2} GiB"
    );

    // Another formula: hole7 with its first clause dropped.
    let text = std::fs::read_to_string(cnf).unwrap();
    let mut lines: Vec<&str> = text.lines().collect();
    let first = lines
        .iter()
        .position(|l| !l.starts_with('c') && !l.starts_with('p') && !l.trim().is_empty())
        .unwrap();
    lines.remove(first);
    let header = lines.iter().position(|l| l.starts_with("p ")).unwrap();
    let p: Vec<&str> = lines[header].split_whitespace().collect();
    let fixed = format!("p cnf {} {}", p[2], p[3].parse::<usize>().unwrap() - 1);
    lines[header] = &fixed;
    let other = dir.join("other.cnf");
    std::fs::write(&other, lines.join("\n") + "\n").unwrap();
    let other = other.to_str().unwrap();

    if !zk {
        // Verified against the CNF, with the statement's K; refused where hiding is required;
        // another formula refused.
        let out = cli(&["--verify", cnf, proof]);
        assert_eq!(out.code, 0);
        assert!(out.stdout.contains("VERIFIED SNARK"), "{}", out.stdout);
        assert!(out.stdout.contains(&format!("K (shards) = {K}")));
        let out = cli(&["--verify", "--zk", proof]);
        assert_eq!(out.code, 1);
        assert!(out.stdout.contains("VERIFICATION FAILED"));
        assert_eq!(cli(&["--verify", cnf, proof, "--zk"]).code, 2);
        let out = cli(&["--verify", other, proof]);
        assert_eq!(out.code, 1);
        assert!(out.stdout.contains("VERIFICATION FAILED"));
        return;
    }

    // `--zk`: the formula's size is not printed; the opening is written beside the proof, 0600.
    assert!(!out.stderr.contains("input clauses"), "{}", out.stderr);
    let opening = format!("{proof}.fopen");
    let mode = std::fs::metadata(&opening).unwrap().permissions();
    assert_eq!(
        std::os::unix::fs::PermissionsExt::mode(&mode) & 0o777,
        0o600
    );
    assert!(out.stdout.contains("SECRET"), "{}", out.stdout);
    // Verified without a CNF: the committed formula is UNSAT, with the statement's K.
    let out = cli(&["--verify", "--zk", proof]);
    assert_eq!(out.code, 0);
    assert!(out.stdout.contains("VERIFIED ZK"), "{}", out.stdout);
    assert!(out.stdout.contains(&format!("is UNSAT ({K} shards)")), "{}", out.stdout);
    // A CNF is not taken: with `--zk` a usage error; without, a pointer to `--verify --zk`.
    assert_eq!(cli(&["--verify", cnf, proof, "--zk"]).code, 2);
    let out = cli(&["--verify", cnf, proof]);
    assert_eq!(out.code, 1);
    assert!(out.stdout.contains("without a CNF"), "{}", out.stdout);
    // The opening opens the commitment to hole7, not to another formula.
    let out = cli(&["--check-formula", cnf, &opening, proof]);
    assert_eq!(out.code, 0, "{}", out.stdout);
    assert!(out.stdout.contains("FORMULA MATCHES"));
    let out = cli(&["--check-formula", other, &opening, proof]);
    assert_eq!(out.code, 1);
    assert!(out.stdout.contains("FORMULA CHECK FAILED"));
}

#[test]
fn hole7_k19_snark_two_workers() {
    let dir = scratch("snark");
    prove_and_verify(false, "6G", &dir);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn hole7_k19_zk_two_workers() {
    let dir = scratch("zk");
    prove_and_verify(true, "9G", &dir);
    std::fs::remove_dir_all(&dir).unwrap();
}
