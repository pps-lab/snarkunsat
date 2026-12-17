# Sharded snarkunsat

Proves an LRUP refutation as a set of STARK shards that share one lookup challenge, so proving fits a memory budget.

## Build

Rust 1.95.0 (stable) is pinned in `rust-toolchain.toml`, and rustup installs it on the first `cargo` call. Nightly is not needed. Without rustup, use rustc 1.91 or newer.

```bash
(cd lrup && cargo build --release -p lrup-cli)               # -> lrup/target/release/starkunsat
(cd zk-optimized-lrup && cargo build --release -p lrup-cli)  # -> zk-optimized-lrup/target/release/zk-starkunsat
```

**Optimized build.** For the fastest prover on the build machine, build in either workspace with the `optimized` profile (fat LTO, one codegen unit, `panic = "abort"`) and the host CPU's instruction set (e.g. AVX2/AVX-512):

```bash
RUSTFLAGS="-C target-cpu=native" cargo build --profile optimized --locked -p lrup-cli   # -> target/optimized/
```

`target-cpu=native` ties the binary to the build machine's CPU. Use the plain `--release` build for a portable binary.

**Parallelism.** Proving uses every core through rayon (Plonky3's `parallel` feature, enabled in each workspace). To limit the thread count, set `RAYON_NUM_THREADS`, which is read once at startup:

```bash
RAYON_NUM_THREADS=16 starkunsat --prove proof.lrup --mem-budget 16G -o proof.cert
```

## Use

Turn the solver's trimmed proof into the prover's input with [`../preprocessing`](../preprocessing):

```bash
python3 ../preprocessing/remove_deletions.py proof.lrup.trimmed proof.no_deletions
python3 ../preprocessing/combine_cnf.py formula.cnf proof.no_deletions -o proof.lrup
```

Prove and verify:

```bash
starkunsat --plan proof.lrup --mem-budget 16G                  # dry run: how it would be sharded
starkunsat --prove proof.lrup --mem-budget 16G -o proof.cert
starkunsat --verify formula.cnf proof.cert
```

Zero knowledge, which hides both the refutation and the formula:

```bash
zk-starkunsat --prove --zk --mem-budget 16G proof.lrup -o proof.cert   # also writes proof.cert.fcom and proof.cert.fopen
zk-starkunsat --verify --zk proof.cert.fcom proof.cert
zk-starkunsat --check-formula formula.cnf proof.cert.fopen proof.cert.fcom
```

`proof.cert.fcom` is the public statement. Keep `proof.cert.fopen` secret: it identifies the formula.

**Masked lookup sums (attribution).** Plonky3's batch STARK publishes each table's LogUp sum (its "terminal") in the clear. Under a hiding PCS these sums still depend on the witness, so the proof is not zero-knowledge. This was reported by [@Mister-Meeseeks](https://github.com/Mister-Meeseeks) in [Plonky3 issue #2590](https://github.com/Plonky3/Plonky3/issues/2590), and [@Nashtare](https://github.com/Nashtare) proposed the fix in [Plonky3 PR #2591](https://github.com/Plonky3/Plonky3/pull/2591): a secret offset per table, with the offsets summing to zero, and an extra challenge γ. `zk-starkunsat` uses that construction, in its vendored fork ([`terminal_mask.rs`](zk-optimized-lrup/vendor/p3-batch-stark/src/terminal_mask.rs)). The one difference is that the offsets are committed in the main trace, which keeps sharded proving at two passes. `starkunsat --zk` (in `lrup/`) does not mask these sums, so use `zk-starkunsat` when you need zero knowledge.

Run either binary with `--help` for all options.

## Lean verifier

[`lean/`](lean) has an executable verifier for the same certificates, with a machine-checked proof that it accepts only unsatisfiable formulas. Build it (needs [elan](https://github.com/leanprover/elan)):

```bash
cd lean
lake exe cache get                        # Mathlib oleans; skipping this rebuilds Mathlib for hours
lake build starkunsat-verify-v4           # -> .lake/build/bin/starkunsat-verify-v4
```

Verify a sharded certificate. Only sharded certificates are accepted, so prove with `--mem-budget` or `--shard-ends`:

```bash
starkunsat-verify-v4 --setup formula.cnf formula.commit   # once per formula
starkunsat-verify-v4 formula.commit proof.cert
```

Verify a zero-knowledge certificate from `zk-starkunsat` (no CNF):

```bash
starkunsat-verify-v4 --zk proof.cert.fcom proof.cert
```

Exit code `0` means the certificate was accepted. The soundness theorems are stated in [`lean/Verifier/V4/Spec/Main.lean`](lean/Verifier/V4/Spec/Main.lean) and, for `--zk`, [`ZkMain.lean`](lean/Verifier/V4/Spec/ZkMain.lean).
