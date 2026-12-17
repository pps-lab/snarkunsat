# Recursive snarkunsat

Folds the STARK shards of an LRUP refutation into one succinct proof, with an optional zero-knowledge mode.

## Build

```bash
git submodule update --init recursion-zk/Plonky3-recursion
cd recursion-zk/lrup-recursion && cargo build --release --locked   # -> target/release/lrup-recursion
```

Rust 1.95.0 (stable) is pinned in `lrup/rust-toolchain.toml`, and rustup installs it on the first `cargo` call. Always build with `--locked`. The build is memory-heavy, so set `CARGO_BUILD_JOBS` if needed.

**Optimized build.** To let the compiler use the build machine's full instruction set (e.g. AVX2/AVX-512):

```bash
RUSTFLAGS="-C target-cpu=native" cargo build --release --locked
```

`target-cpu=native` ties the binary to the build machine's CPU. Drop it for a portable binary.

**Parallelism.** Proving uses every core through rayon (the default `parallel` feature). Set `RAYON_NUM_THREADS`, which is read once at startup, to limit the thread count. `--workers <W>` proves W shards at once, each on an equal share of the threads, and needs up to W times the per-worker `--mem-budget`.

```bash
RAYON_NUM_THREADS=32 lrup-recursion --prove proof.lrup --mem-budget 8G --workers 4 -o proof.rec
```

## Use

Create `proof.lrup` with the scripts in [`../preprocessing`](../preprocessing), then:

```bash
lrup-recursion --plan  proof.lrup --mem-budget 8G               # dry run: shard plan and memory peaks
lrup-recursion --prove proof.lrup --mem-budget 8G -o proof.rec
lrup-recursion --verify formula.cnf proof.rec
```

Zero knowledge (the formula is private):

```bash
lrup-recursion --prove proof.lrup --mem-budget 8G --zk -o proof.rec   # also writes proof.rec.fopen
lrup-recursion --verify --zk proof.rec
lrup-recursion --check-formula formula.cnf proof.rec.fopen proof.rec
```

Keep `proof.rec.fopen` secret: it identifies the formula. Options `--workers <W>` (parallel shards) and `--checkpoint <dir>` (resume a run) are also available. See `--help`.

**Masked lookup sums (attribution).** Under a hiding PCS, Plonky3's batch STARK publishes each table's LogUp sum unmasked, which leaks witness information. This was reported by [@Mister-Meeseeks](https://github.com/Mister-Meeseeks) in [Plonky3 issue #2590](https://github.com/Plonky3/Plonky3/issues/2590), and [@Nashtare](https://github.com/Nashtare) proposed the fix in [Plonky3 PR #2591](https://github.com/Plonky3/Plonky3/pull/2591). The vendored `p3-batch-stark` in `lrup/` backports that fix for hiding configurations ([`terminal_mask.rs`](lrup/vendor/p3-batch-stark/src/terminal_mask.rs); details in [`FORK.md`](lrup/vendor/p3-batch-stark/FORK.md)).
