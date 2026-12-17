# p3-batch-stark 0.6.3 — lrup fork

Vendored from crates.io `p3-batch-stark 0.6.3`; a diff against the published
crate is the whole fork. Patched into the lrup workspace via
`[patch.crates-io]`.

## Why

Spec-v4.1 §9 sharding proves one refutation as several batch proofs that share
one LogUp `(alpha, beta)`, squeezed after *every* shard's main commitment.
Upstream cannot express that: `prove_batch` squeezes the pair from its own
transcript, and `verify_batch` requires each batch's lookup terminals to sum
to zero.

## What changed

Additive; upstream behaviour is unchanged. `prove_batch` output is
byte-identical (upstream's fixture generators reproduce the committed
fixtures exactly) and upstream's integration suite passes.

- `shard.rs` (new): `ShardBinding` (everything a batch transcript observes
  before its lookup challenges), `BusLayout`, `SharedLookupChallenges`,
  `sample_shared_lookup_challenges`, `check_shared_multiplicity_height_bound`.
- `prover.rs`: `prove_batch` is a thin wrapper over `prove_batch_inner`,
  with two new entry points:
  - `commit_main`: phase 1. Commits the main traces, returns the binding,
    drops the prover data.
  - `prove_batch_shared`: phase 2. Observes the shared pair instead of
    squeezing one, and skips the debug-only per-batch lookup-balance check.
- `verifier/mod.rs`: `verify_batch` is `check_shape` + `verify_batch_inner`
  + the zero-terminal check. New:
  - `shard_binding`: recomputes a proof's binding without any PCS work.
  - `verify_batch_shared`: returns the shard's terminal sum instead of
    requiring zero.
- `transcript.rs`: the bus assignment is split out of `sample_perm_challenges`.
  New `observe_shared_perm_challenges` and `observe_preprocessed_commitment`.

## Soundness notes

- **Buses are numbered by name, not by first appearance.** Upstream numbers
  global buses in first-appearance order within a batch, and sets the
  bus-offset power from the batch's widest payload. Shards can carry
  different AIR subsets (T_input only in shard 0), so either rule could put
  one bus on different offsets in different shards, and the shards would
  never cancel. `BusLayout` sorts bus names and fixes the width over all
  shards.
- **Local buses are rejected** under shared challenges. A local bus would get
  the same offset in every shard, so imbalances in different shards could
  cancel each other.
- **The multiplicity bound is cross-shard.** Multiplicities accumulate across
  shards, so the caller must check `sum w_i * h_i < p` over all shards
  together. The per-batch check stays as a necessary condition.
- **The cross-shard transcript** opens with a domain tag and the shard count,
  then replays each shard's binding in order. Each shard's own transcript
  observes the shared pair right after its binding, which chains its
  constraint-folding challenge, `zeta`, and FRI challenges to the whole shard
  set.
- **The phase-2 recommit must be bit-identical** to phase 1. This holds for a
  deterministic PCS. The hiding (ZK) PCS would need its randomness replayed
  from a per-shard seed; `lrup` does not shard ZK proofs (`zk-optimized-lrup`
  does).
