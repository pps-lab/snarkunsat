# p3-batch-stark 0.6.3 — lrup fork

**zk-optimized-lrup copy.** This directory is a separate copy of
`lrup/vendor/p3-batch-stark` (not a path into `../lrup`): the ZK-only changes
of this tree (the LogUp terminal mask and the prover-committed preprocessed
round below, spec-v4.1 §1 open note) land here only.
`diff -r lrup/vendor zk-optimized-lrup/vendor` is the ZK delta of the fork.

Vendored from crates.io `p3-batch-stark 0.6.3`; a diff against the crates.io
source is the whole fork. Patched into the lrup workspace via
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
- `prover.rs`: `prove_batch` is now a thin wrapper over `prove_batch_inner`,
  with two new entry points:
  - `commit_main`: phase 1. Commits the main traces, returns the binding,
    drops the prover data.
  - `prove_batch_shared`: phase 2. Observes the shared pair instead of
    squeezing one, and skips the debug-only per-batch lookup-balance check.
- `verifier/mod.rs`: `verify_batch` is now `check_shape` + `verify_batch_inner`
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
  deterministic PCS. Under the hiding (ZK) PCS the caller replays the
  randomness: zk-optimized-lrup's sharded ZK prover (`zk_sharded.rs`)
  rebuilds each shard's config in each phase from
  per-shard ChaCha20 streams of one secret run seed. The main commitment is
  the first PCS call of both `commit_main` and `prove_batch_shared` (nothing
  draws from the config's streams before it, and `HidingFriPcs`/
  `MerkleTreeHidingMmcs` draw their random rows, codewords and salts
  serially), so its root replays exactly; the caller asserts it. No fork
  change was needed for this.

## Terminal mask (hiding PCS only)

`src/terminal_mask.rs`; zk-optimized-lrup only (not in `lrup/vendor`).

**Problem.** Every AIR with lookups publishes one terminal, its LogUp bus
sum. `(alpha, beta)` is recomputable from the public transcript, so the
terminal is a deterministic function of the witness, published in the clear
even when the PCS hides every commitment and opening (Plonky3 issue #2590).
Only the sum of the terminals is checked, so only the sum needs to be public.

**Construction.** Secret offsets `d_i ∈ EF`, one per AIR with lookups,
uniform subject to `Σ_i d_i = 0`; one extra challenge `gamma`; published
`terminal_i = bus_sum_i + gamma · d_i`. The verifier's check `Σ_i terminal_i
= 0` (`verify_terminal_sum`) is unchanged. Constraints (`BatchLogUp`, masked):

```text
first row:   acc[0] - d = 0                 d = Σ_j basis_j · main[w - D + j]
transition:  acc[r+1] - acc[r] - Σ_c f_c[r] = 0           (unchanged)
last row:    terminal - acc[n-1] - Σ_c f_c[n-1] - (gamma - 1) · acc_next = 0
```

On the last row `acc_next` wraps to `acc[0] = d`, so the binding reads
`terminal = bus_sum + gamma · d`. All degree 2 (selector × column); no
constraint is added (the anchor replaces `acc[0] = 0`). The prover builds the
accumulator from zero (`LogUpGadget::generate_permutation`), reads `d_i` from
row 0 of the main trace (`read_offset`), shifts the accumulator column by it
(`offset_accumulator`) and sets the terminal (`masked_terminal`), all before
the permutation commitment and before the terminals are absorbed. `d_i`
comes from the main trace, not a side channel, so prover and constraints
cannot disagree.

**Placement: main trace.** Convention: *the last `D = EF::DIMENSION` main
columns of every lookup AIR hold its offset's basis coefficients* (every row;
only row 0 is read). The AIR's own constraints must not read them and must
index their columns rather than assume the row length; `MaskedAir<A>`
appends them to any AIR. `read_offset`/`mask_columns` assert the width; the
verifier's `check_shape` returns `TerminalMaskWidth` for a lookup AIR
narrower than `D`. The caller writes the offsets (`zero_sum_offsets`,
`with_offset_columns` help); the fork never samples them. Rationale: the
offsets are committed with the main trace, i.e. before *all* challenges, so
sharded ZK keeps the two-pass flow (commit every shard's main traces, squeeze
`alpha, beta, gamma`, prove each shard). Upstream PR #2591 (unmerged) and the
p3 0.9 fork of `recursive/lrup` (`vendor/p3-batch-stark/src/terminal_mask.rs`
there) put the offset in the *permutation* trace instead,
squeeze `gamma` after the permutation commitment and drop the first-row
anchor; that needs a third pass when sharded.

**Transcript.** `sample_perm_challenges` draws `gamma` right after
`(alpha, beta)` (third `sample_algebra_element`) when masked, and appends it
to each lookup AIR's challenges after its pairs: `2n + 1` challenges for `n`
lookups (`BatchLookupProtocol::num_permutation_challenges`, used by
`symbolic.rs`'s layouts so constraint counting matches the gadget). Shards:
`sample_shared_lookup_challenges` draws `gamma` after `(alpha, beta)` into
`SharedLookupChallenges::gamma: Option<EF>`; `observe_shared_perm_challenges`
observes it after the pair and requires it exactly when masked.

**Soundness.** The offsets are bound by the main commitment before `gamma`,
and the anchor pins the accumulator to them. `Σ terminal_i = Σ bus_sum_i +
gamma · Σ d_i` with both sums fixed before `gamma`; a cheating prover with
`Σ bus ≠ 0` needs `gamma = -Σ bus / Σ d`, one point: `+1/|EF|` (≈ 2^-192 for
the cubic Goldilocks extension). Sharded: the sums run over all shards, the
argument is the same with the shared `gamma`. No column is opened at a new
point (the accumulator's next-row opening already exists); the mask columns
are ordinary main columns under the hiding PCS.

**Gating.** Only when `Pcs::ZK`, and only for AIRs with lookups
(`BatchLogUp::new(SC::Pcs::ZK)` in prover, verifier and `CommonData`).
Otherwise `BatchLogUp` is `LogUpGadget` exactly, no `gamma` is drawn,
`SharedLookupChallenges::gamma` is `None`, and widths, constraints,
transcripts and proofs are byte-identical (`tests/nonzk_bytes.rs` of
`lrup-backend-p3` pins the non-ZK TINY certificates). Upstream's suite:
`test_batch_stark_both_lookups_zk` now carries offsets `(d, -d)` (and its
Fibonacci row borrow takes the first two columns, as a masked row is wider);
`test_batch_stark_both_lookups_zk_unbalanced_offsets_rejected` is new; every
other test is unchanged and passes in debug and release. `terminal_mask.rs`
has unit tests, among them (debug, via `check_constraints`) that an
accumulator anchored off the main trace's offset fails on row 0.

**Edge cases.** A batch (or shard set) with a single lookup AIR gets `d = 0`:
its terminal must be zero anyway. At `gamma = 0` (probability `1/|EF|`) the
mask collapses, so the masking is statistical, not perfect, zero knowledge.
A self-contained batch whose offsets do not cancel cannot verify
(`TerminalSumNonZero`); debug builds assert `Σ d_i = 0` in the prover for
unsharded batches.

## Prover-committed preprocessed round (zk-optimized-lrup private formula)

`src/common.rs` (`GlobalPreprocessed::hiding`,
`ProverData::from_airs_and_degrees_committed`,
`CommonData::from_airs_and_degrees_committed`), `src/prover.rs`;
zk-optimized-lrup only.

**Why.** In zk-optimized-lrup's ZK mode the input formula is private: T_input's
skeleton is the only preprocessed matrix (T_range's value column moved to the
main trace in ZK), and the statement is a hiding commitment to it, `com_F`.
Upstream commits preprocessed traces with `Pcs::commit_preprocessing` (under
`HidingFriPcs`: zero-interleaved, no random codewords, so not hiding) and the
verifier recomputes the root from the AIRs.

**Change.** The single preprocessed round can instead be committed by the
prover with the PCS's ordinary `commit` under a caller-supplied config
(`from_airs_and_degrees_committed(config, airs, degree_bits, commit_config)`):
under `HidingFriPcs` that is exactly a main-trace commitment — interleaved
random rows, `num_random_codewords` random columns, salted Merkle leaves —
with `commit_config`'s randomness, so the caller can reproduce the root from a
seed. `GlobalPreprocessed::hiding = true` records it. The verifier builds the
same `CommonData` without any trace, from `BaseAir::preprocessed_width`, the
declared degrees and the given root (`CommonData::from_airs_and_degrees_committed`).

With `hiding = true`:

- quotient evaluation reads the round with `get_evaluations_on_domain`
  (truncating the random codewords), not `get_evaluations_on_domain_no_random`;
- `open_with_preprocessing` is called with `is_preprocessing = false`, so
  `HidingFriPcs` strips the random-codeword values of round
  `PREPROCESSED_TRACE_IDX` into the proof's hidden openings like every other
  round (`NUM_RANDOM_CODEWORDS` per opened point instead of 0);
- nothing else changes: the transcript observes the widths and the root where
  it always did (`observe_preprocessed_commitment`), the round keeps its index
  (3 under ZK) and its opening points (`zeta`, plus `zeta * g` when the AIR
  reads preprocessed next-row columns), and `HidingFriPcs::verify` re-merges
  hidden values round-agnostically.

`hiding = false` (every upstream constructor) is upstream's behaviour exactly;
`tests/nonzk_bytes.rs` of `lrup-backend-p3` pins the non-ZK certificates.

**Soundness.** The preprocessed root enters the transcript before every
challenge, as before; what changes is who fixes it. The verifier must take it
from the statement (never from the proof), and the AIR must constrain the
committed matrix itself, since nothing recomputes it (zk-optimized-lrup's
`ZkInputAir`, constraints I1'–I8'). Binding is the Merkle commitment's.
