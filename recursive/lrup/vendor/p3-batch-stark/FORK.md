# p3-batch-stark 0.9.0-rc.2: lrup fork

| | |
|---|---|
| Upstream release | crates.io `p3-batch-stark 0.9.0-rc.2` |
| crates.io sha256 | `d07e21283453e50263631faf8376c1c402501b376110ab7ebb7b32489e9aaf1f` |
| Upstream git | `fe5e46d755b8a7d9069778361e21b33e5978b377` (Plonky3) |

Patched into the lrup workspace with `[patch.crates-io]`. The crate is excluded from the
workspace and also builds on its own: `cargo test --release` in this directory runs upstream's
suite (`tests/simple.rs`, with its committed fixtures) and the fork's (`tests/shared.rs`).

## Why

Spec-v4 §9 proves one refutation as several batch proofs ("shards") that share one LogUp pair
`(alpha, beta)`, drawn after *every* shard's main commitment, so lookup terminals cancel across
shards rather than within each. Upstream cannot express this: `prove_batch` draws the pair from
its own transcript, and `verify_batch` requires each batch's terminals to sum to zero.

The cross-shard draw is tree-shaped, so that a 2-to-1 aggregation tree can
recompute it: `(alpha, beta) = squeeze("SHRD" ‖ K ‖ B)` with `B` the Merkle root of the shard
binding digests.

## What changed

Everything is additive. Upstream's behaviour and output are unchanged for every non-hiding
configuration (hiding configurations additionally mask their LogUp terminals; see "LogUp
terminal masking" below): `prove_batch` output is byte-identical (upstream's ignored fixture
generators reproduce both committed fixtures exactly), and upstream's suite passes unchanged in
debug and release.

- `src/shard.rs` (new): `ShardBinding` (and its field encoding), `BusLayout`,
  `BusLayoutError`, `SharedLookupChallenges`, the cross-shard transcript
  (`shared_lookup_domain_separator`, `sample_shared_lookup_challenges`,
  `replay_shared_lookup_challenges`), and `check_shared_multiplicity_height_bound`.
- `src/transcript.rs`:
  - `BatchShape::shared_pattern` and `BatchShape::shared_domain_separator`: the shard
    transcript's description. `pattern` / `domain_separator` delegate to a private
    `pattern_for` / `domain_separator_for` with the source of the lookup pair.
  - `BatchProverTranscript::new_shared` / `BatchVerifierTranscript::new_shared` and
    `shared_lookup_phase` on both sides. The drivers remember the source, and upstream's
    `lookup_phase` asserts it is not called on a shard transcript.
  - `BatchTranscriptFailure` gains `SharedLookupPowWitness { bits }` and
    `NonCanonicalSharedLookupPowWitness` (the enum is `#[non_exhaustive]`).
- `src/prover.rs`: `prove_batch` is a thin wrapper over `prove_batch_inner`, upstream's body
  with the lookup-pair source made selectable. The shape literal and the main commitment moved
  into `batch_shape` and `commit_main_traces`, which `commit_main` shares, so a binding is
  computed by exactly the code the shard proof runs. New:
  - `commit_main`: phase 1. Commits the main traces, returns the `ShardBinding`, drops the
    prover data.
  - `prove_batch_shared`: phase 2. Recommits, proves on the shard transcript under the shared
    pair, and skips the debug-only per-batch lookup-balance check.
- `src/verifier/mod.rs`: `verify_batch` is `verify_batch_inner` (upstream's body minus the
  terminal-sum check, with a mode) followed by that check. In every mode the transcript absorbs
  its prefix from the `ShardBinding` it builds after the structural checks. New:
  - `shard_binding`: every structural check `verify_batch` runs before its transcript starts,
    then returns the binding. No transcript or PCS work.
  - `verify_batch_shared`: the full verification on the shard transcript, returning the
    shard's terminal sum instead of requiring zero.
- `src/lib.rs`: `pub mod shard` and re-exports.
- `tests/shared.rs` (new): the fork's tests (below).

`BatchShape` gets no new field. Plonky3-recursion builds `BatchShape` with struct literals
(`recursion/src/verifier/batch_stark.rs`, `recursion/src/generation.rs`), so a new public field
would break that crate as soon as this fork is patched in under it. The mode is a parameter of
the description instead (`shared_domain_separator`), which is just as easy to mirror.

## LogUp terminal masking under a hiding PCS (ZK only)

rc.2 publishes every lookup AIR's terminal, its LogUp bus sum, in the clear. The pair
`(alpha, beta)` is recomputable from the public transcript, so under a hiding PCS
(`HidingFriPcs` + `MerkleTreeHidingMmcs`) the terminal is still a checkable function of the
witness and the proof is not zero-knowledge. This is public upstream: Plonky3 issue #2590, fix
PR #2591 (head `62b2503`). The fork backports that fix **for hiding configurations only**
(`Pcs::ZK`). Without a hiding PCS nothing changes: same transcript pattern and seed, same
constraints, same proof bytes as rc.2 (the in-circuit verifier of Plonky3-recursion replays the
rc.2 transcript of non-hiding proofs and needs no change).

Mechanism (as upstream, `src/terminal_mask.rs`):

```text
    accumulator:  acc[0] = d_i (free), acc[r+1] = acc[r] + sum_c f_c[r]      (transition)
    last row:     terminal = acc[n-1] + sum_c f_c[n-1] + (gamma - 1) * acc[0]
               => terminal_i = bus_sum_i + gamma * d_i
    offsets:      d_i uniform over the AIRs with lookups, subject to sum_i d_i = 0 (per proof)
    transcript:   ... permutation_commitment, terminal_mask (gamma), lookup_terminal * k, ...
    challenges:   gamma is appended to each lookup AIR's permutation challenges, after the pairs
```

The first-row anchor `acc[0] = 0` is dropped under masking (and kept otherwise). Under a hiding
PCS the published terminals are uniform subject to summing to zero, and they still sum to zero.

Deviations from PR #2591:

- **Hiding configs only.** `BatchLogUp` (the gadget the prover and verifier now use) is
  `LogUpGadget` exactly when unmasked; `BatchShape::masks_terminals()` is
  `has_randomization_commitment && has_lookups()`, so the `terminal_mask` step is described only
  for hiding shapes. Upstream masks every proof (its offsets are zero without hiding), which
  changes every transcript and the constraints.
- **Offsets from OS entropy** (`rand`'s `SysRng`, exact rejection sampling per base coefficient)
  instead of a new `Pcs::sample_hiding_values` drawing from the hiding PCS's RNG. This avoids
  patching p3-commit and p3-fri. A seeded test PCS still gets fresh offsets on every proof, so
  hiding proofs are never reproducible.
- **p3-lookup is not patched.** The masked accumulator constraints live in `BatchLogUp`, which
  implements `p3_lookup::LookupProtocol` with only public builder API (the other methods
  delegate to `LogUpGadget`).
- **Quotient sizing is unchanged**: chunk counts are still computed with `LogUpGadget` (so
  `CommonData` computed by callers, e.g. Plonky3-recursion's circuit prover, stays valid).
  Masking drops a degree-2 constraint and keeps the last-row binding at selector times a linear
  form, so the degree is the same; a debug assertion in the prover and a unit test check it.
- **Public symbolic API unchanged.** `get_constraint_layout` / `get_symbolic_constraints` keep
  their signatures (Plonky3-recursion calls them generically over `LookupProtocol`); crate-private
  `*_with_challenges` variants take the challenge count that includes the mask, and
  `quotient_values` sizes its layout from the challenges it is handed (identical for upstream
  callers).
- No p3-security change: upstream adds a `logup-terminal-mask` term (`1/|EF|`) to p3-security's
  LogUp accounting; the fork documents it here instead (below).

Soundness: `sum_i terminal_i = sum_i bus_sum_i + gamma * sum_i d_i`, and both sums are fixed by
the permutation commitment before `gamma` is drawn, so offsets that do not cancel can hide an
unbalanced bus only at one `gamma`: **+1/|EF|** (about 2^-124 for BabyBear^4, 2^-192 for
Goldilocks^3), not boosted by grinding. Each terminal is bound to its own committed accumulator
by the last-row constraint. Hiding budget: **unchanged** (no new column, opening or opening
point; the accumulator's next-row opening at `g * zeta` already exists for the transition).

Shards: the offsets sum to zero within each proof, so every shard's terminal sum (what
`verify_batch_shared` returns) is unchanged and the global sum is still zero. A shard's own sum
is then not masked (cross-shard masking would need a shared mask); hiding + sharding is not a
supported combination anyway (the phase-2 recommit of a hiding PCS fails closed, above), and lrup
shards only non-hiding proofs.

API added: `pub mod terminal_mask` (`BatchLogUp`), `BatchShape::masks_terminals`,
`BatchProverTranscript::terminal_mask_phase` / `BatchVerifierTranscript::terminal_mask_phase`.
New dependency: `rand 0.10` (`sys_rng`), already in both lockfiles.

Tests:

- `tests/zk_lookup_terminals.rs`: non-hiding proof byte-identical to a fixture written by the
  unmodified rc.2 crate (`tests/fixtures/zk_lookup_terminals_non_hiding_rc2.postcard`, sha256
  `ff54145f...4583`); hiding proofs verify, their terminals sum to zero, change between two
  proofs of one witness under one seeded config, and differ from the unmasked bus sum; no
  candidate byte's unmasked sum matches the published terminal (upstream's test); a tampered
  terminal, an offset moved between AIRs (sum kept at zero) and the unmasked terminals are all
  rejected.
- `tests/simple.rs` (`fork_reproduces_*_compat_fixture`): the prover still writes upstream's two
  committed non-hiding fixtures byte for byte.
- `src/terminal_mask.rs`: upstream's p3-lookup gadget tests (masked binding accepted, unmasked
  terminal rejected on the last row), the unmasked gadget emits exactly `LogUpGadget`'s symbolic
  constraints, masking keeps the degree, the offset sampler, and offsets that do not sum to zero
  (injected through `prove_batch_inner`) rejected with `TerminalSumNonZero`.

## Public API added

```rust
// prover
pub fn commit_main<SC, A: BaseAir<Val<SC>>>(
    config: &SC, instances: &[StarkInstance<'_, SC, A>], prover_data: &ProverData<SC>,
) -> Result<ShardBinding<SC>, ProvingError<PcsProverError<SC>>>;
pub fn prove_batch_shared<SC, A /* as prove_batch */>(
    config: &SC, instances: &[StarkInstance<'_, SC, A>], prover_data: &ProverData<SC>,
    shared: &SharedLookupChallenges<Challenge<SC>>,
) -> Result<BatchProof<SC>, ProvingError<PcsProverError<SC>>>;

// verifier (A and SC bounds as verify_batch)
pub fn shard_binding<SC, A>(
    config: &SC, airs: &[A], proof: &BatchProof<SC>, public_values: &[Vec<Val<SC>>],
    common: &CommonData<SC>,
) -> Result<ShardBinding<SC>, BatchVerificationError<PcsError<SC>>>;
pub fn verify_batch_shared<SC, A>(
    config: &SC, airs: &[A], proof: &BatchProof<SC>, public_values: &[Vec<Val<SC>>],
    common: &CommonData<SC>, shared: &SharedLookupChallenges<Challenge<SC>>,
) -> Result<Challenge<SC>, BatchVerificationError<PcsError<SC>>>;

// shard.rs
pub struct ShardBinding<SC> {
    pub shape: BatchShape, pub degree_bits: Vec<usize>, pub main_commitment: Commitment<SC>,
    pub public_values: Vec<Vec<Val<SC>>>, pub preprocessed_commitment: Option<Commitment<SC>>,
}
impl ShardBinding<SC> {
    pub fn to_field_elements(&self, commitment_elements: impl Fn(&Commitment<SC>) -> Vec<Val<SC>>)
        -> Vec<Val<SC>>;
}
pub const SHARD_BINDING_TAG: u32;      // "SBND"
pub const SHARD_BINDING_VERSION: u32;  // 1
pub struct BusLayout { /* sorted name -> width */ }
impl BusLayout {
    pub fn from_lookups<'a, F: Field + 'a>(lookups: impl IntoIterator<Item = &'a Lookup<F>>)
        -> Result<Self, BusLayoutError>;
    pub fn buses(&self) -> impl Iterator<Item = (&str, usize)>;
    pub fn num_buses(&self) -> usize;
    pub fn max_message_width(&self) -> usize;
}
pub enum BusLayoutError { LocalLookup, BusWidthMismatch { bus, expected, actual } }
pub struct SharedLookupChallenges<EF> { pub alpha: EF, pub beta: EF, pub layout: BusLayout }
pub fn shared_lookup_domain_separator<F, EF>(
    bindings_root_len: usize, lookup_pow_bits: usize, layout: &BusLayout,
) -> DomainSeparator<FieldUnit<F>>;
pub fn sample_shared_lookup_challenges<SC>(
    config: &SC, num_shards: usize, bindings_root: &[Val<SC>], layout: BusLayout,
) -> (SharedLookupChallenges<Challenge<SC>>, Val<SC> /* pow witness */);
pub fn replay_shared_lookup_challenges<SC>(
    config: &SC, num_shards: usize, bindings_root: &[Val<SC>], layout: BusLayout,
    pow_witness: Val<SC>,
) -> Result<SharedLookupChallenges<Challenge<SC>>, BatchTranscriptFailure>;
pub fn check_shared_multiplicity_height_bound<'a, F: Field + 'a>(
    shards: impl IntoIterator<Item = (&'a [Lookups<F>], &'a [usize])>,
) -> Result<(), LookupError>;

// transcript.rs
impl BatchShape {
    pub fn shared_pattern<F, EF>(&self) -> InteractionPattern;
    pub fn shared_domain_separator<F, EF>(&self) -> DomainSeparator<FieldUnit<F>>;
}
impl BatchProverTranscript { pub fn new_shared(..); pub fn shared_lookup_phase(&mut self,
    shared, all_lookups, gadget) -> Vec<Vec<EF>>; }
impl BatchVerifierTranscript { pub fn new_shared(..); pub fn shared_lookup_phase(&mut self,
    shared, all_lookups, gadget, witness: Option<F>) -> Result<Vec<Vec<EF>>, BatchTranscriptFailure>; }

// common.rs (for lrup-recursion's private-formula `--zk` keys)
impl CommonData<SC> {
    pub fn from_airs_and_degrees_committed<A /* as from_airs_and_degrees */>(
        config: &SC, airs: &[A], trace_ext_degree_bits: &[usize],
        preprocessed_commitment: Commitment<SC>,
    ) -> Self;
}
```

**Committed common data.** `CommonData::from_airs_and_degrees_committed` builds the
common data `ProverData::from_airs_and_degrees` would, without materialising or committing any
preprocessed trace: the preprocessed metadata comes from each AIR's declared
`preprocessed_width` and the given degree bits, and the commitment is the caller's (taken as
is). The lookup folding was moved, unchanged, out of
`ProverData::from_airs_and_degrees_with_lookup_budgets` into a private `fold_lookups`, which
both call, so their lookups are identical. Purpose: lrup-recursion's private-formula leaf shape
needs only the shape of shard 0's preprocessed commitment (its value is a circuit input), and
committing an all-zero T_input skeleton of the header's height made the verifier's cost linear
in the formula's size. Nothing upstream calls the new function; upstream behaviour is unchanged.

## Protocol

```text
phase 1, shard i:   binding_i = commit_main(shard i)                 (main commitment only)
caller:             digest_i  = H(binding_i.to_field_elements(c))    (c: commitment -> field elements)
caller:             B = MerkleRoot(digest_1 .. digest_K)             (RFC 6962 left-balanced)
fork:               (pair, w) = sample_shared_lookup_challenges(config, K, B, layout)
phase 2, shard i:   proof_i   = prove_batch_shared(shard i, pair)

verifier:           binding_i = shard_binding(proof_i)               (structural checks, no PCS)
                    B, then pair = replay_shared_lookup_challenges(config, K, B, layout, w)
                    t_i = verify_batch_shared(proof_i, pair)
                    check_shared_multiplicity_height_bound(all shards);  require sum t_i == 0
```

`H`, the compression function, and the tree are the caller's (`lrup-backend-p3`), so they can
be the concrete Poseidon2 sponge and compression the aggregation tree recomputes.

### Shard transcript (`BatchShape::shared_domain_separator`)

Same protocol name (`p3-batch-stark`), version and instance label (instance count, trace widths,
preprocessed widths) as upstream. Steps, with the deviations marked:

```text
    per instance:  degree_bits               message   one extension element
    main_commitment                          message   opaque
    per instance:  public_values             public    fixed: that AIR's count
    preprocessed_commitment                  message   opaque, only with preprocessed columns
  - lookup_pow                               (upstream, when the batch declares a lookup)
  - lookup_alpha                             (upstream, challenge)
  - lookup_beta                              (upstream, challenge)
  + shared_lookup_alpha                      public    fixed: EF::DIMENSION base elements
  + shared_lookup_beta                       public    fixed: EF::DIMENSION base elements
    when the batch declares a lookup:
        permutation_commitment               message   opaque
        lookup_terminal (per lookup AIR)     message   one extension element
    constraint_challenge                     challenge one extension element
    quotient_commitment                      message   opaque
    randomization_commitment                 message   opaque, only when the PCS hides
    ood_pow                                  pow       at the configured difficulty
    zeta                                     challenge one extension element
    Begin/End opening_argument               bracket   the PCS run on the same sponge
```

The two `shared_lookup_*` steps are described whether or not the shard declares a lookup, so a
shard transcript is distinguishable from a standalone one in every case. Absorbing an extension
element's coefficients as public base-field scalars puts exactly the same elements into the
sponge as `observe_extension` (and as the circuit challenger's `observe_ext`); only the
pattern's step kind and label differ. A shard proof carries `lookup_pow_witness: None`.

Buses are laid out by `shared.layout`: bus `i` is the `i`-th name in sorted order, and
`Challenges::new(alpha, beta, layout.max_message_width(), layout.num_buses())` gives the
offsets, laid out per lookup as `[prefix[bus], beta]` as upstream.

### Cross-shard transcript (`shared_lookup_domain_separator`)

Protocol name `p3-batch-stark/SHRD` (the `"SHRD"` tag), version 1. Instance label: the bus
count, then every bus's name and width in bus order (each its own length-prefixed chunk).

```text
    shard_count     public     one base element      K, canonical (K >= 1)
    bindings_root   public     fixed: root length    B
    lookup_pow      pow        config.lookup_proof_of_work_bits()
    lookup_alpha    challenge  one extension element
    lookup_beta     challenge  one extension element
```

The grind is described at every difficulty, as upstream's lookup grind is whenever its phase
runs. Its witness is returned by `sample_shared_lookup_challenges` and must travel with the
shard proofs; `replay_shared_lookup_challenges` rejects a witness that misses the difficulty,
and pins it to zero at zero bits. Nothing is written to the wire.

### Binding encoding (`ShardBinding::to_field_elements`)

Every list is length-prefixed and every integer is a canonical field element (asserted below
the field order):

```text
    SHARD_BINDING_TAG ("SBND" as a big-endian u32), SHARD_BINDING_VERSION (1)
    n, trace_widths[0..n]
    n, public_value_counts[0..n]
    n, preprocessed_widths[0..n]
    has_preprocessed_commitment (0/1), num_lookup_instances, lookup_pow_bits,
    has_randomization_commitment (0/1), ood_pow_bits
    n, degree_bits[0..n]
    m, c(main_commitment)[0..m]
    n, then per instance: len_i, public_values[i][0..len_i]
    0                                  if no preprocessed commitment
    1, m', c(preprocessed)[0..m']      otherwise
```

`c` is the caller's commitment-to-field-elements map (for a Merkle cap: its digests, flattened).

### Mirroring in the recursive verifier

- Leaf (`verify_batch_shared_circuit`): seed the circuit challenger with
  `domain_separator_seed(&shape.shared_domain_separator::<Val, Challenge>())` instead of
  `domain_separator()`, replay the prefix as `verify_batch_circuit` does, then `observe_ext(alpha)`
  and `observe_ext(beta)` in place of `get_perm_challenges`' two samples, lay buses out in
  sorted-name order with the layout's widest payload, and continue unchanged. No lookup grind
  to replay. The leaf's `binding_digest` is `H` over the encoding above.
- Root: seed with `domain_separator_seed(&shared_lookup_domain_separator(..))`,
  observe `K`, observe `B`, check the grind if the difficulty is nonzero, sample `alpha`,
  sample `beta`.

## Soundness notes

- **Buses are numbered by name, not by first appearance.** rc.2's `lay_out_lookup_challenges`
  still numbers buses in first-appearance order within a batch and takes the bus-offset power
  from the batch's widest payload. Shards carry different AIR subsets (T_input only in shard
  0), so either rule could put one bus on different offsets in different shards, and the
  shards would never cancel. `BusLayout` sorts names and fixes the width over all shards; the
  layout must be built from the statement's AIRs (all shards), never from proofs.
- **Local buses are rejected** (`BusLayoutError::LocalLookup`, and a panic if a local lookup
  reaches the layout). Under one shared pair a local bus would take the same offset in every
  shard, so imbalances in different shards could cancel.
- **Width disagreement is rejected** across the whole layout (`BusWidthMismatch`), and every
  lookup's width must equal its bus's width in the layout. This replaces upstream's per-batch
  width assertion, which cannot see other shards.
- **The multiplicity bound is cross-shard.** Multiplicities accumulate across shards, so the
  caller must check `sum w_i * h_i < p` over all shards together
  (`check_shared_multiplicity_height_bound`). The per-batch check still runs on both sides as a
  necessary condition.
- **The phase-2 recommit must be bit-identical** to phase 1. This holds for a deterministic PCS.
  A hiding PCS draws fresh randomness per commitment, so its shard proofs would not match their
  bindings and would be rejected (fails closed). Not needed by lrup-recursion, whose inner
  proofs are not hiding.
- **Grinding moved to the cross-shard draw.** A shard transcript has no lookup grind; the one
  grind at `lookup_proof_of_work_bits` sits between `B` and the pair. One pair now serves every
  shard, so this single grind guards the whole LogUp fingerprint round, which is what the
  configuration credits it for. A shard proof must carry no lookup witness, and the verifier
  rejects one that does (`UnexpectedLookupPowWitness`), so the field stays unique.
- **Transcripts cannot be confused.** The shard pattern differs from the standalone pattern
  (different step kinds and labels in the lookup phase, present even without lookups), so the
  seeds differ: a shard proof is rejected by `verify_batch` and a standalone proof by
  `verify_batch_shared`. The cross-shard transcript has its own protocol name.
- **The binding fixes the shard's transcript prefix.** It holds the shape (hence the seed) and
  every value absorbed before the shared pair, and on the verifier side the transcript absorbs
  those values from the binding itself. `B` binds every binding in order and `K` is absorbed,
  so the pair is drawn after every shard's main commitment: no trace can adapt to it. Each
  shard absorbs the pair right after its binding, which chains its constraint challenge, `zeta`
  and the opening argument to the whole set of shards.
- **The binding encoding is injective and prefix-free.** Every list is length-prefixed, so a
  valid encoding parses uniquely and no valid encoding is a proper prefix of another. That is
  what keeps a padding-free sponge `H` collision-resistant on encodings (such a sponge collides
  on inputs differing only by a suffix within the last rate block). Injectivity also needs the
  caller's commitment map to be injective, which flattening a fixed-height cap is.
- **The tree needs no leaf/node prefixes as long as K is bound.** For a given `K` the RFC 6962
  shape is fixed, and `K` is absorbed before `B`, so presenting a different leaf list for the
  same root needs a collision in `H` or the compression function. The caller may still add
  RFC 6962's prefixes; they are part of `H`/the tree, outside the fork.
- **`verify_batch_shared` trusts the pair it is given.** The caller must derive it with
  `replay_shared_lookup_challenges` from the bindings of exactly the proofs it verifies, check
  that the shard sums add up to zero, and check the cross-shard multiplicity bound.
- **`shard_binding` is not verification.** It runs the structural checks `verify_batch` runs
  before its transcript (counts, ZK presence, degree-bit bounds, per-batch multiplicity bound,
  opened-value shapes, terminal presence, lookup-commitment presence), but not the checks inside
  the opening-argument assembly (e.g. preprocessed degree metadata) or the PCS; those run in
  `verify_batch_shared`.
- **`lookup_pow_bits` is in the binding but not in the shard pattern.** The shard transcript
  does not depend on it; the cross-shard pattern binds it. Binding it in the encoding as well is
  harmless.

## Tests (`tests/shared.rs`)

Upstream's global-lookup AIRs from `tests/simple.rs` (multiplication sender, Fibonacci
receiver with a preprocessed column) and `tests/common/config.rs`, one AIR per shard:

- the two shards verify only jointly: each terminal sum is nonzero, they cancel;
- `shard_binding(proof)` equals the `commit_main` binding, and phase 1 run twice is identical;
- the binding encoding is tagged and every field reaches it;
- a shard proof is rejected by `verify_batch` (also with a canonical witness added), a
  standalone proof by `verify_batch_shared` (also with its witness removed);
- a wrong `alpha` or `beta`, a wrong root, swapped shards, or a wrong `K` is rejected;
- the cross-shard grind round-trips at 8 bits, a bad witness is rejected, and a nonzero witness
  at zero bits is rejected;
- standalone and shard domain separators differ, with and without lookups;
- `BusLayout` rejects a local bus and a width mismatch, and numbers buses by name;
- the multiplicity bound is taken across shards.
