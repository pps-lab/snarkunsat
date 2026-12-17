import Soundness.V4.Model.Constraints
import Soundness.V4.Model.Buses

/-!
# Valid sharded traces

`ValidShardedTrace m n L Φ tr`: what an accepting sharded verifier
(`verify_sharded_parts`, `lrup-backend-p3/src/sharded.rs`) establishes about the shards'
traces, modulo the cryptographic steps (FRI/DEEP/ALI, and LogUp's rational identity),
which belong to a separate end-to-end statement.

It has five kinds of fields:

1. **the layout `shard_specs` derives** from the certificate's `id_end`s and the public
   clause count — contiguity from `n`, `is_final` on the last shard only, `T_input` in
   shard `0` only — and the publics each shard's AIRs are run with (`build_pvs`);
2. **public-input and shape facts** the verifier checks: `id_end < 2^29` (`MAX_ID`),
   `2m < p`, clause lengths `< p`, and trace heights `1 ≤ 2^{degree_bits} ≤ 2^32`;
3. **the preprocessed tables**: `T_input` encodes `Φ`, each `T_range` lists `0 … 2^20-1`;
4. **every shard satisfies its local constraints** (`DerivedOK`, `HintOK`, `ConflictOK`);
5. **global bus balance in `F`** over all shards, and the cross-shard multiplicity bound.
-/

namespace Soundness.V4.Model

open Soundness.Model (F goldilocks Formula)

/-- A valid sharded trace for the formula `Φ` (with `n = |Φ|` clauses), `L` derived lines
after the input clauses (so the terminal line is `n + L`), and the variable bound `m`. -/
structure ValidShardedTrace (m n L : ℕ) (Φ : Formula) (tr : ShardedTrace) : Prop where
  clauseCount : Φ.length = n
  -- 1. The layout (`shard_specs`) and the publics (`build_pvs`)
  /-- `shard_specs` panics on an empty shard list. -/
  numSegs_pos : 0 < tr.numSegs
  /-- `shard_specs`: `id_end < MAX_ID = 2^29`, for every shard. -/
  idEnds_lt : ∀ k, k < tr.numSegs → tr.idEnds k < 2 ^ 29
  /-- `shard_specs`: `id_end ≥ id_start`, for every shard. -/
  idEnds_ge : ∀ k, k < tr.numSegs → shardStart n tr.idEnds k ≤ tr.idEnds k
  /-- The last shard ends at the terminal line `n + L`. -/
  idEnds_last : tr.idEnds (tr.numSegs - 1) = n + L
  /-- `id_start` is derived by the verifier: `n` for shard `0` (from the public clause
  count, never read from the proof), one past the previous `id_end` otherwise. -/
  pub_idStart : ∀ k, k < tr.numSegs → (tr.seg k).idStart = (shardStart n tr.idEnds k : F)
  pub_idEnd : ∀ k, k < tr.numSegs → (tr.seg k).idEnd = (tr.idEnds k : F)
  /-- `is_final` is `1` on the last shard and `0` on every other (`F::from_bool`). -/
  pub_isFinal : ∀ k, k < tr.numSegs → (tr.seg k).isFinal = if k + 1 = tr.numSegs then 1 else 0
  /-- `T_input` is an instance of shard `0` and of no other (`with_input: i == 0`). -/
  inputPlacement : ∀ k, k < tr.numSegs → ((tr.seg k).input.isSome ↔ k = 0)
  -- 2. Public-input and shape facts
  /-- `2m < p`: the literal encoding is injective and negation-reversing. -/
  varBound : 2 * m < goldilocks
  /-- Every input clause has fewer than `p` literals (without it a clause of `p + 2` literals wraps `T_input`'s `pos` column). -/
  formulaBound : ∀ C ∈ Φ, C.length < goldilocks
  /-- Trace heights are `2^{degree_bits}` with `degree_bits ≤ 32` (Goldilocks'
  two-adicity). -/
  heightBound : ∀ k, k < tr.numSegs →
    (1 ≤ (tr.seg k).derived.height ∧ (tr.seg k).derived.height ≤ 2 ^ 32) ∧
    (1 ≤ (tr.seg k).hint.height ∧ (tr.seg k).hint.height ≤ 2 ^ 32) ∧
    (1 ≤ (tr.seg k).conflict.height ∧ (tr.seg k).conflict.height ≤ 2 ^ 32)
  -- 3. The preprocessed tables
  encodes : ∀ k, k < tr.numSegs → ∀ T, (tr.seg k).input = some T → EncodesFormula T Φ
  rngRange : ∀ k, k < tr.numSegs → RngIsRange (tr.seg k).rng
  -- 4. Every shard satisfies its local constraints
  derivedOK : ∀ k, k < tr.numSegs →
    DerivedOK (tr.seg k).derived (tr.seg k).idStart (tr.seg k).idEnd (tr.seg k).isFinal
  hintOK : ∀ k, k < tr.numSegs → HintOK (tr.seg k).hint (tr.seg k).idStart (tr.seg k).idEnd
  conflictOK : ∀ k, k < tr.numSegs →
    ConflictOK (tr.seg k).conflict (tr.seg k).idStart (tr.seg k).idEnd
  -- 5. Global bus balance, and the cross-shard multiplicity bound
  /-- `check_shared_multiplicity_height_bound`: `Σ w_i h_i < p` over every AIR of every
  shard. -/
  multBound : ∑ k ∈ Finset.range tr.numSegs, (tr.seg k).queryWeight < goldilocks
  copyBalanced : BusBalanced tr.numSegs (fun k => (tr.seg k).copyProvide)
    (fun k => (tr.seg k).copyConsume)
  memBalanced : BusBalanced tr.numSegs (fun k => (tr.seg k).memProvide)
    (fun k => (tr.seg k).memConsume)
  rngBalanced : BusBalanced tr.numSegs (fun k => (tr.seg k).rngProvide)
    (fun k => (tr.seg k).rngConsume)

end Soundness.V4.Model
