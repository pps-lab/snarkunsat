import Soundness.V4.Model.Valid

/-!
# The shard layout `shard_specs` derives

The shards' id ranges `[shardStart k, idEnds k]` are non-empty (`id_end ≥ id_start`),
contiguous (`shardStart (k+1) = idEnds k + 1`), start at `n`, end at `n + L`, and stay below
`2^29`.  Consequently they partition `[n, n + L]`: every line has exactly one owner shard
(`owner_exists`, `owner_unique`), and only the last shard is final.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F Formula)
open Soundness.V4.Model

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- `is_final` of shard `k`, as a natural number. -/
def finalNat (S k : ℕ) : ℕ := if k + 1 = S then 1 else 0

theorem finalNat_le (S k : ℕ) : finalNat S k ≤ 1 := by unfold finalNat; split_ifs <;> omega

theorem shardStart_zero (idEnds : ℕ → ℕ) : shardStart n idEnds 0 = n := by simp [shardStart]

theorem shardStart_succ (idEnds : ℕ → ℕ) (k : ℕ) :
    shardStart n idEnds (k + 1) = idEnds k + 1 := by simp [shardStart]

/-- The publics of shard `k` as casts of naturals. -/
theorem seg_isFinal (hv : ValidShardedTrace m n L Φ tr) {k : ℕ} (hk : k < tr.numSegs) :
    (tr.seg k).isFinal = ((finalNat tr.numSegs k : ℕ) : F) := by
  rw [hv.pub_isFinal k hk, finalNat]; split_ifs <;> simp

/-- Every shard starts at or after `n`. -/
theorem n_le_start (hv : ValidShardedTrace m n L Φ tr) :
    ∀ k, k < tr.numSegs → n ≤ shardStart n tr.idEnds k := by
  intro k
  induction k with
  | zero => intro _; rw [shardStart_zero]
  | succ k ih =>
      intro hk
      have := ih (by omega)
      have := hv.idEnds_ge k (by omega)
      rw [shardStart_succ]; omega

/-- An earlier shard ends before a later one starts. -/
theorem end_lt_start (hv : ValidShardedTrace m n L Φ tr) {k : ℕ} :
    ∀ k', k < k' → k' < tr.numSegs → tr.idEnds k < shardStart n tr.idEnds k' := by
  intro k' hkk'
  induction k' with
  | zero => omega
  | succ k' ih =>
      intro hk'
      rw [shardStart_succ]
      rcases Nat.lt_or_ge k k' with h | h
      · have := ih h (by omega)
        have := hv.idEnds_ge k' (by omega)
        omega
      · have : k = k' := by omega
        subst this; omega

/-- Every shard ends at or before the terminal line. -/
theorem end_le_last (hv : ValidShardedTrace m n L Φ tr) {k : ℕ} (hk : k < tr.numSegs) :
    tr.idEnds k ≤ n + L := by
  rcases Nat.lt_or_ge k (tr.numSegs - 1) with h | h
  · have h1 := end_lt_start hv (tr.numSegs - 1) h (by omega)
    have h2 := hv.idEnds_ge (tr.numSegs - 1) (by omega)
    have h3 := hv.idEnds_last
    omega
  · have : k = tr.numSegs - 1 := by omega
    subst this; rw [hv.idEnds_last]

/-- Every line of `[n, n + L]` has an owner shard. -/
theorem owner_exists (hv : ValidShardedTrace m n L Φ tr) {j : ℕ} (hj1 : n ≤ j)
    (hj2 : j ≤ n + L) :
    ∃ k, k < tr.numSegs ∧ shardStart n tr.idEnds k ≤ j ∧ j ≤ tr.idEnds k := by
  classical
  have hS := hv.numSegs_pos
  have hex : ∃ k, k < tr.numSegs ∧ j ≤ tr.idEnds k :=
    ⟨tr.numSegs - 1, by omega, by rw [hv.idEnds_last]; exact hj2⟩
  let k := Nat.find hex
  obtain ⟨hk, hjk⟩ := Nat.find_spec hex
  refine ⟨k, hk, ?_, hjk⟩
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [h, shardStart_zero]; exact hj1
  · have hmin := Nat.find_min hex (show k - 1 < k by omega)
    have : ¬ j ≤ tr.idEnds (k - 1) := fun h' => hmin ⟨by omega, h'⟩
    rw [show k = (k - 1) + 1 by omega, shardStart_succ]
    omega

/-- A line has at most one owner shard. -/
theorem owner_unique (hv : ValidShardedTrace m n L Φ tr) {j k k' : ℕ} (hk : k < tr.numSegs)
    (hk' : k' < tr.numSegs) (h1 : shardStart n tr.idEnds k ≤ j) (h2 : j ≤ tr.idEnds k)
    (h1' : shardStart n tr.idEnds k' ≤ j) (h2' : j ≤ tr.idEnds k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := end_lt_start hv k' h hk'; omega
  · exact h
  · have := end_lt_start hv (k := k') k h hk; omega

/-- The terminal line `n + L` is owned by the last shard. -/
theorem owner_last (hv : ValidShardedTrace m n L Φ tr) {k : ℕ} (hk : k < tr.numSegs)
    (h2 : n + L ≤ tr.idEnds k) : k + 1 = tr.numSegs := by
  by_contra hne
  have := end_lt_start hv (tr.numSegs - 1) (show k < tr.numSegs - 1 by omega)
    (by have := hv.numSegs_pos; omega)
  have h2 := hv.idEnds_ge (tr.numSegs - 1) (by have := hv.numSegs_pos; omega)
  have h3 := hv.idEnds_last
  omega

end Soundness.V4.Analysis
