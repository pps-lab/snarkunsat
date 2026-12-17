import Soundness.V4.Model.ReadOff
import Mathlib.Data.List.Basic

/-!
# Selecting rows of the concatenated shards

The read-off filters `allRows`, the rows of all shards in order.  Two facts make it
tractable: membership in `allRows` is "a shard index below `numSegs` and a row below that
shard's height", and a filter that rejects every row outside shard `k0` is the filter of
shard `k0`'s own rows, tagged with `k0`.  The latter is how a line's global read-off is
reduced to its owner shard.
-/

namespace Soundness.V4.Analysis

open Soundness.V4.Model

/-- Membership in the concatenation. -/
theorem mem_allRows {tr : ShardedTrace} {height : Segment → ℕ} {x : ℕ × ℕ} :
    x ∈ allRows tr height ↔ x.1 < tr.numSegs ∧ x.2 < height (tr.seg x.1) := by
  obtain ⟨k, r⟩ := x
  simp only [allRows, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k', hk', r', hr', h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hk', hr'⟩
  · rintro ⟨hk, hr⟩
    exact ⟨k, hk, r, hr, rfl⟩

/-- A flat-map over `range N` whose pieces vanish except at `k0` is that piece. -/
theorem flatMap_range_single {β : Type} {g : ℕ → List β} {N k0 : ℕ} (hk0 : k0 < N)
    (hg : ∀ k, k < N → k ≠ k0 → g k = []) : (List.range N).flatMap g = g k0 := by
  induction N with
  | zero => omega
  | succ N ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rcases Nat.lt_or_ge k0 N with h | h
      · rw [ih h (fun k hk hne => hg k (by omega) hne), hg N (by omega) (by omega),
          List.append_nil]
      · have hk : k0 = N := by omega
        subst hk
        have : (List.range k0).flatMap g = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro k hk
          exact hg k (by simp at hk; omega) (by simp at hk; omega)
        rw [this, List.nil_append]

/-- **A selection inside one shard.**  If the predicate rejects every row of every other
shard, filtering the concatenation is filtering shard `k0`'s rows. -/
theorem filter_allRows_single {tr : ShardedTrace} {height : Segment → ℕ}
    {p : ℕ × ℕ → Bool} {k0 : ℕ} (hk0 : k0 < tr.numSegs)
    (hp : ∀ k, k < tr.numSegs → k ≠ k0 → ∀ r, r < height (tr.seg k) → p (k, r) = false) :
    (allRows tr height).filter p =
      ((List.range (height (tr.seg k0))).filter fun r => p (k0, r)).map fun r => (k0, r) := by
  rw [allRows, List.filter_flatMap]
  rw [flatMap_range_single (k0 := k0) hk0]
  · rw [List.filter_map]; rfl
  · intro k hk hne
    rw [List.filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro r hr
    simp only [Function.comp_apply, Bool.not_eq_true]
    exact hp k hk hne r (by simpa using hr)

/-- **An empty selection.** -/
theorem filter_allRows_nil {tr : ShardedTrace} {height : Segment → ℕ} {p : ℕ × ℕ → Bool}
    (hp : ∀ k, k < tr.numSegs → ∀ r, r < height (tr.seg k) → p (k, r) = false) :
    (allRows tr height).filter p = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  rw [mem_allRows] at hx
  simp only [Bool.not_eq_true]
  exact hp x.1 hx.1 x.2 hx.2

end Soundness.V4.Analysis
