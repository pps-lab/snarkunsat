import Soundness.V4.Analysis.SegmentShape
import Soundness.Analysis.StepCountHits

/-!
# The conflict copy of a line, read off the concatenated shards

For a line `j` with owner shard `k`: C1's ramp passes through `j` on a real row (the real
region of `T_conflict` ends at line `idEnds k` by C8), the real rows of line `j` are one
block (`conflict_block`), and no other shard has a real row of line `j`
(`conflict_line_owner`).  So `conflictRows tr j` is one block of shard `k`: exactly one
conflict copy per line, with `pos = q + 1`, `last` on its last row only, and constant `h`.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F Formula goldilocks)
open Soundness.Analysis (stepCount stepCount_hits)
open Soundness.V4.Model

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- The conflict copy of line `j`: `P` consecutive rows of shard `k` starting at `s`. -/
structure ConflictCopy (tr : ShardedTrace) (k j s P : ℕ) : Prop where
  pos_P : 1 ≤ P
  fits : s + P ≤ (tr.seg k).conflict.height
  rows : conflictRows tr j = (List.range P).map fun q => (k, s + q)
  real : ∀ q, q < P → (tr.seg k).conflict.isReal (s + q) = 1
  line : ∀ q, q < P → (tr.seg k).conflict.line (s + q) = (j : F)
  pos : ∀ q, q < P → (tr.seg k).conflict.pos (s + q) = ((q + 1 : ℕ) : F)
  last : ∀ q, q < P → (tr.seg k).conflict.last (s + q) = if q = P - 1 then 1 else 0
  h : ∀ q, q < P → (tr.seg k).conflict.h (s + q) = (tr.seg k).conflict.h s

/-- **The conflict copy of a line.** -/
theorem conflict_line_structure (hv : ValidShardedTrace m n L Φ tr) {j k : ℕ}
    (hk : k < tr.numSegs) (hj1 : shardStart n tr.idEnds k ≤ j) (hj2 : j ≤ tr.idEnds k) :
    ∃ s P, ConflictCopy tr k j s P := by
  have hp := goldilocks_gt
  obtain ⟨-, -, ⟨hC1, hC⟩⟩ := hv.heightBound k hk
  have hok := seg_conflictOK hv hk
  have hb := hv.idEnds_lt k hk
  set a := shardStart n tr.idEnds k
  set T := (tr.seg k).conflict with hT
  have hTh : T.height = (tr.seg k).conflict.height := rfl
  obtain ⟨R, hR1, hRN, hre, hramp, hlast, hend⟩ := conflict_shape hok hC1 hC
    (hv.idEnds_ge k hk) hb
  obtain ⟨r0, hr0, hsc0⟩ : ∃ r0, r0 < R ∧ stepCount T.last r0 = j - a := by
    rcases Nat.lt_or_ge (j - a) (stepCount T.last (R - 1)) with h | h
    · obtain ⟨r, hr, hrc, -⟩ := stepCount_hits _ _ _ h
      exact ⟨r, by omega, hrc⟩
    · exact ⟨R - 1, by omega, by omega⟩
  have hline0 : T.line r0 = (j : F) := by
    rw [(hramp r0 (by omega)).1, hsc0, show a + (j - a) = j by omega]
  obtain ⟨s, t, hs, ht, htR, hiff, hpos, hlst, hh⟩ :=
    conflict_block hok hC (hv.idEnds_ge k hk) hb hRN hre hramp hlast hr0
  rw [hline0] at hiff
  have hloc : ((List.range T.height).filter fun r =>
      decide (T.isReal r = 1 ∧ T.line r = (j : F))) = List.range' s (t - s + 1) :=
    filter_range_block (by omega) (by omega) fun r hr => by
      rw [decide_eq_true_iff]; exact hiff r hr
  refine ⟨s, t - s + 1, by omega, by omega, ?_, fun q hq => ?_, fun q hq => ?_,
    fun q hq => hpos q (by omega), fun q hq => ?_, fun q hq => hh (s + q) (by omega) (by omega)⟩
  · rw [conflictRows, filter_allRows_single (k0 := k) hk, hloc, List.range'_eq_map_range,
      List.map_map]
    · rfl
    · intro k' hk' hne r hr
      simp only [decide_eq_false_iff_not, not_and]
      intro hre' hl
      exact hne (conflict_line_owner hv hk hj1 hj2 hk' hr hre' hl)
  · exact ((hiff (s + q) (by omega)).2 ⟨by omega, by omega⟩).1
  · exact ((hiff (s + q) (by omega)).2 ⟨by omega, by omega⟩).2
  · rw [hlst q (by omega)]
    by_cases h : q = t - s
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

end Soundness.V4.Analysis
