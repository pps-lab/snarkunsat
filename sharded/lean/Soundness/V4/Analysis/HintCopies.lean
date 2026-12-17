import Soundness.V4.Analysis.SegmentShape
import Soundness.Analysis.StepCountHits
import Soundness.Analysis.StepCountMono

/-!
# The hint copies of a line, read off the concatenated shards

For a line `j ∈ [n, n + L]` with owner shard `k`:

* the line has `K ≥ 1` copies and `chainLen tr j = K` (`hint_line_block`, and the selection
  lives in shard `k` by `hint_line_owner`);
* every real hint row of line `j`, in any shard, is in shard `k` and has `hidx ∈ [1, K]`;
* for each `i ∈ [1, K]`, `hintCopyRows tr j i` is one block `(k, s), …, (k, s + P - 1)` of real
  rows with `pos = q + 1`, `last` only on the last row, constant `h`, and exactly one
  `is_unit` row (`hint_copy_block`, `hint_unit_unique`).

This is the H8/H4 structure of the hint copies, across shards.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F Formula goldilocks)
open Soundness.Analysis (stepCount stepCount_hits stepCount_mono)
open Soundness.V4.Model

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- A copy of line `j`: `P` consecutive rows of shard `k` starting at `s`. -/
structure HintCopy (tr : ShardedTrace) (k j i s P : ℕ) : Prop where
  pos_P : 1 ≤ P
  fits : s + P ≤ (tr.seg k).hint.height
  rows : hintCopyRows tr j i = (List.range P).map fun q => (k, s + q)
  real : ∀ q, q < P → (tr.seg k).hint.isReal (s + q) = 1
  line : ∀ q, q < P → (tr.seg k).hint.line (s + q) = (j : F)
  hidx : ∀ q, q < P → (tr.seg k).hint.hidx (s + q) = (i : F)
  pos : ∀ q, q < P → (tr.seg k).hint.pos (s + q) = ((q + 1 : ℕ) : F)
  last : ∀ q, q < P → (tr.seg k).hint.last (s + q) = if q = P - 1 then 1 else 0
  h : ∀ q, q < P → (tr.seg k).hint.h (s + q) = (tr.seg k).hint.h s
  unit : ∃ qu, qu < P ∧ (tr.seg k).hint.isUnit (s + qu) = 1 ∧
    ∀ q, q < P → q ≠ qu → (tr.seg k).hint.isUnit (s + q) = 0

/-- **The hint copies of a line.** -/
theorem hint_line_structure (hv : ValidShardedTrace m n L Φ tr) {j k : ℕ}
    (hk : k < tr.numSegs) (hj1 : shardStart n tr.idEnds k ≤ j) (hj2 : j ≤ tr.idEnds k) :
    ∃ K, 1 ≤ K ∧ K ≤ (tr.seg k).hint.height ∧ chainLen tr j = K ∧
      (∀ k' r, k' < tr.numSegs → r < (tr.seg k').hint.height →
        (tr.seg k').hint.isReal r = 1 → (tr.seg k').hint.line r = (j : F) →
        k' = k ∧ 1 ≤ ((tr.seg k').hint.hidx r).val ∧ ((tr.seg k').hint.hidx r).val ≤ K) ∧
      (∀ i, 1 ≤ i → i ≤ K → ∃ s P, HintCopy tr k j i s P) := by
  have hp := goldilocks_gt
  obtain ⟨-, ⟨hH1, hH⟩, -⟩ := hv.heightBound k hk
  have hok := seg_hintOK hv hk
  have hb := hv.idEnds_lt k hk
  set a := shardStart n tr.idEnds k
  set T := (tr.seg k).hint with hT
  obtain ⟨R, hR1, hRN, hre, hramp, hlast, hend⟩ := hint_shape hok hH1 hH
    (hv.idEnds_ge k hk) hb
  -- a real row of line `j`
  obtain ⟨r0, hr0, hsc0⟩ : ∃ r0, r0 < R ∧ stepCount (hintDelta T) r0 = j - a := by
    rcases Nat.lt_or_ge (j - a) (stepCount (hintDelta T) (R - 1)) with h | h
    · obtain ⟨r, hr, hrc, -⟩ := stepCount_hits _ _ _ h
      exact ⟨r, by omega, hrc⟩
    · exact ⟨R - 1, by omega, by omega⟩
  have hline0 : T.line r0 = (j : F) := by
    rw [(hramp r0 (by omega)).1, hsc0, show a + (j - a) = j by omega]
  obtain ⟨u, w, hu, hw, hwR, hsel, hcount, hrange, hhits⟩ :=
    hint_line_block hok hH (hv.idEnds_ge k hk) hb hRN hre hramp hlast hr0
  rw [hline0] at hsel hcount
  have howner : ∀ k' r, k' < tr.numSegs → r < (tr.seg k').hint.height →
      (tr.seg k').hint.isReal r = 1 → (tr.seg k').hint.line r = (j : F) → k' = k :=
    fun k' r hk' hr hre' hl => hint_line_owner hv hk hj1 hj2 hk' hr hre' hl
  refine ⟨(T.hidx w).val, (hrange w (by omega) le_rfl).1,
    by have := (hint_hidx hok hH w (by omega)).2; omega, ?_, ?_, ?_⟩
  · -- `chainLen` is the local count
    rw [chainLen, filter_allRows_single (k0 := k) hk, List.length_map, hcount]
    intro k' hk' hne r hr
    simp only [decide_eq_false_iff_not, not_and]
    intro hre' hl _
    exact hne (howner k' r hk' hr hre' hl)
  · intro k' r hk' hr hre' hl
    obtain rfl := howner k' r hk' hr hre' hl
    obtain ⟨h1, h2⟩ := (hsel r hr).1 ⟨hre', hl⟩
    exact ⟨rfl, hrange r h1 h2⟩
  · intro i hi1 hi2
    obtain ⟨r1, hr1u, hr1w, hr1i⟩ := hhits i hi1 hi2
    have hr1R : r1 < R := by omega
    obtain ⟨hre1, hl1⟩ := (hsel r1 (by omega)).2 ⟨hr1u, hr1w⟩
    have hx1 : T.hidx r1 = (i : F) := by
      rw [← hr1i, ZMod.natCast_zmod_val]
    obtain ⟨s, t, hs, ht, htR, hiff, hpos, hlst, hh, hsc⟩ :=
      hint_copy_block hok hH (hv.idEnds_ge k hk) hb hRN hre hramp hlast hr1R
    rw [hl1, hx1] at hiff
    have hzero : ∀ r, s ≤ r → r < t → T.last r = 0 := by
      intro r h1 h2
      have := hlst (r - s) (by omega)
      rwa [show s + (r - s) = r by omega, ite_eq_right (by omega)] at this
    have hlt : T.last t = 1 := by
      have := hlst (t - s) (by omega)
      rwa [show s + (t - s) = t by omega, ite_eq_left rfl] at this
    have hrealb : ∀ r, s ≤ r → r ≤ t → T.isReal r = 1 :=
      fun r h1 h2 => (hre r (by omega)).1.2 (by omega)
    obtain ⟨u', hu1, hu2, huu, huniq⟩ := hint_unit_unique hok (by omega) hrealb hzero hlt hsc
      (by omega)
    have hloc : ((List.range T.height).filter fun r =>
        decide (T.isReal r = 1 ∧ T.line r = (j : F) ∧ T.hidx r = (i : F))) =
        List.range' s (t - s + 1) :=
      filter_range_block (by omega) (by omega) fun r hr => by
        rw [decide_eq_true_iff]; exact hiff r hr
    have hTh : T.height = (tr.seg k).hint.height := rfl
    refine ⟨s, t - s + 1, ⟨by omega, by omega, ?_, fun q hq => ?_, fun q hq => ?_,
      fun q hq => ?_, fun q hq => hpos q (by omega), fun q hq => ?_,
      fun q hq => hh (s + q) (by omega) (by omega), u' - s, by omega, ?_, ?_⟩⟩
    · rw [hintCopyRows, filter_allRows_single (k0 := k) hk, hloc, List.range'_eq_map_range,
        List.map_map]
      · rfl
      · intro k' hk' hne r hr
        simp only [decide_eq_false_iff_not, not_and]
        intro hre' hl _
        exact hne (howner k' r hk' hr hre' hl)
    · exact ((hiff (s + q) (by omega)).2 ⟨by omega, by omega⟩).1
    · exact ((hiff (s + q) (by omega)).2 ⟨by omega, by omega⟩).2.1
    · exact ((hiff (s + q) (by omega)).2 ⟨by omega, by omega⟩).2.2
    · rw [hlst q (by omega)]
      by_cases h : q = t - s
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    · rw [show s + (u' - s) = u' by omega]; exact huu
    · intro q hq hne
      rcases bit_of_bool (hok.bool_isUnit (s + q) (by omega)) with h | h
      · exact h
      · exact absurd (huniq (s + q) (by omega) (by omega) h) (by omega)

end Soundness.V4.Analysis
