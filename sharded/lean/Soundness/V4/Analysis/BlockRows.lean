import Soundness.V4.Analysis.Block
import Soundness.Analysis.FilterRangeEqRange

/-!
# A block of a witness table, with its `pos` ramp and its closing flags

`block_of_key` packaged with what every caller needs next: the closing flag `e` vanishes
inside the block and is `1` on its last row (given that the real region's last row closes,
which D6/H9/C7 provide), and the `pos` column — anchored at `1` on row `0` and after every
closing row, stepping by one across every other row (D2/H2/C3, all ungated) — reads
`1, 2, …` along the block.

Also here: the list form of a selection that is one block, `List.range' s (t - s + 1)`.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F)

/-- **A block, with its positions and closing flags.** -/
theorem block_rows {N R : ℕ} {e pos : ℕ → F} {κ : ℕ → ℕ} (hRN : R ≤ N)
    (he : ∀ i, i < N → e i = 0 ∨ e i = 1) (heR : e (R - 1) = 1)
    (hκ0 : ∀ i, i + 1 < R → e i = 0 → κ (i + 1) = κ i)
    (hκ1 : ∀ i, i + 1 < R → e i = 1 → κ i < κ (i + 1))
    (hpos0 : pos 0 = 1) (hposR : ∀ i, i + 1 < N → e i = 1 → pos (i + 1) = 1)
    (hposS : ∀ i, i + 1 < N → e i = 0 → pos (i + 1) = pos i + 1)
    {r0 : ℕ} (hr0 : r0 < R) :
    ∃ s t, s ≤ r0 ∧ r0 ≤ t ∧ t < R ∧
      (∀ r, r < R → (κ r = κ r0 ↔ s ≤ r ∧ r ≤ t)) ∧
      (∀ q, s + q ≤ t → pos (s + q) = ((q + 1 : ℕ) : F)) ∧
      (∀ q, s + q ≤ t → e (s + q) = if q = t - s then 1 else 0) ∧
      (s = 0 ∨ e (s - 1) = 1) := by
  obtain ⟨s, t, hs, ht, htR, hiff, htc, hzero, hsc⟩ :=
    block_of_key (e := e) (κ := κ) (fun i hi => he i (by omega)) hκ0 hκ1 hr0
  have het : e t = 1 := by
    rcases Nat.lt_or_ge (t + 1) R with h | h
    · exact htc h
    · rw [show t = R - 1 by omega]; exact heR
  have hposs : pos s = 1 := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h]; exact hpos0
    · have := hposR (s - 1) (by omega) (hsc h)
      rwa [show s - 1 + 1 = s by omega] at this
  refine ⟨s, t, hs, ht, htR, hiff,
    ramp_in_block hzero (fun r _ hr hr0 => hposS r (by omega) hr0) hposs, ?_, ?_⟩
  · intro q hq
    split_ifs with h
    · rw [show s + q = t by omega]; exact het
    · exact hzero (s + q) (by omega) (by omega)
  · rcases Nat.eq_zero_or_pos s with h | h
    · exact Or.inl h
    · exact Or.inr (hsc h)

/-- A selection holding exactly on `[s, t]` filters `List.range N` to
`List.range' s (t - s + 1)`. -/
theorem filter_range_block {p : ℕ → Bool} {N s t : ℕ} (hst : s ≤ t) (htN : t < N)
    (h : ∀ r, r < N → (p r = true ↔ s ≤ r ∧ r ≤ t)) :
    (List.range N).filter p = List.range' s (t - s + 1) :=
  Soundness.Analysis.filter_range_eq_range' (by omega) fun r hr => by
    rw [h r hr]; omega

end Soundness.V4.Analysis
