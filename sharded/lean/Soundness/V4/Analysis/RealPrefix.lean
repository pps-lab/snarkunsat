import Soundness.V4.Analysis.Basic

/-!
# The real region of a witness table is a prefix, and how it ends

Every v4 witness table carries an `is_real` column with the same three constraints:
booleanity, `is_real[0] = 1`, and the monotonicity transition
`(1 - is_real[i]) · is_real[i+1] = 0` (D5/H6/C6, first conjunct).  `real_prefix` solves
them: `is_real` is `1` exactly on some prefix `[0, R)` with `R ≥ 1`.

The end of that prefix is pinned by a pair of constraints of the shape
`(is_real[i] - is_real[i+1]) · g₁(i) = 0` (transition) and
`is_real[N-1] · g₂(N-1) = 0` (last row): `prefix_end` reads off that either the region
stops strictly inside the table and `g₁` vanishes at its last row, or it fills the table
and `g₂` vanishes there.  D6/D7, H9 and C7/C8 are all of this shape.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F)

/-- **The real region is a prefix.** -/
theorem real_prefix {N : ℕ} {re : ℕ → F} (hN : 1 ≤ N)
    (hbool : ∀ i, i < N → re i * (re i - 1) = 0) (h0 : re 0 - 1 = 0)
    (hmono : ∀ i, i + 1 < N → (1 - re i) * re (i + 1) = 0) :
    ∃ R, 1 ≤ R ∧ R ≤ N ∧ ∀ i, i < N → ((re i = 1 ↔ i < R) ∧ (R ≤ i → re i = 0)) := by
  have hex : ∃ R, R = N ∨ (R < N ∧ re R ≠ 1) := ⟨N, Or.inl rfl⟩
  classical
  let R := Nat.find hex
  have hRspec : R = N ∨ (R < N ∧ re R ≠ 1) := Nat.find_spec hex
  have hRmin : ∀ i, i < R → ¬ (i = N ∨ (i < N ∧ re i ≠ 1)) := fun i hi => Nat.find_min hex hi
  have hRN : R ≤ N := by
    rcases hRspec with h | h
    · exact h.le
    · exact h.1.le
  have hone : ∀ i, i < R → re i = 1 := by
    intro i hi
    have := hRmin i hi
    by_contra hne
    exact this (Or.inr ⟨by omega, hne⟩)
  have hR1 : 1 ≤ R := by
    by_contra h0'
    have hR0 : R = 0 := by omega
    rcases hRspec with h | h
    · omega
    · exact h.2 (by rw [hR0]; exact (sub_eq_zero.mp h0))
  have hzero : ∀ d, R + d < N → re (R + d) = 0 := by
    intro d
    induction d with
    | zero =>
        intro hd
        rcases hRspec with h | h
        · omega
        · rcases bit_of_bool (hbool R (by omega)) with h' | h'
          · simpa using h'
          · exact absurd h' h.2
    | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have := hmono (R + d) (by omega)
        rw [hprev, sub_zero, one_mul] at this
        rw [← add_assoc]; exact this
  refine ⟨R, hR1, hRN, fun i hi => ⟨⟨fun h => ?_, hone i⟩, fun h => ?_⟩⟩
  · by_contra hge
    have := hzero (i - R) (by omega)
    rw [show R + (i - R) = i by omega, h] at this
    exact one_ne_zero this
  · have := hzero (i - R) (by omega)
    rwa [show R + (i - R) = i by omega] at this

/-- **How the real region ends.**  Under the transition / last-row pair
`(re i - re (i+1)) · g₁ i = 0` and `re (N-1) · g₂ (N-1) = 0`, either the region stops inside
the table and `g₁` vanishes at its last row, or it fills the table and `g₂` vanishes at the
last row. -/
theorem prefix_end {N R : ℕ} {re g₁ g₂ : ℕ → F} (hR : 1 ≤ R) (hRN : R ≤ N)
    (hre : ∀ i, i < N → ((re i = 1 ↔ i < R) ∧ (R ≤ i → re i = 0)))
    (htr : ∀ i, i + 1 < N → (re i - re (i + 1)) * g₁ i = 0)
    (hlast : re (N - 1) * g₂ (N - 1) = 0) :
    (R < N ∧ g₁ (R - 1) = 0) ∨ (R = N ∧ g₂ (N - 1) = 0) := by
  rcases Nat.lt_or_ge R N with hlt | hge
  · left
    refine ⟨hlt, ?_⟩
    have h := htr (R - 1) (by omega)
    rw [(hre (R - 1) (by omega)).1.2 (by omega),
      (hre (R - 1 + 1) (by omega)).2 (by omega)] at h
    simpa using h
  · right
    have hRN' : R = N := le_antisymm hRN hge
    refine ⟨hRN', ?_⟩
    have h := hlast
    rw [(hre (N - 1) (by omega)).1.2 (by omega)] at h
    simpa using h

end Soundness.V4.Analysis
