import Soundness.Analysis.StepCountSucc

/-!
# The discrete intermediate value theorem for a ramp

A ramp that has advanced past `d` by row `R` passed *through* `d`: there is a row where
the count is exactly `d` and the bit column is `1`.  That row is the witness every
"line `j` owns at least one closing row" argument needs — the crossing row carries the
column value `((s + d : ℕ) : F)` and closes a block, both by definition of the ramp.

The proof is an induction on the upper endpoint and uses nothing about traces, fields or
the AIR: only `stepCount_succ`.
-/

namespace Soundness.Analysis

open Soundness.Model

/-- **The crossing row.**  If the ramp has advanced strictly past `d` by row `R`, some
row below `R` sits at exactly `d` and steps. -/
theorem stepCount_hits (b : ℕ → F) :
    ∀ R d, d < stepCount b R → ∃ r, r < R ∧ stepCount b r = d ∧ b r = 1 := by
  intro R
  induction R with
  | zero => intro d hd; simp at hd
  | succ R ih =>
      intro d hd
      rw [stepCount_succ] at hd
      by_cases hb : b R = 1
      · rw [ite_eq_left hb] at hd
        rcases Nat.lt_or_ge d (stepCount b R) with hlt | hge
        · obtain ⟨r, hr, hrc, hrb⟩ := ih d hlt
          exact ⟨r, Nat.lt_succ_of_lt hr, hrc, hrb⟩
        · have : d = stepCount b R := by omega
          exact ⟨R, Nat.lt_succ_self R, this.symm, hb⟩
      · rw [ite_eq_right hb] at hd
        obtain ⟨r, hr, hrc, hrb⟩ := ih d (by omega)
        exact ⟨r, Nat.lt_succ_of_lt hr, hrc, hrb⟩

end Soundness.Analysis
