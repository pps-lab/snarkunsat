import Soundness.Analysis.StepCountSucc

/-!
# The ramp never goes back

`stepCount` counts block ends strictly below a row, so it is monotone in the row index.
This is what turns "the column value at row `i` is `((s + stepCount b i : ℕ) : F)`" into
an ordering statement about *naturals*: a row before a crossing carries a strictly
smaller step count, hence — under the height bound, which keeps the cast injective — a
different column value.
-/

namespace Soundness.Analysis

open Soundness.Model

/-- The step count is monotone in the row index. -/
theorem stepCount_mono (b : ℕ → F) {i j : ℕ} (h : i ≤ j) : stepCount b i ≤ stepCount b j := by
  induction j with
  | zero => simp_all
  | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (by rw [stepCount_succ]; omega)
      · have : i = j + 1 := le_antisymm h hge
        subst this
        exact le_rfl

end Soundness.Analysis
