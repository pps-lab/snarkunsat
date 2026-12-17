import Soundness.Analysis.RampColumn

/-!
# One step of `stepCount`

`Soundness.Analysis.stepCount` is defined as the length of a filtered `List.range`, and
this is the only lemma anything downstream needs about that body: every other fact about
the ramp (monotonicity, the discrete intermediate value theorem, the bound `≤ i`) is
derived from this recurrence and treats `stepCount` as a black box.
-/

namespace Soundness.Analysis

open Soundness.Model

/-- Nothing has stepped before row `0`. -/
@[simp] theorem stepCount_zero (b : ℕ → F) : stepCount b 0 = 0 := by
  simp [stepCount]

/-- The ramp advances by one exactly at a row where the bit column is `1`. -/
theorem stepCount_succ (b : ℕ → F) (i : ℕ) :
    stepCount b (i + 1) = stepCount b i + (if b i = 1 then 1 else 0) := by
  by_cases h : b i = 1 <;>
    simp [stepCount, List.range_succ, List.filter_append, h]

end Soundness.Analysis
