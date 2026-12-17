import Soundness.Model.Prelude

/-!
# Counting a predicate over an initial segment

`Soundness.Model.chainLen` is the length of a filtered `List.range`, and the two counting
arguments that compare it with a ramp need exactly two facts about that shape: it grows by
one at a row the predicate accepts, and it is monotone in the endpoint.  Both are stated
here for an arbitrary `p : ℕ → Bool`, so neither counting argument has to reprove them and
neither has to unfold a `List.filter`.

`Soundness.Analysis.stepCount` is the special case `p r := decide (b r = 1)`; it has its
own copies of these lemmas (`stepCount_succ`, `stepCount_mono`) because it is a `def` the
ramp solution is stated over.  `chainLen`'s predicate is a three-way conjunction and not of
that form, which is why these exist separately rather than as a bridge to `stepCount`.
-/

namespace Soundness.Analysis

/-- The count over `[0, k)` grows by one exactly where `p` accepts. -/
theorem filterRange_length_succ (p : ℕ → Bool) (k : ℕ) :
    ((List.range (k + 1)).filter p).length =
      ((List.range k).filter p).length + (if p k = true then 1 else 0) := by
  by_cases h : p k = true <;>
    simp [List.range_succ, List.filter_append, h]

/-- The count over an initial segment is monotone in the endpoint. -/
theorem filterRange_length_mono (p : ℕ → Bool) {k k' : ℕ} (h : k ≤ k') :
    ((List.range k).filter p).length ≤ ((List.range k').filter p).length := by
  induction k' with
  | zero => simp_all
  | succ k' ih =>
      rcases Nat.lt_or_ge k (k' + 1) with hlt | hge
      · exact le_trans (ih (Nat.lt_succ_iff.mp hlt))
          (by rw [filterRange_length_succ]; omega)
      · have : k = k' + 1 := le_antisymm h hge
        subst this
        exact le_rfl

end Soundness.Analysis
