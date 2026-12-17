import Soundness.Model.Prelude

/-!
# What a ramp column contains

Three of the five tables carry the same recurrence.  `D1` ramps `T_derived.id` by
`is_last`, `C1` ramps `T_conflict.line` by `last`, and the line part of `H8` ramps
`T_hint.line` by `last * chain_reset`:

```
col[i+1] - col[i] - b[i] = 0        (i + 1 < height)
col[0] = (s : F)
```

with `b` a bit column (or, for `H8`, a product of two bit columns, which is again a bit).
The paper's "ids are consecutive (D1/H8/C1 from public anchors)" is the solution of this
recurrence, and it is one induction, so it is stated once here and instantiated three
times rather than being re-run per table.

## The two halves of the conclusion

* `col i = ((s + stepCount b i : ℕ) : F)` — the value, as the image of a *natural*.  That
  is the form the rest of the proof needs: `citeNat` is `ZMod.val`, and every ordering
  claim is an inequality of naturals, so a column value that is only known as a field
  element is of no use.  Getting `col i = col 0 + (number of steps)` in `F` is not enough
  on its own.
* `stepCount b i ≤ i` — the anti-wraparound bound.  Together with the trace's
  `heightBound` hypothesis (ids plus heights below `goldilocks`) it is what turns the
  displayed equality into injectivity of `col` on `[0, height)`: two rows with the same
  id have the same step count, hence — `stepCount` being monotone — no block end between
  them.  Without a bound of this kind a padding row could ramp all the way around the
  field and provide a forged tuple on COPY, which is why `heightBound` is a hypothesis.

## Deliberately not covered

* The `pos` ramps (`posRamp` in all three tables) are a *reset* recurrence,
  `pos[i+1] = (1 - last[i]) * (pos[i] + 1) + last[i]`, not this one.
* The `hidx` part of `H8` is a reset recurrence as well, with two bits.  Both need their
  own lemma; the shape below does not fit them and should not be bent to.
* `hb` asks for the bit column as a disjunction rather than as the AIR's
  `b i * (1 - b i) = 0`, because that implication is where primality enters — see
  `Soundness.Analysis.goldilocks_prime`.  Keeping it out of this statement is what lets
  this lemma be proved without it.
-/

namespace Soundness.Analysis

open Soundness.Model

/-- The number of block ends strictly before row `i`: how far a ramp column driven by the
bit column `b` has advanced by row `i`. -/
def stepCount (b : ℕ → F) (i : ℕ) : ℕ :=
  ((List.range i).filter fun j => decide (b j = 1)).length

/-- One step of `stepCount`, needed for the induction below.  This is stated publicly as
`Soundness.Analysis.stepCount_succ` in `Soundness/Analysis/StepCountSucc.lean`, which
imports this file; the copy here is private so the two do not clash. -/
private theorem stepCount_succ_aux (b : ℕ → F) (i : ℕ) :
    stepCount b (i + 1) = stepCount b i + (if b i = 1 then 1 else 0) := by
  by_cases h : b i = 1 <;>
    simp [stepCount, List.range_succ, List.filter_append, h]

/-- **The ramp solution (`D1`, `C1`, the line part of `H8`).**  A column anchored at
`(s : F)` and advancing by a bit column carries, at every row of the table, the image of
the natural `s + (number of steps so far)`, and that number of steps is at most the row
index.

Instantiate with `b := T.isLast` for `D1` and `b := T.last` for `C1`; the anchor
`col 0 = idStart` comes from the row-0 constraint and the public `idStart`. -/
theorem ramp_column_eq {H : ℕ} {col b : ℕ → F} {s : ℕ}
    (hb : ∀ i, i + 1 < H → b i = 0 ∨ b i = 1)
    (h0 : col 0 = (s : F))
    (hramp : ∀ i, i + 1 < H → col (i + 1) - col i - b i = 0) :
    ∀ i, i < H → col i = ((s + stepCount b i : ℕ) : F) ∧ stepCount b i ≤ i := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨by simpa [stepCount] using h0, by simp [stepCount]⟩
  | succ i ih =>
      intro hlt
      obtain ⟨hcol, hle⟩ := ih (Nat.lt_of_succ_lt hlt)
      have hstep : col (i + 1) = col i + b i :=
        eq_of_sub_eq_zero (by rw [sub_add_eq_sub_sub]; exact hramp i hlt)
      by_cases hbi : b i = 1
      · have hsc : stepCount b (i + 1) = stepCount b i + 1 := by
          simp [stepCount_succ_aux, hbi]
        refine ⟨?_, ?_⟩
        · rw [hstep, hcol, hbi, hsc]; push_cast; exact add_assoc _ _ _
        · omega
      · have hbi0 : b i = 0 := (hb i hlt).resolve_right hbi
        have hsc : stepCount b (i + 1) = stepCount b i := by
          simp [stepCount_succ_aux, hbi]
        refine ⟨?_, ?_⟩
        · rw [hstep, hcol, hbi0, hsc]; exact add_zero _
        · omega

end Soundness.Analysis
