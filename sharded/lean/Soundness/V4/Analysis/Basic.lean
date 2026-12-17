import Soundness.Analysis.BitColumn
import Soundness.Analysis.FieldFacts
import Soundness.Analysis.LiteralSemantics
import Soundness.Analysis.CountPos
import Mathlib.Tactic.LinearCombination

/-!
# Field plumbing for the v4 analysis

Scalar facts every v4 argument uses, none of them about a trace:

* `goldilocks_gt`: `2^41 < p` — the one margin the v4 arguments need (ids are `< 2^29`,
  heights `≤ 2^32`, RANGE values `< 2^20`, so a recombined id gap `lo + 2^20 · hi` is
  `< 2^40`).  Proved by `norm_num` on the numeral, never by
  evaluating a cardinality.
* `bit_of_bool`: the AIR's booleanity `x * (x - 1) = 0` (`bool_check`) means `x ∈ {0, 1}`;
  this is where primality (`Soundness.Analysis.goldilocks_prime`) is spent.
* `natCast_inj`: the cast `ℕ → F` is injective below `p`.
* `lt_of_gap` (P1) and `lt_of_ord` (P2): a field identity between naturals and
  range-checked limbs becomes an inequality of naturals.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F goldilocks)

/-- The modulus exceeds `2^41`. -/
theorem goldilocks_gt : 2 ^ 41 < goldilocks := by unfold goldilocks; norm_num

/-- **Booleanity.**  `x * (x - 1) = 0` makes `x` a bit. -/
theorem bit_of_bool {x : F} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- The cast `ℕ → F` is injective below the modulus. -/
theorem natCast_inj {v w : ℕ} (hv : v < goldilocks) (hw : w < goldilocks)
    (h : (v : F) = (w : F)) : v = w :=
  Soundness.Analysis.Encoding.natCast_inj_of_lt hv hw h

/-- A positive natural below the modulus is a non-zero field element. -/
theorem natCast_ne_zero {v : ℕ} (h1 : 0 < v) (hv : v < goldilocks) : (v : F) ≠ 0 := by
  intro h
  have := natCast_inj hv (by unfold goldilocks; omega) (h.trans Nat.cast_zero.symm)
  omega

/-- `2` is not a bit. -/
theorem two_not_bit : ¬ ((2 : F) = 0 ∨ (2 : F) = 1) := by
  have hp := goldilocks_gt
  rintro (h | h)
  · exact natCast_ne_zero (v := 2) (by norm_num) (by omega) (by exact_mod_cast h)
  · have : ((2 : ℕ) : F) = ((1 : ℕ) : F) := by exact_mod_cast h
    have := natCast_inj (by omega) (by omega) this
    omega

/-- A sum of two bits that is a bit has a zero summand when the first is `1`. -/
theorem bit_add_one {x : F} (hx : x = 0 ∨ x = 1) (h : (1 + x) = 0 ∨ (1 + x) = 1) : x = 0 := by
  rcases hx with hx | hx
  · exact hx
  · exfalso
    apply two_not_bit
    rw [hx] at h
    norm_num at h ⊢
    exact h

/-- A natural that is zero in `F` and smaller than the modulus is zero. -/
theorem eq_zero_of_natCast {v : ℕ} (hv : v < goldilocks) (h : (v : F) = 0) : v = 0 := by
  by_contra hne
  exact natCast_ne_zero (Nat.pos_of_ne_zero hne) hv h

/-- **P1, the id-gap check.**  If `line - 1 - h - 2^20 · hi = lo` in `F` with both limbs
range-checked (`< 2^20`) and both ids below `2^29`, then `h < line` as naturals: otherwise
`lo + 2^20 · hi + (h + 1 - line)` is a natural below `2^40 + 2^29 < p` that vanishes in `F`
(spec v4.1 §1 P1, `M + D < p`). -/
theorem lt_of_gap {j c lo hi : ℕ} (hj : j < 2 ^ 29) (hc : c < 2 ^ 29) (hlo : lo < 2 ^ 20)
    (hhi : hi < 2 ^ 20) (h : (j : F) - 1 - (c : F) - 1048576 * (hi : F) = (lo : F)) :
    c < j := by
  by_contra hcj
  have hp := goldilocks_gt
  have hsum : ((lo + 1048576 * hi + (c + 1 - j) : ℕ) : F) = 0 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), ← h]
    push_cast
    ring
  have := eq_zero_of_natCast (by omega) hsum
  omega

/-- **P2, the unit-order check.**  If `hidx - 1 - s_u = v` in `F` with `v` range-checked
(`< 2^20`) and both indices at most `2^32`, then `s_u < hidx` as naturals
(`2^20 + 2^32 < p`, spec v4.1 §1 P2). -/
theorem lt_of_ord {i t v : ℕ} (hi : i ≤ 2 ^ 32) (ht : t ≤ 2 ^ 32) (hv : v < 2 ^ 20)
    (h : (i : F) - 1 - (t : F) = (v : F)) : t < i := by
  by_contra hti
  have hp := goldilocks_gt
  have hsum : ((v + (t + 1 - i) : ℕ) : F) = 0 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), ← h]
    push_cast
    ring
  have := eq_zero_of_natCast (by omega) hsum
  omega

end Soundness.V4.Analysis
