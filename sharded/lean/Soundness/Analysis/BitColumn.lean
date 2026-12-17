import Soundness.Analysis.GoldilocksPrime

/-!
# `x * (1 - x) = 0` says `x` is a bit

The AIR states booleanity as a product being zero, and the paper reads it as membership
in `{0, 1}`.  That step is exactly where primality is spent: in `ZMod N` for composite
`N` the equation has other solutions.  `Soundness.Analysis.goldilocks_prime` makes `F` a
field, hence a domain, and this file packages the one-line consequence so that no
consumer has to build the `Fact` instance itself.

Also here: the two gated readings used all over the analysis side — `(a - b) * c = 0`
gives `a = b` or `c = 0`, and a product of two bits is `1` only when both are.
-/

namespace Soundness.Analysis

open Soundness.Model

/-- `F` is a field: this is `Soundness.Analysis.goldilocks_prime`, packaged as the
instance every `mul_eq_zero` step needs. -/
instance instFactGoldilocksPrime : Fact (Nat.Prime goldilocks) := ⟨goldilocks_prime⟩

/-- **Booleanity.**  The AIR's `x * (1 - x) = 0` is the paper's "`x` is a bit". -/
theorem bit_of_boolConstraint {x : F} (h : x * (1 - x) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (eq_of_sub_eq_zero h).symm

/-- **A gated constraint.**  `(a - b) * c = 0` is the paper's "`a = b` or `c = 0`". -/
theorem eq_or_eq_zero_of_gated {a b c : F} (h : (a - b) * c = 0) : a = b ∨ c = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (eq_of_sub_eq_zero h)
  · exact Or.inr h

/-- A product of two bits is `1` only when both factors are. -/
theorem eq_one_of_mul_eq_one {x y : F} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : x * y = 1) : x = 1 ∧ y = 1 := by
  rcases hx with rfl | rfl
  · simp at h
  · rcases hy with rfl | rfl
    · simp at h
    · exact ⟨rfl, rfl⟩

end Soundness.Analysis
