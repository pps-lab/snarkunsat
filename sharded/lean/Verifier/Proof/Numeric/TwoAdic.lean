import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Verifier.Proof.Roots

/-!
# The two-adic generator table

`twoAdicGen n` (`Verifier/Exec/Goldilocks.lean`, Plonky3's `TWO_ADIC_GENERATORS`) denotes, for
every `n ≤ 32`, a primitive `2^n`-th root of unity `ωF n` (`ωF_isPrimitiveRoot`), and the table
is a square-root chain: `ωF (n+1) ^ 2 = ωF n` (`ωF_succ_sq`), hence
`ωF (n+k) ^ (2^k) = ωF n` (`ωF_pow_two_pow`) and `ωF n ^ 2^(n-1) = -1` (`ωF_pow_half`).

The order statement is `orderOf_twoAdicGen` (`Proof/GoldilocksSpec.lean`, by repeated
squaring mod `p`); the squaring property is checked entry by entry on 64-bit naturals
(`twoAdicGen_sq_nat`, 32 products of two 64-bit numbers), never on field-sized objects.
-/

namespace Verifier

open Soundness.Model GAux

/-- `ωF n` is a primitive `2^n`-th root of unity, for `n ≤ 32`. -/
theorem ωF_isPrimitiveRoot {n : ℕ} (hn : n ≤ 32) : IsPrimitiveRoot (ωF n) (2 ^ n) := by
  rw [← ωF_orderOf hn]; exact IsPrimitiveRoot.orderOf _

/-- The table entries square to their predecessors, as natural numbers mod `p`. -/
theorem twoAdicGen_sq_nat : ∀ k < 32,
    (twoAdicGen (k + 1)).v.toNat ^ 2 % 18446744069414584321 =
      (twoAdicGen k).v.toNat % 18446744069414584321 := by
  decide

/-- The table is a square-root chain: `ωF (n+1) ^ 2 = ωF n` for `n < 32`. -/
theorem ωF_succ_sq {n : ℕ} (hn : n < 32) : ωF (n + 1) ^ 2 = ωF n := by
  have h := cast_eq_of_mod (twoAdicGen_sq_nat n hn)
  rw [Nat.cast_pow] at h
  exact h

/-- `ωF (n+k) ^ (2^k) = ωF n` for `n + k ≤ 32`. -/
theorem ωF_pow_two_pow {n k : ℕ} (h : n + k ≤ 32) : ωF (n + k) ^ (2 ^ k) = ωF n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ, pow_mul', ωF_succ_sq (by omega), ih (by omega)]

/-- `ωF 1 = -1`. -/
theorem ωF_one : ωF 1 = -1 :=
  (ωF_isPrimitiveRoot (n := 1) (by norm_num)).eq_neg_one_of_two_right

/-- `ωF n ^ 2^(n-1) = -1` for `1 ≤ n ≤ 32`. -/
theorem ωF_pow_half {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 32) : ωF n ^ (2 ^ (n - 1)) = -1 := by
  have := ωF_pow_two_pow (n := 1) (k := n - 1) (by omega)
  rw [show 1 + (n - 1) = n by omega] at this
  rw [this, ωF_one]

/-- The word-level statement of `ωF_isPrimitiveRoot`. -/
theorem twoAdicGen_isPrimitiveRoot {n : ℕ} (hn : n ≤ 32) :
    IsPrimitiveRoot (twoAdicGen n).toF (2 ^ n) := ωF_isPrimitiveRoot hn

end Verifier
