import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Soundness.Analysis.GoldilocksPrime
import Soundness.Analysis.FieldFacts
import Verifier.Exec.Verify

/-!
# The Goldilocks prime and the non-residue `7`

Proof-side facts the field definitions in `Verifier/Spec/Fields.lean` and
`Verifier/Proof/Basic.lean` need: `goldilocks` is prime (from
`Soundness.Analysis.goldilocks_prime`) and `7` is not a square mod `p` (Euler's criterion, by
kernel evaluation of `7^((p-1)/2)`), so that `F[ω]/(ω² − 7)` is a field.
-/

namespace Verifier

open Soundness.Model

local instance : Fact (Nat.Prime goldilocks) := ⟨Soundness.Analysis.goldilocks_prime⟩

theorem P_eq_goldilocks : P = goldilocks := by
  unfold P goldilocks; norm_num

/-- Square-and-multiply mod `n`, structural in its fuel, for kernel evaluation. -/
def mpow (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % n
  | f + 1, b, e => if e % 2 = 1 then mpow n f (b * b % n) (e / 2) * b % n
                   else mpow n f (b * b % n) (e / 2)

theorem mpow_eq (n : ℕ) : ∀ (f b e : ℕ), e < 2 ^ f → mpow n f b e = b ^ e % n := by
  intro f
  induction f with
  | zero =>
      intro b e he
      have : e = 0 := Nat.lt_one_iff.mp (by simpa using he)
      subst this
      simp [mpow]
  | succ f ih =>
      intro b e he
      have hhalf : e / 2 < 2 ^ f := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact he)
      have key : mpow n f (b * b % n) (e / 2) = b ^ (2 * (e / 2)) % n := by
        rw [ih _ _ hhalf, ← Nat.pow_mod, ← sq, ← pow_mul]
      have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
      rw [mpow]
      by_cases h : e % 2 = 1
      · rw [ite_eq_left h, key, Nat.mod_mul_mod, ← pow_succ]
        rw [h] at hdm
        rw [hdm]
      · rw [ite_eq_right h, key]
        have h0 : e % 2 = 0 := Nat.eq_zero_of_not_pos fun hp => h (by omega)
        rw [h0] at hdm
        rw [Nat.add_zero] at hdm
        rw [hdm]

/-- A field element's power, read off a residue computation. -/
theorem natCast_pow_eq_of_mpow (b e r : ℕ) (hf : e < 2 ^ 70)
    (h : mpow goldilocks 70 b e = r) : ((b : F) ^ e) = (r : F) := by
  rw [mpow_eq _ _ _ _ hf] at h
  rw [← h, ← Nat.cast_pow, ZMod.natCast_mod]

set_option maxRecDepth 10000 in
/-- `7^((p-1)/2) ≡ -1`: Euler's criterion says `7` is a non-residue. -/
theorem seven_pow_half : mpow goldilocks 70 7 ((goldilocks - 1) / 2) = goldilocks - 1 := by
  rfl

/-- `7` is not a square in `F`, so `x² − 7` is irreducible. -/
theorem seven_not_square (r : F) : r ^ 2 ≠ 7 := by
  intro h
  have hp : (goldilocks - 1) = 2 * ((goldilocks - 1) / 2) := by unfold goldilocks; norm_num
  have hr : r ≠ 0 := by
    rintro rfl
    have : (7 : F) = 0 := by rw [← h]; ring
    have h7 : ((7 : ℕ) : F) = 0 := by exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at h7
    unfold goldilocks at h7; norm_num at h7
  have hf : r ^ (goldilocks - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr
  rw [hp, pow_mul, h] at hf
  have h7 := natCast_pow_eq_of_mpow 7 ((goldilocks - 1) / 2) (goldilocks - 1)
    (by unfold goldilocks; norm_num) seven_pow_half
  have : ((7 : ℕ) : F) ^ ((goldilocks - 1) / 2) = (7 : F) ^ ((goldilocks - 1) / 2) := by
    norm_num
  rw [this, hf, Nat.cast_sub (by unfold goldilocks; norm_num), ZMod.natCast_self] at h7
  have h2 : (2 : F) = 0 := by linear_combination h7
  have h2' : ((2 : ℕ) : F) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at h2'
  unfold goldilocks at h2'; norm_num at h2'

end Verifier
