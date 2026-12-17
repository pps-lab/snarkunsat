import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Verifier.Exec.Dft

/-!
# Bit reversal

`reverseBits x bits` (`Verifier/Exec/Dft.lean`) reverses the low `bits` bits of `x`:

* `reverseBits_succ` / `reverseBits_succ'` — the two one-bit recursions (append the next bit
  of `x` at the bottom; or put the lowest bit of `x` on top);
* `reverseBits_lt` — the result is below `2^bits`; it only reads `x mod 2^bits`;
* `reverseBits_reverseBits` — it is an involution on `[0, 2^bits)`, hence a bijection of
  that range (`reverseBits_bijOn`, `revPerm`, `sum_range_reverseBits`);
* `reverseBits_two_mul`, `reverseBits_two_mul_add_one` — the even/odd split used by the
  radix-2 transform.
-/

namespace Verifier

theorem reverseBits_zero (x : ℕ) : reverseBits x 0 = 0 := rfl

/-- Appending one bit: the `b`-th bit of `x` becomes the new lowest bit. -/
theorem reverseBits_succ (x b : ℕ) :
    reverseBits x (b + 1) = reverseBits x b * 2 + x / 2 ^ b % 2 := by
  simp [reverseBits, List.range_succ, List.foldl_append]

/-- The lowest bit of `x` becomes the top bit. -/
theorem reverseBits_succ' (x b : ℕ) :
    reverseBits x (b + 1) = x % 2 * 2 ^ b + reverseBits (x / 2) b := by
  induction b generalizing x with
  | zero => simp [reverseBits_succ, reverseBits_zero]
  | succ b ih =>
    rw [reverseBits_succ, ih, reverseBits_succ, Nat.div_div_eq_div_mul, ← pow_succ']
    ring

theorem reverseBits_lt (x b : ℕ) : reverseBits x b < 2 ^ b := by
  induction b with
  | zero => simp [reverseBits_zero]
  | succ b ih => rw [reverseBits_succ, pow_succ]; omega

/-- `reverseBits` only reads bits below `b`. -/
theorem reverseBits_congr {x y b : ℕ} (h : ∀ k < b, x / 2 ^ k % 2 = y / 2 ^ k % 2) :
    reverseBits x b = reverseBits y b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [reverseBits_succ, reverseBits_succ, ih (fun k hk => h k (by omega)), h b (by omega)]

theorem div_two_pow_mod_two_of_mod {x m k : ℕ} (hk : k < m) :
    x % 2 ^ m / 2 ^ k % 2 = x / 2 ^ k % 2 := by
  have h1 := Nat.testBit_mod_two_pow x m k
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h1
  simp only [hk, decide_true, Bool.true_and, decide_eq_decide] at h1
  rcases Nat.mod_two_eq_zero_or_one (x % 2 ^ m / 2 ^ k) with h | h <;>
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h' | h' <;> simp_all

theorem reverseBits_mod {x b m : ℕ} (hm : b ≤ m) :
    reverseBits (x % 2 ^ m) b = reverseBits x b :=
  reverseBits_congr fun _ hk => div_two_pow_mod_two_of_mod (by omega)

/-- Bit reversal is an involution on the low `b` bits. -/
theorem reverseBits_reverseBits' (x b : ℕ) :
    reverseBits (reverseBits x b) b = x % 2 ^ b := by
  induction b generalizing x with
  | zero => simp [reverseBits_zero, Nat.mod_one]
  | succ b ih =>
    have hlt := reverseBits_lt (x / 2) b
    set y := reverseBits x (b + 1) with hy
    rw [reverseBits_succ'] at hy
    have hy1 : y / 2 ^ b = x % 2 := by
      rw [hy, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt,
        zero_add]
    have hy2 : y % 2 ^ b = reverseBits (x / 2) b := by
      rw [hy, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [reverseBits_succ, hy1, ← reverseBits_mod (le_refl b), hy2, ih, pow_succ',
      Nat.mod_mul, Nat.mod_mod]
    ring

theorem reverseBits_reverseBits {x b : ℕ} (hx : x < 2 ^ b) :
    reverseBits (reverseBits x b) b = x := by
  rw [reverseBits_reverseBits', Nat.mod_eq_of_lt hx]

theorem reverseBits_injOn {x y b : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b)
    (h : reverseBits x b = reverseBits y b) : x = y := by
  rw [← reverseBits_reverseBits hx, h, reverseBits_reverseBits hy]

/-- Bit reversal is a bijection of `[0, 2^b)`. -/
theorem reverseBits_bijOn (b : ℕ) :
    Set.BijOn (reverseBits · b) (Set.Iio (2 ^ b)) (Set.Iio (2 ^ b)) := by
  refine ⟨fun x _ => reverseBits_lt x b, fun x hx y hy h => reverseBits_injOn hx hy h,
    fun y hy => ⟨reverseBits y b, reverseBits_lt y b, reverseBits_reverseBits hy⟩⟩

/-- Bit reversal as a permutation of `Fin (2^b)` (an involution). -/
def revPerm (b : ℕ) : Equiv.Perm (Fin (2 ^ b)) where
  toFun i := ⟨reverseBits i b, reverseBits_lt _ _⟩
  invFun i := ⟨reverseBits i b, reverseBits_lt _ _⟩
  left_inv i := Fin.ext (reverseBits_reverseBits i.2)
  right_inv i := Fin.ext (reverseBits_reverseBits i.2)

@[simp] theorem revPerm_apply (b : ℕ) (i : Fin (2 ^ b)) :
    (revPerm b i : ℕ) = reverseBits i b := rfl

/-- Re-indexing a sum over `[0, 2^b)` by bit reversal. -/
theorem sum_range_reverseBits {M : Type*} [AddCommMonoid M] (b : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.range (2 ^ b), f (reverseBits i b) = ∑ i ∈ Finset.range (2 ^ b), f i := by
  refine Finset.sum_nbij (reverseBits · b) (fun i _ => ?_) (fun x hx y hy h => ?_)
    (fun y hy => ?_) (fun _ _ => rfl)
  · exact Finset.mem_range.mpr (reverseBits_lt _ _)
  · exact reverseBits_injOn (Finset.mem_range.mp hx) (Finset.mem_range.mp hy) h
  · exact ⟨reverseBits y b, Finset.mem_range.mpr (reverseBits_lt _ _),
      reverseBits_reverseBits (Finset.mem_range.mp hy)⟩

theorem reverseBits_two_mul (j b : ℕ) : reverseBits (2 * j) (b + 1) = reverseBits j b := by
  rw [reverseBits_succ']; simp

theorem reverseBits_two_mul_add_one (j b : ℕ) :
    reverseBits (2 * j + 1) (b + 1) = 2 ^ b + reverseBits j b := by
  rw [reverseBits_succ']
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [h1, h2, one_mul]

theorem reverseBits_zero_left (b : ℕ) : reverseBits 0 b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [reverseBits_succ, ih]; simp

/-- Splitting the bits: the low `a` bits of `x` become the high `a` bits of the result. -/
theorem reverseBits_add (x a b : ℕ) :
    reverseBits x (b + a) = reverseBits (x % 2 ^ a) a * 2 ^ b + reverseBits (x / 2 ^ a) b := by
  induction a generalizing x with
  | zero => simp [reverseBits_zero]
  | succ a ih =>
    rw [← add_assoc, reverseBits_succ', ih, reverseBits_succ' (x % 2 ^ (a + 1)),
      Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), Nat.div_div_eq_div_mul, ← pow_succ',
      show x % 2 ^ (a + 1) / 2 = x / 2 % 2 ^ a by
        rw [pow_succ', Nat.mod_mul_right_div_self]]
    ring

end Verifier
