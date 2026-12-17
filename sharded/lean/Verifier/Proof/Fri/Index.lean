import Verifier.Proof.Fri.Fold
import Verifier.Exec.Dft
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Query indices and their points

A query index `i < 2^L` (`sampleBits logMax`) names the top point
`ptTop ω L i = ω_L^{reverseBits i L}` (the unshifted `queryPoint logMax logMax i`).  Along the
query, the point of log-height `h` is `ω_h^{reverseBits (i >>> (L − h)) h}` — the unshifted
`queryPoint logMax h i`, and the point at which `foldRow`'s folded value lives — and it is
`(ptTop ω L i)^{2^{L−h}}` (`ptTop_pow`), given that the generators form a square-root chain
(`ω_L^{2^{L−h}} = ω_h`, `ω_h^{2^h} = 1`).  The map `i ↦ ptTop ω L i` is injective on
`[0, 2^L)` (`ptTop_injOn`) with values in `H_L` (`ptTop_mem_dom`), so a count of passing
indices is a count of passing points.

The bit-reversal facts are proved here from the definition of `reverseBits`
(`Exec/Dft.lean`), under names local to this namespace.
-/

namespace Verifier.Fri

open Finset

/-! ## Bit reversal -/

theorem revBits_succ (x b : ℕ) :
    reverseBits x (b + 1) = reverseBits x b * 2 + x / 2 ^ b % 2 := by
  simp [reverseBits, List.range_succ, List.foldl_append]

/-- The lowest bit of `x` becomes the top bit. -/
theorem revBits_succ' (x b : ℕ) :
    reverseBits x (b + 1) = x % 2 * 2 ^ b + reverseBits (x / 2) b := by
  induction b generalizing x with
  | zero => simp [reverseBits]
  | succ b ih =>
    rw [revBits_succ, ih, revBits_succ, Nat.div_div_eq_div_mul, ← pow_succ']
    ring

theorem revBits_lt (x b : ℕ) : reverseBits x b < 2 ^ b := by
  induction b with
  | zero => simp [reverseBits]
  | succ b ih => rw [revBits_succ, pow_succ]; omega

/-- The low `h` bits of `reverseBits x (h + s)` are the reversal of `x >>> s`. -/
theorem revBits_mod_shift (x h s : ℕ) :
    reverseBits x (h + s) % 2 ^ h = reverseBits (x / 2 ^ s) h := by
  induction s generalizing x with
  | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt (revBits_lt _ _), pow_zero, Nat.div_one]
  | succ s ih =>
    rw [← Nat.add_assoc, revBits_succ', show x % 2 * 2 ^ (h + s) = x % 2 * 2 ^ s * 2 ^ h by
      rw [pow_add]; ring, Nat.add_comm, Nat.add_mul_mod_self_right, ih, Nat.div_div_eq_div_mul, pow_succ']

theorem revBits_congr {x y b : ℕ} (h : ∀ k < b, x / 2 ^ k % 2 = y / 2 ^ k % 2) :
    reverseBits x b = reverseBits y b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [revBits_succ, revBits_succ, ih (fun k hk => h k (by omega)), h b (by omega)]

theorem revBits_div_two_pow_mod {x m k : ℕ} (hk : k < m) :
    x % 2 ^ m / 2 ^ k % 2 = x / 2 ^ k % 2 := by
  have h1 := Nat.testBit_mod_two_pow x m k
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h1
  simp only [hk, decide_true, Bool.true_and, decide_eq_decide] at h1
  rcases Nat.mod_two_eq_zero_or_one (x % 2 ^ m / 2 ^ k) with h | h <;>
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h' | h' <;> simp_all

theorem revBits_mod {x b m : ℕ} (hm : b ≤ m) :
    reverseBits (x % 2 ^ m) b = reverseBits x b :=
  revBits_congr fun _ hk => revBits_div_two_pow_mod (by omega)

/-- Bit reversal is an involution on the low `b` bits. -/
theorem revBits_revBits (x b : ℕ) :
    reverseBits (reverseBits x b) b = x % 2 ^ b := by
  induction b generalizing x with
  | zero => simp [reverseBits, Nat.mod_one]
  | succ b ih =>
    have hlt := revBits_lt (x / 2) b
    set y := reverseBits x (b + 1) with hy
    rw [revBits_succ'] at hy
    have hy1 : y / 2 ^ b = x % 2 := by
      rw [hy, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt,
        zero_add]
    have hy2 : y % 2 ^ b = reverseBits (x / 2) b := by
      rw [hy, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [revBits_succ, hy1, ← revBits_mod (le_refl b), hy2, ih, pow_succ',
      Nat.mod_mul, Nat.mod_mod]
    ring

theorem revBits_injOn {x y b : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b)
    (h : reverseBits x b = reverseBits y b) : x = y := by
  have h1 := revBits_revBits x b
  have h2 := revBits_revBits y b
  rw [h, h2, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
  exact h1.symm

/-! ## Points of query indices -/

variable {K : Type*} [Field K]

/-- The top point of query index `i`: `ω_L^{reverseBits i L}`. -/
def ptTop (ω : ℕ → K) (L i : ℕ) : K := ω L ^ reverseBits i L

/-- `x^n = x^{n mod m}` when `x^m = 1`. -/
theorem pow_mod_of_pow_eq_one {x : K} {m : ℕ} (hx : x ^ m = 1) (n : ℕ) :
    x ^ (n % m) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, hx, one_pow, one_mul]

/-- The point of log-height `h` of query index `i` is the `2^{L−h}`-th power of its top
point. -/
theorem ptTop_pow (ω : ℕ → K) {L h : ℕ} (hh : h ≤ L) (hchain : ω L ^ 2 ^ (L - h) = ω h)
    (hone : ω h ^ 2 ^ h = 1) (i : ℕ) :
    ptTop ω L i ^ 2 ^ (L - h) = ω h ^ reverseBits (i >>> (L - h)) h := by
  rw [ptTop, ← pow_mul, mul_comm, pow_mul, hchain, ← pow_mod_of_pow_eq_one hone,
    Nat.shiftRight_eq_div_pow, ← revBits_mod_shift, Nat.add_sub_cancel' hh]

theorem ptTop_mem_dom (ω : ℕ → K) {L : ℕ} (hone : ω L ^ 2 ^ L = 1) (i : ℕ) :
    ptTop ω L i ∈ dom L := by
  rw [mem_dom, ptTop, ← pow_mul, mul_comm, pow_mul, hone, one_pow]

theorem ptTop_injOn (ω : ℕ → K) {L : ℕ} (hprim : IsPrimitiveRoot (ω L) (2 ^ L)) :
    Set.InjOn (ptTop ω L) (range (2 ^ L) : Set ℕ) := by
  intro i hi j hj h
  have hi' := mem_range.1 hi
  have hj' := mem_range.1 hj
  exact revBits_injOn hi' hj' (hprim.pow_inj (revBits_lt _ _) (revBits_lt _ _) h)

variable [DecidableEq K] in
/-- The top points of a set of indices: as many as the indices, all in `H_L`. -/
theorem card_image_ptTop (ω : ℕ → K) {L : ℕ} (hprim : IsPrimitiveRoot (ω L) (2 ^ L))
    (I : Finset ℕ) (hI : I ⊆ range (2 ^ L)) :
    (I.image (ptTop ω L)).card = I.card ∧ I.image (ptTop ω L) ⊆ dom L := by
  refine ⟨card_image_of_injOn ((ptTop_injOn ω hprim).mono (by exact_mod_cast hI)), ?_⟩
  intro x hx
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  exact ptTop_mem_dom ω hprim.pow_eq_one i

end Verifier.Fri
