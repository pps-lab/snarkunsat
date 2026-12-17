import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Verifier.Spec.Fields

/-!
# `X³ − X − 1` is irreducible over `F_p`, and `X^p mod (X³ − X − 1)`

Proof-side facts the v4.1 field definitions in `Verifier/V4/Proof/FieldDefs.lean` need:

* `tmul`, `tpow`: residues `a₀ + a₁·x + a₂·x²` modulo `x³ − x − 1` as triples of natural
  numbers reduced mod `p`, their product (`x³ = x + 1`, `x⁴ = x² + x`), and square-and-multiply
  with structural fuel.  `tpow_frobX`: `x^p ≡ frobX` (the constant of
  `Verifier/V4/Exec/Ext3.lean`, Plonky3's `FROBENIUS_MATRIX` first column), by kernel evaluation
  of 64 steps, each a few GMP-accelerated `Nat` multiplications/remainders below `p²` (the
  device of `mpow` in `Verifier/Proof/FieldPrime.lean`); no unary exponentiation, no
  `Fintype.card` evaluation.
* `tev_tmul`, `tev_tpow`, `pow_gold_of_cubic`: in any commutative ring of characteristic
  dividing `p` (stated as `(p : R) = 0`) and any `w` with `w³ = w + 1`, evaluating a triple at
  `w` turns `tmul` into multiplication, so `w^p = frobX(w)`.
* `not_isRoot_poly3`: `X³ − X − 1` has no root `r` in `F_p`: else `r = r^p = frobX(r)`, i.e.
  `q(r) = 0` for `q = frobX − X` of degree 2, and the Bézout identity `u·f + v·q = 1 (mod p)`
  (`f = X³ − X − 1`; `u`, `v` computed offline, the identity checked by `ring`) gives `1 = 0`.
* `irreducible_poly3`: a cubic without roots is irreducible
  (`Polynomial.irreducible_of_degree_le_three_of_not_isRoot`).
* `finite_adjoinRoot3`: `F_p[X]/(X³ − X − 1)` is finite (a power basis over a finite field).
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

/-! ## Residues modulo `x³ − x − 1` as triples of naturals -/

/-- The product of `a₀ + a₁x + a₂x²` and `b₀ + b₁x + b₂x²` modulo `x³ − x − 1` and `p`: with
`d_k = Σ_{i+j=k} a_i b_j`, it is `(d₀ + d₃, d₁ + d₃ + d₄, d₂ + d₄)` (the formula of
`EF3.mul`). -/
def tmul (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  ((a.1 * b.1 + (a.2.1 * b.2.2 + a.2.2 * b.2.1)) % goldilocks,
   (a.1 * b.2.1 + a.2.1 * b.1 + (a.2.1 * b.2.2 + a.2.2 * b.2.1) + a.2.2 * b.2.2) % goldilocks,
   (a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1 + a.2.2 * b.2.2) % goldilocks)

/-- `acc · b^e` modulo `x³ − x − 1` and `p`, square-and-multiply, structural in its fuel, for
kernel evaluation. -/
def tpow : ℕ → ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc => tpow f (tmul b b) (e / 2) (if e % 2 = 1 then tmul acc b else acc)

set_option maxRecDepth 100000 in
/-- `x^p ≡ frobX (mod x³ − x − 1, p)`, by kernel evaluation of 64 square-and-multiply
steps. -/
theorem tpow_frobX :
    tpow 64 (0, 1, 0) goldilocks (1, 0, 0) =
      (10615703402128488253, 10050274602728160328, 11746561000929144102) := by
  rfl

section Eval

variable {R : Type*} [CommRing R]

/-- A triple evaluated at `w`: `a₀ + a₁·w + a₂·w²`. -/
def tev (w : R) (a : ℕ × ℕ × ℕ) : R := (a.1 : R) + (a.2.1 : R) * w + (a.2.2 : R) * w ^ 2

theorem natCast_mod_gold (hp : (goldilocks : R) = 0) (n : ℕ) :
    ((n % goldilocks : ℕ) : R) = n := by
  conv_rhs => rw [← Nat.mod_add_div n goldilocks]
  rw [Nat.cast_add, Nat.cast_mul, hp, zero_mul, add_zero]

/-- Evaluation at a root of `x³ − x − 1` (in characteristic `p`) is multiplicative on
`tmul`. -/
theorem tev_tmul (w : R) (hw : w ^ 3 = w + 1) (hp : (goldilocks : R) = 0)
    (a b : ℕ × ℕ × ℕ) : tev w (tmul a b) = tev w a * tev w b := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  simp only [tmul, tev, natCast_mod_gold hp, Nat.cast_add, Nat.cast_mul]
  linear_combination (-((a1 : R) * b2 + (a2 : R) * b1 + (a2 : R) * b2 * w)) * hw

theorem tev_tpow (w : R) (hw : w ^ 3 = w + 1) (hp : (goldilocks : R) = 0) (f : ℕ) :
    ∀ (b : ℕ × ℕ × ℕ) (e : ℕ) (acc : ℕ × ℕ × ℕ), e < 2 ^ f →
      tev w (tpow f b e acc) = tev w acc * tev w b ^ e := by
  induction f with
  | zero =>
    intro b e acc he
    rw [pow_zero, Nat.lt_one_iff] at he
    subst he
    rw [tpow, pow_zero, mul_one]
  | succ f ih =>
    intro b e acc he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    rw [tpow, ih _ _ _ he2, tev_tmul w hw hp]
    have hd := Nat.div_add_mod e 2
    split_ifs with h1
    · rw [tev_tmul w hw hp]
      have hb : tev w b ^ e = (tev w b * tev w b) ^ (e / 2) * tev w b := by
        rw [← sq, ← pow_mul, ← pow_succ]
        congr 1
        omega
      rw [hb]; ring
    · have hb : tev w b ^ e = (tev w b * tev w b) ^ (e / 2) := by
        rw [← sq, ← pow_mul]; congr 1; omega
      rw [hb]

/-- **`w^p = frobX(w)`** for every `w` with `w³ = w + 1` in a commutative ring where `p = 0`. -/
theorem pow_gold_of_cubic (w : R) (hw : w ^ 3 = w + 1) (hp : (goldilocks : R) = 0) :
    w ^ goldilocks =
      ((10615703402128488253 : ℕ) : R) + ((10050274602728160328 : ℕ) : R) * w +
        ((11746561000929144102 : ℕ) : R) * w ^ 2 := by
  have h := tev_tpow w hw hp 64 (0, 1, 0) goldilocks (1, 0, 0)
    (by unfold goldilocks; norm_num)
  rw [tpow_frobX] at h
  have h1 : tev w ((1, 0, 0) : ℕ × ℕ × ℕ) = 1 := by simp [tev]
  have hx : tev w ((0, 1, 0) : ℕ × ℕ × ℕ) = w := by simp [tev]
  rw [h1, hx, one_mul] at h
  rw [← h]
  rfl

end Eval

/-! ## Irreducibility -/

/-- `X³ − X − 1` has no root in `F_p`. -/
theorem not_isRoot_poly3 (r : Fp) : ¬ IsRoot (X ^ 3 - X - C 1 : Fp[X]) r := by
  intro h
  have hr : r ^ 3 = r + 1 := by
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at h
    linear_combination h
  have hp : (goldilocks : Fp) = 0 := ZMod.natCast_self _
  have h1 := pow_gold_of_cubic r hr hp
  rw [ZMod.pow_card] at h1
  simp only [Nat.cast_ofNat] at h1
  have hP : ((18446744069414584321 : ℕ) : Fp) = 0 := hp
  rw [Nat.cast_ofNat] at hP
  -- Bézout: `u·(X³ − X − 1) + v·(frobX − X) = 1 + p·K` over `ℤ`, with `deg u ≤ 1`, `deg v ≤ 2`.
  apply one_ne_zero (α := Fp)
  linear_combination
    (2549906194796835896 + 12909963218832731643 * r) * hr
    - (991315191999139912 + 15238614666038134874 * r + 11086490780951302402 * r ^ 2) * h1
    - (570480514972574959 + 9309588879490733367 * r + 15313689135103035685 * r ^ 2
        + 15743894552913474338 * r ^ 3 + 7059681630245326407 * r ^ 4) * hP

/-- `X³ − X − 1` has degree `3`. -/
theorem natDegree_poly3 : (X ^ 3 - X - C 1 : Fp[X]).natDegree = 3 := by
  compute_degree!

/-- `X³ − X − 1` is monic. -/
theorem monic_poly3 : (X ^ 3 - X - C 1 : Fp[X]).Monic := by
  monicity!

/-- `X³ − X − 1` is irreducible over `F_p`. -/
theorem irreducible_poly3 : Irreducible (X ^ 3 - X - C 1 : Fp[X]) :=
  irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_poly3]; decide)
    not_isRoot_poly3

/-- `F_p[X]/(X³ − X − 1)` is finite: it has a power basis over the finite field `F_p`. -/
theorem finite_adjoinRoot3 : Finite (AdjoinRoot (X ^ 3 - X - C 1 : Fp[X])) :=
  haveI := (AdjoinRoot.powerBasis' monic_poly3).finite
  Module.finite_of_finite Fp

end Verifier.V4
