import Verifier.Proof.GoldilocksSpec
import Verifier.V4.Proof.FieldBasis

/-!
# The cubic machine arithmetic computes the arithmetic of `K3`

Every operation of `Verifier/V4/Exec/Ext3.lean` commutes with the denotation
`EF3.toK3 : EF3 → K3 = F_p[X]/(X³ − X − 1)`:

* ring operations: `toK3_add`, `toK3_sub`, `toK3_neg`, `toK3_mul` (the schoolbook product
  reduced by `x³ = x + 1`, `x⁴ = x² + x` is multiplication modulo `X³ − X − 1`, `cubic_mul`),
  `toK3_zero`, `toK3_one`, `toK3_ofNat`, `toK3_intCast`, `toK3_ofBase`, `toK3_smul`,
  `toK3_gen`, `toK3_sum`, `toK3_ofExtCoeffs`, `toK3_ofList`;
* powers: `toK3_pow` (exponents below `2^64`), `toK3_powTwo`;
* the Frobenius-based inverse: `toK3_frob` (`frob` is `x ↦ x^p`, because `ω3^p = frobX`,
  `ω3_pow_card`), `toK3_inv` (for every word, including `inv 0 = 0` matching `0⁻¹ = 0`),
  `toK3_div`;
* comparisons: `beq_iff` (canonical comparison is equality in `K3`), `isZero_iff`;
* sampling: `toK3_mk` (three base elements sampled in order give `ofCoeffs3` of them, which
  is a bijection `F_p³ ≃ K3` by `Verifier/V4/Proof/FieldBasis.lean`).

Words need not be canonical; each lemma holds for all 64-bit inputs.
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

/-- The product modulo `w³ = w + 1`, in any commutative ring: the identity `EF3.mul`
implements (`d₃ = a₁b₂ + a₂b₁`, `d₄ = a₂b₂`). -/
theorem cubic_mul {R : Type*} [CommRing R] (w : R) (hw : w ^ 3 = w + 1)
    (a0 a1 a2 b0 b1 b2 : R) :
    (a0 + a1 * w + a2 * w ^ 2) * (b0 + b1 * w + b2 * w ^ 2) =
      (a0 * b0 + (a1 * b2 + a2 * b1)) +
        (a0 * b1 + a1 * b0 + (a1 * b2 + a2 * b1) + a2 * b2) * w +
        (a0 * b2 + a1 * b1 + a2 * b0 + a2 * b2) * w ^ 2 := by
  linear_combination ((a1 * b2 + a2 * b1) + a2 * b2 * w) * hw

namespace EF3

open FE

theorem toK3_mk (x0 x1 x2 : FE) :
    (EF3.mk x0 x1 x2).toK3 = ι3 x0.toF + ι3 x1.toF * ω3 + ι3 x2.toF * ω3 ^ 2 := rfl

/-- The denotation is the coefficient map applied to the denoted coefficients. -/
theorem toK3_eq_ofCoeffs3 (x : EF3) : x.toK3 = ofCoeffs3 x.coeffs := by
  rw [ofCoeffs3, Fin.sum_univ_three]
  simp [EF3.coeffs, EF3.toK3]

/-- Sampling: three base elements, sampled in order (`c0` first), denote `ofCoeffs3` of
their values. -/
theorem toK3_mk_eq_ofCoeffs3 (x0 x1 x2 : FE) :
    (EF3.mk x0 x1 x2).toK3 = ofCoeffs3 ![x0.toF, x1.toF, x2.toF] :=
  toK3_eq_ofCoeffs3 _

/-- Two words denote the same element iff their coefficients denote the same residues. -/
theorem toK3_eq_iff (a b : EF3) :
    a.toK3 = b.toK3 ↔ a.c0.toF = b.c0.toF ∧ a.c1.toF = b.c1.toF ∧ a.c2.toF = b.c2.toF := by
  rw [toK3_eq_ofCoeffs3, toK3_eq_ofCoeffs3, ofCoeffs3_inj]
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- `ι3 n = Σ ι3 n_i ω3^i` with `n_0 = n`, the other coefficients `0`. -/
theorem ι3_eq_ofCoeffs3 (n : Fp) : ι3 n = ofCoeffs3 ![n, 0, 0] := by
  rw [ofCoeffs3, Fin.sum_univ_three]
  simp

/-- A word denoting a base element `n` has `c0` denoting `n`. -/
theorem c0_toF_of_toK3_eq (x : EF3) {n : Fp} (h : x.toK3 = ι3 n) : x.c0.toF = n := by
  rw [toK3_eq_ofCoeffs3, ι3_eq_ofCoeffs3, ofCoeffs3_inj] at h
  exact congrFun h 0

/-! ## Constants -/

theorem toK3_ofBase (a : FE) : (ofBase a).toK3 = ι3 a.toF := by
  rw [ofBase, toK3_mk, toF_zero, map_zero]; ring

theorem toK3_zero : zero.toK3 = 0 := by
  rw [zero, toK3_ofBase, toF_zero, map_zero]

theorem toK3_one : one.toK3 = 1 := by
  rw [one, toK3_ofBase, toF_one, map_one]

theorem toK3_ofNat (n : ℕ) : (@OfNat.ofNat EF3 n _).toK3 = (n : K3) := by
  show (ofBase (FE.ofNat n)).toK3 = _
  rw [toK3_ofBase, toF_ofNat, map_natCast]

theorem toK3_intCast (c : ℤ) : ((c : EF3)).toK3 = (c : K3) := by
  cases c with
  | ofNat n =>
    show (ofBase (FE.ofNat n)).toK3 = _
    rw [toK3_ofBase, toF_ofNat, map_natCast, Int.ofNat_eq_natCast, Int.cast_natCast]
  | negSucc n =>
    show (-(ofBase (FE.ofNat (n + 1)))).toK3 = _
    show (EF3.mk _ _ _).toK3 = _
    simp only [ofBase, toK3_mk, toF_neg, toF_ofNat, toF_zero, neg_zero, map_neg, map_zero,
      map_natCast, Int.cast_negSucc]
    push_cast; ring

theorem toK3_gen : gen.toK3 = ω3 := by
  rw [gen, toK3_mk, toF_zero, toF_one, map_zero, map_one]; ring

/-! ## Ring operations -/

theorem toK3_add (a b : EF3) : (a + b).toK3 = a.toK3 + b.toK3 := by
  show (EF3.add a b).toK3 = _
  simp only [EF3.add, EF3.toK3, toF_add, map_add]
  ring

theorem toK3_neg (a : EF3) : (-a).toK3 = -a.toK3 := by
  show (EF3.neg a).toK3 = _
  simp only [EF3.neg, EF3.toK3, toF_neg, map_neg]
  ring

theorem toK3_sub (a b : EF3) : (a - b).toK3 = a.toK3 - b.toK3 := by
  show (EF3.sub a b).toK3 = _
  simp only [EF3.sub, EF3.toK3, toF_sub, map_sub]
  ring

/-- `EF3.mul` is multiplication in `K3`: the schoolbook product reduced by `x³ = x + 1`,
`x⁴ = x² + x`. -/
theorem toK3_mul (a b : EF3) : (a * b).toK3 = a.toK3 * b.toK3 := by
  show (EF3.mul a b).toK3 = _
  simp only [EF3.toK3]
  rw [cubic_mul ω3 ω3_pow_three]
  simp only [EF3.mul, toF_add, toF_mul, map_add, map_mul]

theorem toK3_smul (s : FE) (b : EF3) : (smul s b).toK3 = ι3 s.toF * b.toK3 := by
  simp only [EF3.smul, EF3.toK3, toF_mul, map_mul]
  ring

theorem toK3_foldl (xs : List EF3) : ∀ acc : EF3,
    (xs.foldl (· + ·) acc).toK3 = acc.toK3 + (xs.map EF3.toK3).sum := by
  induction xs with
  | nil => intro acc; rw [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons, ih, toK3_add, List.map_cons, List.sum_cons, add_assoc]

theorem toK3_sum (xs : List EF3) : (EF3.sum xs).toK3 = (xs.map EF3.toK3).sum := by
  rw [EF3.sum, toK3_foldl, toK3_zero, zero_add]

/-- `from_ext_basis_coefficients`: `Σ_i cs_i · ω3^i` over three extension elements. -/
theorem toK3_ofExtCoeffs (cs : Array EF3) :
    (ofExtCoeffs cs).toK3 = ∑ i : Fin 3, (cs.getD i zero).toK3 * ω3 ^ (i : ℕ) := by
  have hr : List.range 3 = [0, 1, 2] := rfl
  rw [ofExtCoeffs, hr, Fin.sum_univ_three]
  simp only [List.foldr_cons, List.foldr_nil, toK3_add, toK3_mul, toK3_gen, toK3_zero]
  have h0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [h0, h1, h2]
  ring

/-- From coefficients, `c0` first, missing ones `0`. -/
theorem toK3_ofList (l : List FE) :
    (ofList l).toK3 = ofCoeffs3 fun i => (l.getD i FE.zero).toF := by
  rw [toK3_eq_ofCoeffs3]
  congr 1
  funext i
  fin_cases i <;> rfl

/-! ## Powers -/

theorem powTwo_zero (a : EF3) : EF3.powTwo 0 a = a := rfl

theorem powTwo_succ_id (k : ℕ) (a : EF3) : EF3.powTwo (k + 1) a = id (EF3.powTwo k (a * a)) :=
  rfl

/-- Stated through `id` so the kernel does not try to unify `a` with `a * a`. -/
theorem powTwo_succ (k : ℕ) (a : EF3) : EF3.powTwo (k + 1) a = EF3.powTwo k (a * a) :=
  (powTwo_succ_id k a).trans (id_eq _)

theorem toK3_powTwo (k : ℕ) (a : EF3) : (EF3.powTwo k a).toK3 = a.toK3 ^ (2 ^ k) := by
  induction k generalizing a with
  | zero => rw [powTwo_zero, pow_zero, pow_one]
  | succ k ih =>
    rw [powTwo_succ, ih, toK3_mul, ← sq, ← pow_mul]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm]

theorem toK3_powAux (f : ℕ) : ∀ (b : EF3) (e : ℕ) (acc : EF3), e < 2 ^ f →
    (EF3.powAux f b e acc).toK3 = acc.toK3 * b.toK3 ^ e := by
  induction f with
  | zero =>
    intro b e acc he
    rw [pow_zero, Nat.lt_one_iff] at he
    simp only [EF3.powAux, he, pow_zero, mul_one]
  | succ f ih =>
    intro b e acc he
    simp only [EF3.powAux]
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [ite_eq_right (by simpa using h0)]
      have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      rw [ih _ _ _ he2, toK3_mul]
      have hd := Nat.div_add_mod e 2
      split_ifs with h1
      · have : e % 2 = 1 := by simpa using h1
        have hb : b.toK3 ^ e = (b.toK3 * b.toK3) ^ (e / 2) * b.toK3 := by
          rw [← sq, ← pow_mul, ← pow_succ, ← this, hd]
        rw [toK3_mul, hb]; ring
      · have : e % 2 = 0 := by simp at h1; omega
        have hb : b.toK3 ^ e = (b.toK3 * b.toK3) ^ (e / 2) := by
          rw [← sq, ← pow_mul]; congr 1; omega
        rw [hb]

theorem toK3_pow (a : EF3) (e : ℕ) (he : e < 2 ^ 64) : (a.pow e).toK3 = a.toK3 ^ e := by
  rw [EF3.pow, toK3_powAux 64 a e _ he, toK3_one, one_mul]

/-! ## The Frobenius and the inverse -/

/-- `frob` computes the Frobenius `A ↦ A^p`: it is `F_p`-linear, fixes base elements, and sends
`ω3` to `ω3^p = frobX` (`ω3_pow_card`). -/
theorem toK3_frob (a : EF3) : (frob a).toK3 = a.toK3 ^ goldilocks := by
  have hφ : a.toK3 ^ goldilocks = frobenius K3 goldilocks a.toK3 :=
    (frobenius_def goldilocks a.toK3).symm
  rw [frob, toK3_add, toK3_add, toK3_ofBase, toK3_smul, toK3_smul, toK3_mul, ← ω3_pow_card, hφ,
    EF3.toK3]
  simp only [map_add, map_mul, map_pow, frobenius_def, ι3_pow_card]
  ring

/-- The conjugate product `φ(a · φ(a)) = A^p · A^(p²)` the inverse computes. -/
theorem toK3_frobs (a : EF3) : (frob (a * frob a)).toK3 = frobProd a.toK3 := by
  rw [toK3_frob, toK3_mul, toK3_frob, mul_pow, frobProd, pow_one, sq, pow_mul]

/-- The norm-based inverse is the inverse of `K3` (and `inv 0 = 0 = 0⁻¹`). -/
theorem toK3_inv (a : EF3) : a.inv.toK3 = a.toK3⁻¹ := by
  obtain ⟨n, hn⟩ := exists_ι3_norm a.toK3
  have hprod : (a * frob (a * frob a)).toK3 = ι3 n := by
    rw [toK3_mul, toK3_frobs, hn]
  have hc0 := c0_toF_of_toK3_eq _ hprod
  simp only [EF3.inv]
  rw [toK3_smul, toF_inv, hc0, toK3_frobs]
  by_cases hA : a.toK3 = 0
  · rw [hA, frobProd_zero, mul_zero, inv_zero]
  · rw [map_inv₀, hn, mul_inv, mul_assoc, inv_mul_cancel₀ (frobProd_ne_zero hA), mul_one]

theorem toK3_div (a b : EF3) : (a / b).toK3 = a.toK3 / b.toK3 := by
  show (a * b.inv).toK3 = _
  rw [toK3_mul, toK3_inv, div_eq_mul_inv]

/-! ## Comparisons -/

/-- `==` on words (canonical coefficients) is equality of the denoted elements. -/
theorem beq_iff (a b : EF3) : (a == b) = true ↔ a.toK3 = b.toK3 := by
  show (a.c0 == b.c0 && a.c1 == b.c1 && a.c2 == b.c2) = true ↔ _
  rw [toK3_eq_iff]
  simp only [Bool.and_eq_true, FE.beq_iff, and_assoc]

theorem isZero_iff (a : EF3) : a.isZero = true ↔ a.toK3 = 0 := by
  rw [← toK3_zero, toK3_eq_iff]
  show (a.c0.isZero && a.c1.isZero && a.c2.isZero) = true ↔ _
  simp only [Bool.and_eq_true, FE.isZero_iff, and_assoc, zero, ofBase, toF_zero]

end EF3

end Verifier.V4

#print axioms Verifier.V4.irreducible_poly3
#print axioms Verifier.V4.card_K3
#print axioms Verifier.V4.EF3.toK3_inv
#print axioms Verifier.V4.EF3.toK3_frob
#print axioms Verifier.V4.ofCoeffs3_bijective
#print axioms Verifier.V4.ω3_pow_card
