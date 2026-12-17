import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Verifier.V4.Proof.FieldDefs

/-!
# The structure of `K3 = F_p[X]/(X³ − X − 1)`

Field-level facts about the v4.1 challenge field:

* `basis3`: the power basis `1, ω3, ω3²` of `K3` over `F_p`, indexed by `Fin 3`;
  `ofCoeffs3` is its coordinate map, so `ofCoeffs3_bijective`, the equivalence
  `coeffEquiv3 : (Fin 3 → Fp) ≃ K3`, and `ofCoeffs3_inj` (coefficient comparison).
* `card_K3 : Fintype.card K3 = goldilocks ^ 3`, from the basis (never by evaluation), and
  `card_filter_ofCoeffs3`: a predicate holds for as many coefficient 3-tuples as elements of
  `K3` (a uniform 3-tuple of `F_p` is a uniform element of `K3`).
* `ω3_pow_three : ω3³ = ω3 + 1`, and the Frobenius on the generator: `ω3_pow_card :
  ω3^p = EF3.frobX.toK3` (the constant of `Verifier/V4/Exec/Ext3.lean`, by the kernel
  computation `tpow_frobX` of `Verifier/V4/Proof/FieldIrred.lean`), `ι3_pow_card_pow :
  (ι3 c)^(p^k) = ι3 c`.
* `exists_ι3_norm`: the norm `A · A^p · A^(p²)` is a base element (it is fixed by `x ↦ x^p`,
  since `A^(p³) = A`, and `X^p − X` has only the `p` base elements as roots:
  `exists_ι3_of_pow_card`).
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

/-- The power basis `1, ω3, …, ω3^(d−1)` of `K3`, `d = natDegree (X³ − X − 1)`. -/
noncomputable def pb3 : PowerBasis Fp K3 := AdjoinRoot.powerBasis' monic_poly3

theorem pb3_dim : pb3.dim = 3 := by
  rw [pb3, AdjoinRoot.powerBasis'_dim]; exact natDegree_poly3

theorem pb3_gen : pb3.gen = ω3 := by
  rw [pb3, AdjoinRoot.powerBasis'_gen]; rfl

/-- The basis `1, ω3, ω3²` of `K3` over `F_p`. -/
noncomputable def basis3 : Module.Basis (Fin 3) Fp K3 := pb3.basis.reindex (finCongr pb3_dim)

theorem basis3_apply (i : Fin 3) : basis3 i = ω3 ^ (i : ℕ) := by
  rw [basis3, Module.Basis.reindex_apply, PowerBasis.coe_basis, pb3_gen]
  rfl

/-- `ofCoeffs3` is the coordinate map of `basis3`. -/
theorem ofCoeffs3_eq (v : Fin 3 → Fp) : ofCoeffs3 v = basis3.equivFun.symm v := by
  rw [Module.Basis.equivFun_symm_apply, ofCoeffs3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [basis3_apply, Algebra.smul_def]

/-- Three coefficients and the element they denote, as an equivalence. -/
noncomputable def coeffEquiv3 : (Fin 3 → Fp) ≃ K3 := basis3.equivFun.symm.toEquiv

theorem coeffEquiv3_apply (v : Fin 3 → Fp) : coeffEquiv3 v = ofCoeffs3 v := by
  rw [ofCoeffs3_eq]; rfl

/-- The coefficient map is a bijection `F_p³ → K3`. -/
theorem ofCoeffs3_bijective : Function.Bijective ofCoeffs3 := by
  have : ofCoeffs3 = coeffEquiv3 := funext fun v => (coeffEquiv3_apply v).symm
  rw [this]; exact coeffEquiv3.bijective

/-- Comparison of coefficients. -/
theorem ofCoeffs3_inj {v w : Fin 3 → Fp} : ofCoeffs3 v = ofCoeffs3 w ↔ v = w :=
  ofCoeffs3_bijective.1.eq_iff

/-- A predicate on `K3` holds for as many coefficient tuples as elements: a uniformly random
3-tuple of base elements is a uniformly random element of `K3`. -/
theorem card_filter_ofCoeffs3 (P : K3 → Prop) [DecidablePred P] :
    (Finset.univ.filter fun v : Fin 3 → Fp => P (ofCoeffs3 v)).card =
      (Finset.univ.filter P).card := by
  have h : (Finset.univ.filter fun v : Fin 3 → Fp => P (ofCoeffs3 v)) =
      (Finset.univ.filter P).map coeffEquiv3.symm.toEmbedding := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_symm, coeffEquiv3_apply]
  rw [h, Finset.card_map]

/-- `|K3| = p³`, from the basis. -/
theorem card_K3 : Fintype.card K3 = goldilocks ^ 3 := by
  -- (`ZMod.card` is instantiated at `Fp` by a `have`: rewriting with it directly makes
  -- Lean v4.35 run out of memory)
  have hF : Fintype.card Fp = goldilocks := ZMod.card goldilocks
  rw [← Fintype.card_congr coeffEquiv3, Fintype.card_fun, Fintype.card_fin, hF]

/-- `[K3 : F_p] = 3`. -/
theorem finrank_K3 : Module.finrank Fp K3 = 3 := by
  rw [pb3.finrank, pb3_dim]

theorem ι3_injective : Function.Injective ι3 := (algebraMap Fp K3).injective

instance : CharP K3 goldilocks := charP_of_injective_algebraMap ι3_injective goldilocks

/-! ## The generator -/

/-- `ω3³ = ω3 + 1`. -/
theorem ω3_pow_three : ω3 ^ 3 = ω3 + 1 := by
  have h := AdjoinRoot.eval₂_root poly3
  rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, map_one] at h
  rw [ω3]
  linear_combination h

/-- `p = 0` in `K3`. -/
theorem natCast_gold_K3 : (goldilocks : K3) = 0 := by
  rw [← map_natCast ι3, ZMod.natCast_self, map_zero]

/-- `ω3^p = c0 + c1·ω3 + c2·ω3²` with the coefficients of `EF3.frobX`, in field terms. -/
theorem ω3_pow_card_coeffs : ω3 ^ goldilocks =
    ι3 ((10615703402128488253 : ℕ) : Fp) + ι3 ((10050274602728160328 : ℕ) : Fp) * ω3 +
      ι3 ((11746561000929144102 : ℕ) : Fp) * ω3 ^ 2 := by
  rw [map_natCast, map_natCast, map_natCast]
  exact pow_gold_of_cubic ω3 ω3_pow_three natCast_gold_K3

/-- **The Frobenius on the generator**: `ω3^p = frobX`, the constant `EF3.frobX` of
`Verifier/V4/Exec/Ext3.lean` (Plonky3's `FROBENIUS_MATRIX` first column). -/
theorem ω3_pow_card : ω3 ^ goldilocks = EF3.frobX.toK3 := by
  rw [ω3_pow_card_coeffs]
  rfl

/-- Base elements are fixed by the Frobenius: `(ι3 c)^(p^k) = ι3 c`. -/
theorem ι3_pow_card_pow (c : Fp) (k : ℕ) : ι3 c ^ (goldilocks ^ k) = ι3 c := by
  rw [← map_pow, ZMod.pow_card_pow]

/-- `(ι3 c)^p = ι3 c`. -/
theorem ι3_pow_card (c : Fp) : ι3 c ^ goldilocks = ι3 c := by
  rw [← map_pow, ZMod.pow_card]

/-! ## The norm -/

/-- An element fixed by the Frobenius is a base element: `X^p − X` has at most `p` roots in
`K3`, and the `p` base elements are already roots. -/
theorem exists_ι3_of_pow_card (x : K3) (hx : x ^ goldilocks = x) : ∃ c : Fp, ι3 c = x := by
  classical
  by_contra hne
  push Not at hne
  have hp1 : 1 < goldilocks := (Fact.out : goldilocks.Prime).one_lt
  have hnot : x ∉ Finset.univ.image ι3 := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hne
  have hZ : (insert x (Finset.univ.image ι3)).card = goldilocks + 1 := by
    have hF : Fintype.card Fp = goldilocks := ZMod.card goldilocks
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ ι3_injective,
      Finset.card_univ, hF]
  have hroots : (insert x (Finset.univ.image ι3)).val ⊆ (X ^ goldilocks - X : K3[X]).roots := by
    intro y hy
    rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K3 hp1), IsRoot, eval_sub, eval_pow,
      eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp (Finset.mem_val.mp hy) with rfl | hy
    · exact hx
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy
      exact ι3_pow_card c
  have h := card_le_degree_of_subset_roots hroots
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq K3 hp1, hZ] at h
  omega

/-- `A^(p³) = A` in `K3` (`|K3| = p³`). -/
theorem pow_card_pow_three (A : K3) : A ^ (goldilocks ^ 3) = A := by
  have h := FiniteField.pow_card A
  rwa [card_K3] at h

/-- The product of the two nontrivial Frobenius conjugates, `A^p · A^(p²)` (what `EF3.inv`
computes, as `φ(A · φ(A))`, before dividing by the norm). -/
noncomputable def frobProd (A : K3) : K3 :=
  A ^ (goldilocks ^ 1) * A ^ (goldilocks ^ 2)

/-- The norm `A · frobProd A` is a base element. -/
theorem exists_ι3_norm (A : K3) : ∃ n : Fp, ι3 n = A * frobProd A := by
  apply exists_ι3_of_pow_card
  have e : ∀ k, (A ^ (goldilocks ^ k)) ^ goldilocks = A ^ (goldilocks ^ (k + 1)) := fun k => by
    rw [← pow_mul, pow_succ]
  have e0 : A ^ goldilocks = A ^ (goldilocks ^ 1) := by rw [pow_one]
  rw [frobProd, mul_pow, mul_pow, e, e, e0, pow_card_pow_three]
  ac_rfl

theorem frobProd_zero : frobProd 0 = 0 := by
  have h : ∀ k, (0 : K3) ^ (goldilocks ^ k) = 0 := fun k =>
    zero_pow (pow_ne_zero _ (Fact.out : goldilocks.Prime).ne_zero)
  simp only [frobProd, h, mul_zero]

theorem frobProd_ne_zero {A : K3} (hA : A ≠ 0) : frobProd A ≠ 0 := by
  rw [frobProd]
  exact mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hA)

end Verifier.V4
