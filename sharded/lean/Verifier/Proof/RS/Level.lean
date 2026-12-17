import Verifier.Proof.RS.Hankel

/-!
# Generic error locators for a parametrized family of words

Fix a finite evaluation domain `D ⊆ K` and a family of words `x ↦ (U x).eval z`, where each
`U x ∈ K[Z]` has degree `≤ l` (for the curve `u_z = Σ_{j ≤ l} z^j u_j`, `U x = Σ_j u_j(x) Z^j`).
Suppose that for every `z` in a set `G` of parameters the word is within `e` errors of a
polynomial `P z` of degree `< k`, with `2e + k < |D|`.

`level` produces, from the Hankel matrices of the *syndromes* (computed once, over `K[Z]`):

* a number `r ≤ e` and a nonzero `Δ ∈ K[Z]` of degree `≤ l·r` such that every `z ∈ G` with
  `Δ(z) ≠ 0` has **exactly** `r` errors;
* for each `x ∈ K` a polynomial `B_x ∈ K[Z]` of degree `≤ l·r` such that, for those `z`,
  `B_x(z) = 0` iff `x` is an error position of the word at `z`.

So the error positions of the words are cut out by polynomials of low degree in the parameter;
this is the Berlekamp–Welch (Peterson–Gorenstein–Zierler) decoder run over `K[Z]`, and is the
algebraic input of the proximity gap (`Verifier.Proof.RS.Gap`).

The syndromes are the weighted power sums `s_i(v) = Σ_{x ∈ D} w_x x^i v(x)` with the nodal
weights `w_x = Π_{y ∈ D, y ≠ x} (x - y)⁻¹`, which vanish on polynomials of degree `< |D| - i`
(`sum_nodalWeight_mul_eval_eq_zero`).
-/

namespace Verifier.RS

open Polynomial Finset Matrix

variable {K : Type*} [Field K]

section DecEq

variable [DecidableEq K]

/-- The nodal weights annihilate low-degree polynomials: `Σ_{x ∈ D} w_x q(x) = 0` when
`deg q + 1 < |D|` (the left side is the coefficient of `X^{|D|-1}` of the interpolant of `q`). -/
theorem sum_nodalWeight_mul_eval_eq_zero (D : Finset K) {q : K[X]}
    (hq : q.natDegree + 1 < D.card) :
    ∑ x ∈ D, Lagrange.nodalWeight D id x * q.eval x = 0 := by
  have hinj : Set.InjOn (id : K → K) D := Set.injOn_id _
  have hq' : q.degree < D.card :=
    lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega : q.natDegree < D.card))
  have h1 := Lagrange.eq_interpolate hinj hq'
  have h2 : q.coeff (D.card - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [h1, Lagrange.interpolate_apply, finsetSum_coeff] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hx, ← Lagrange.nodal_erase_eq_nodal_div hx,
    coeff_C_mul, coeff_C_mul]
  have hm := (Lagrange.nodal_monic (s := D.erase x) (v := id)).coeff_natDegree
  rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem hx] at hm
  rw [hm, mul_one, mul_comm]
  rfl

/-- The `i`-th syndrome of the family `x ↦ U x`, as a polynomial in the parameter `Z`. -/
noncomputable def syn (D : Finset K) (U : K → K[X]) (i : ℕ) : K[X] :=
  ∑ x ∈ D, C (Lagrange.nodalWeight D id x * x ^ i) * U x

theorem natDegree_syn_le {D : Finset K} {U : K → K[X]} {l : ℕ} (hU : ∀ x, (U x).natDegree ≤ l)
    (i : ℕ) : (syn D U i).natDegree ≤ l :=
  natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_C_mul_le _ _).trans (hU x)

/-- The error positions in `D` of the word `x ↦ (U x).eval z` relative to the polynomial `p`. -/
def errs (D : Finset K) (U : K → K[X]) (p : K[X]) (z : K) : Finset K :=
  D.filter fun x => (U x).eval z ≠ p.eval x

/-- The error values, weighted by the nodal weights. -/
noncomputable def errWt (D : Finset K) (U : K → K[X]) (p : K[X]) (z : K) (x : K) : K :=
  Lagrange.nodalWeight D id x * ((U x).eval z - p.eval x)

theorem errWt_ne_zero {D : Finset K} {U : K → K[X]} {p : K[X]} {z x : K}
    (hx : x ∈ errs D U p z) : errWt D U p z x ≠ 0 := by
  rw [errs, Finset.mem_filter] at hx
  exact mul_ne_zero (Lagrange.nodalWeight_ne_zero (Set.injOn_id _) hx.1) (sub_ne_zero.2 hx.2)

/-- **The syndrome identity.**  At a parameter `z` where the word is close to `p`
(`deg p < k`), the `i`-th syndrome (`i + k < |D|`) is the power sum of the weighted errors. -/
theorem eval_syn (D : Finset K) (U : K → K[X]) {p : K[X]} {k : ℕ} (hp : p.degree < k) {i : ℕ}
    (hi : i + k < D.card) (z : K) :
    (syn D U i).eval z = psum (errs D U p z) (errWt D U p z) i := by
  have h0 : ∑ x ∈ D, Lagrange.nodalWeight D id x * (X ^ i * p).eval x = 0 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · apply sum_nodalWeight_mul_eval_eq_zero
      have h1 : p.natDegree < k := (natDegree_lt_iff_degree_lt hp0).2 hp
      have h2 := natDegree_mul_le (p := (X : K[X]) ^ i) (q := p)
      rw [natDegree_X_pow] at h2
      omega
  simp only [syn, eval_finsetSum, eval_mul, eval_C, psum, errs, errWt]
  rw [Finset.sum_filter_of_ne]
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h0]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [eval_mul, eval_pow, eval_X]
    ring
  · intro x _ h heq
    apply h
    rw [heq, sub_self, mul_zero, zero_mul]

end DecEq

/-- The degree of a determinant over `K[Z]` is at most the sum of the row degree bounds. -/
theorem natDegree_det_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K[X])
    (d : n → ℕ) (h : ∀ i j, (M i j).natDegree ≤ d i) : M.det.natDegree ≤ ∑ i, d i := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  calc natDegree (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ natDegree (∏ i, M (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with sg | sg
        · rw [sg, one_smul]
        · rw [sg, Units.neg_smul, one_smul, natDegree_neg]
    _ ≤ ∑ i, natDegree (M (σ i) i) := natDegree_prod_le _ _
    _ ≤ ∑ i, d (σ i) := Finset.sum_le_sum fun i _ => h _ _
    _ = ∑ i, d i := Equiv.sum_comp σ d

theorem eval_det_hankel (s : ℕ → K[X]) (ρ : ℕ) (z : K) :
    (hankel s ρ).det.eval z = (hankel (fun i => (s i).eval z) ρ).det := by
  rw [← coe_evalRingHom, RingHom.map_det, hankel_map]

theorem eval_det_locMat (s : ℕ → K[X]) (ρ : ℕ) (x z : K) :
    (locMat s ρ (C x)).det.eval z = (locMat (fun i => (s i).eval z) ρ x).det := by
  rw [← coe_evalRingHom, RingHom.map_det, locMat_map]
  simp

variable [DecidableEq K]

/-- **Generic error locators** (see the module docstring). -/
theorem level (D : Finset K) {k e l : ℕ} (he : 2 * e + k < D.card) (U : K → K[X])
    (hU : ∀ x, (U x).natDegree ≤ l) (G : Finset K) (P : K → K[X])
    (hP : ∀ z ∈ G, (P z).degree < k) (hE : ∀ z ∈ G, (errs D U (P z) z).card ≤ e) :
    ∃ r ≤ e, ∃ Δ : K[X], Δ ≠ 0 ∧ Δ.natDegree ≤ l * r ∧ ∃ B : K → K[X],
      (∀ x, (B x).natDegree ≤ l * r) ∧ ∀ z ∈ G, Δ.eval z ≠ 0 →
        (errs D U (P z) z).card = r ∧ ∀ x, ((B x).eval z = 0 ↔ x ∈ errs D U (P z) z) := by
  classical
  set s := syn D U with hs_def
  let Δ : ℕ → K[X] := fun ρ => (hankel s ρ).det
  have hΔ0 : Δ 0 ≠ 0 := by simp [Δ, det_isEmpty]
  set r := Nat.findGreatest (fun ρ => Δ ρ ≠ 0) e with hr
  have hre : r ≤ e := Nat.findGreatest_le e
  have hΔr : Δ r ≠ 0 := Nat.findGreatest_spec (P := fun ρ => Δ ρ ≠ 0) (Nat.zero_le e) hΔ0
  have hdegΔ : ∀ ρ, (Δ ρ).natDegree ≤ l * ρ := by
    intro ρ
    refine (natDegree_det_le _ (fun _ : Fin ρ => l) fun i t => natDegree_syn_le hU _).trans ?_
    simp [mul_comm]
  -- the syndromes specialize to power sums of the errors
  have hspec : ∀ z ∈ G, ∀ i < 2 * e, (s i).eval z = psum (errs D U (P z) z) (errWt D U (P z) z) i :=
    fun z hz i hi => eval_syn D U (hP z hz) (by omega) z
  refine ⟨r, hre, Δ r, hΔr, hdegΔ r, fun x => (locMat s r (C x)).det, ?_, ?_⟩
  · intro x
    refine (natDegree_det_le _ (fun i : Fin (r + 1) => if (i : ℕ) < r then l else 0) fun i t => ?_).trans ?_
    · simp only [locMat, of_apply]
      split_ifs
      · exact natDegree_syn_le hU _
      · rw [← C_pow, natDegree_C]
    · rw [Fin.sum_univ_castSucc]
      simp [mul_comm]
  · intro z hz hΔz
    set E := errs D U (P z) z with hE_def
    have hc : ∀ y ∈ E, errWt D U (P z) z y ≠ 0 := fun y hy => errWt_ne_zero hy
    have hEe : E.card ≤ e := hE z hz
    have hcard : E.card = r := by
      rcases lt_trichotomy E.card r with hlt | heq | hgt
      · exfalso
        apply hΔz
        show (hankel s r).det.eval z = 0
        rw [eval_det_hankel]
        exact det_hankel_eq_zero (fun i hi => hspec z hz i (by omega)) hlt
      · exact heq
      · exfalso
        refine Nat.findGreatest_is_greatest (P := fun ρ => Δ ρ ≠ 0) hgt hEe ?_
        intro h0
        have := det_hankel_ne_zero hc (s := fun i => (s i).eval z)
          (fun i hi => hspec z hz i (by omega))
        apply this
        rw [← eval_det_hankel]
        show (Δ E.card).eval z = 0
        rw [h0, eval_zero]
    refine ⟨hcard, fun x => ?_⟩
    rw [eval_det_locMat, ← hcard]
    exact det_locMat_eq_zero_iff hc (fun i hi => hspec z hz i (by omega)) x

end Verifier.RS
