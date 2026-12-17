import Verifier.Proof.Iop
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Algebra used by the protocol half

* `Expr.eval_map` — evaluating a constraint commutes with every ring homomorphism; in
  particular with evaluating polynomials at a point, which is how a statement about the
  verifier's numbers at `ζ` becomes a statement about polynomials, and a polynomial
  identity becomes a statement about rows.
* `hornerFold` — the verifier's α-fold is the evaluation at `α` of the polynomial whose
  coefficients are the constraint values.
* `lagSel` — the Lagrange selectors evaluated on and off the subgroup.
-/

namespace Verifier

open Polynomial

/-! ## Constraint evaluation commutes with ring homomorphisms -/

theorem Expr.eval_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (ρ : Var → R)
    (e : Expr) : φ (e.eval ρ) = e.eval (fun v => φ (ρ v)) := by
  induction e with
  | var v => rfl
  | const c => simp [Expr.eval]
  | add a b iha ihb => simp [Expr.eval, iha, ihb]
  | sub a b iha ihb => simp [Expr.eval, iha, ihb]
  | mul a b iha ihb => simp [Expr.eval, iha, ihb]
  | neg a iha => simp [Expr.eval, iha]

theorem Expr.eval_polyEval {R : Type} [CommRing R] (ρ : Var → R[X]) (x : R) (e : Expr) :
    (e.eval ρ).eval x = e.eval (fun v => (ρ v).eval x) :=
  Expr.eval_map (Polynomial.evalRingHom x) ρ e

/-! ## The α-fold -/

theorem hornerFold_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (α : R)
    (vs : List R) : φ (hornerFold α vs) = hornerFold (φ α) (vs.map φ) := by
  unfold hornerFold
  suffices h : ∀ (acc : R), φ (vs.foldl (fun acc v => acc * α + v) acc) =
      (vs.map φ).foldl (fun acc v => acc * φ α + v) (φ acc) by simpa using h 0
  induction vs with
  | nil => intro acc; rfl
  | cons v vs ih => intro acc; simp [List.foldl, ih]

/-- The polynomial whose value at `α` is the α-fold. -/
noncomputable def hornerPoly {R : Type*} [CommRing R] (vs : List R) : R[X] :=
  hornerFold X (vs.map C)

theorem hornerFold_eq_eval {R : Type*} [CommRing R] (α : R) (vs : List R) :
    hornerFold α vs = (hornerPoly vs).eval α := by
  rw [hornerPoly, ← Polynomial.coe_evalRingHom, hornerFold_map]
  simp [List.map_map, Function.comp_def]

theorem hornerPoly_foldl {R : Type*} [CommRing R] (vs : List R) (acc : R[X]) :
    (vs.map C).foldl (fun acc v => acc * X + v) acc = acc * X ^ vs.length + hornerPoly vs := by
  induction vs generalizing acc with
  | nil => simp [hornerPoly, hornerFold]
  | cons v vs ih =>
    simp only [List.map_cons, List.foldl_cons, List.length_cons, hornerPoly, hornerFold] at *
    rw [ih, ih (0 * X + C v)]
    ring

theorem hornerPoly_cons {R : Type*} [CommRing R] (v : R) (vs : List R) :
    hornerPoly (v :: vs) = C v * X ^ vs.length + hornerPoly vs := by
  have h := hornerPoly_foldl vs (0 * X + C v)
  simp only [zero_mul, zero_add] at h
  rw [← h, hornerPoly, hornerFold, List.map_cons, List.foldl_cons, zero_mul, zero_add]

theorem hornerPoly_degree_lt {R : Type*} [CommRing R] (vs : List R) :
    (hornerPoly vs).degree < vs.length := by
  induction vs with
  | nil => simp [hornerPoly, hornerFold]
  | cons v vs ih =>
    rw [hornerPoly_cons, List.length_cons]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast Nat.lt_succ_self _)
    · exact lt_trans ih (by exact_mod_cast Nat.lt_succ_self _)

theorem hornerPoly_natDegree_lt {R : Type*} [CommRing R] (vs : List R) :
    (hornerPoly vs).natDegree < max vs.length 1 := by
  have h := hornerPoly_degree_lt vs
  by_cases h0 : hornerPoly vs = 0
  · rw [h0]; simp
  · rw [degree_eq_natDegree h0] at h
    exact lt_of_lt_of_le (by exact_mod_cast h) (le_max_left _ _)

/-- The fold polynomial vanishes only if every value does. -/
theorem hornerPoly_eq_zero_iff {R : Type*} [CommRing R] (vs : List R) :
    hornerPoly vs = 0 ↔ ∀ v ∈ vs, v = 0 := by
  induction vs with
  | nil => simp [hornerPoly, hornerFold]
  | cons v vs ih =>
    rw [hornerPoly_cons, List.forall_mem_cons, ← ih]
    constructor
    · intro h
      have hc := congrArg (fun p => p.coeff vs.length) h
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at hc
      rw [coeff_eq_zero_of_degree_lt (hornerPoly_degree_lt vs), add_zero] at hc
      subst hc
      simpa using h
    · rintro ⟨rfl, h⟩; simp [h]

/-! ## Lagrange selectors -/

/-- `(x − r) · lagSel r n (x) = xⁿ − rⁿ`. -/
theorem lagSel_mul (r x : K) (n : ℕ) :
    (x - r) * (lagSel r n).eval x = x ^ n - r ^ n := by
  rw [← geom_sum₂_mul, mul_comm, lagSel, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

/-- At its own root the selector is the derivative of `Xⁿ − rⁿ`: `n · r^{n−1}`. -/
theorem lagSel_eval_self (r : K) (n : ℕ) : (lagSel r n).eval r = (n : K) * r ^ (n - 1) := by
  rw [lagSel, eval_finsetSum]
  have : ∀ k ∈ Finset.range n, (C (r ^ (n - 1 - k)) * X ^ k).eval r = r ^ (n - 1) := by
    intro k hk
    have := Finset.mem_range.mp hk
    simp only [eval_mul, eval_C, eval_pow, eval_X, ← pow_add]
    congr 1; omega
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## Variables -/

/-- Every variable of `e` satisfies `P`. -/
def Expr.varsOK (P : Var → Bool) : Expr → Bool
  | .var v => P v
  | .const _ => true
  | .add a b => a.varsOK P && b.varsOK P
  | .sub a b => a.varsOK P && b.varsOK P
  | .mul a b => a.varsOK P && b.varsOK P
  | .neg a => a.varsOK P

theorem Expr.eval_congr {R : Type} [CommRing R] (P : Var → Bool) (ρ₁ ρ₂ : Var → R)
    (h : ∀ v, P v = true → ρ₁ v = ρ₂ v) (e : Expr) (he : e.varsOK P = true) :
    e.eval ρ₁ = e.eval ρ₂ := by
  induction e with
  | var v => exact h v he
  | const c => rfl
  | add a b iha ihb =>
    simp only [Expr.varsOK, Bool.and_eq_true] at he; simp [Expr.eval, iha he.1, ihb he.2]
  | sub a b iha ihb =>
    simp only [Expr.varsOK, Bool.and_eq_true] at he; simp [Expr.eval, iha he.1, ihb he.2]
  | mul a b iha ihb =>
    simp only [Expr.varsOK, Bool.and_eq_true] at he; simp [Expr.eval, iha he.1, ihb he.2]
  | neg a iha => simp only [Expr.varsOK] at he; simp [Expr.eval, iha he]

end Verifier
