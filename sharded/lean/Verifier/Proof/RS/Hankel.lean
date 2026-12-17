import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Hankel matrices of power sums

The algebra behind the Peterson–Gorenstein–Zierler view of Berlekamp–Welch decoding, used by
the proximity-gap proof (`Verifier.Proof.RS.Level`).  For a finite set `E` of points of a
field `K` (the *error positions*) and nonzero weights `c`, the power sums
`σ i = Σ_{y ∈ E} c y * y ^ i` satisfy:

* `det_hankel_eq_zero`: the `ρ × ρ` Hankel matrix `(σ (i + t))` is singular when `|E| < ρ`
  (the error locator `Π_{y ∈ E} (X - y)` gives a kernel vector);
* `det_hankel_ne_zero`: it is nonsingular when `|E| = ρ`;
* `det_locMat_eq_zero_iff`: when `|E| = ρ`, the `(ρ + 1) × (ρ + 1)` matrix obtained by
  appending the row `(x ^ t)_{t ≤ ρ}` to the rows `(σ (i + t))_{t ≤ ρ}` (`i < ρ`) is singular
  exactly when `x ∈ E` — its determinant is (a nonzero multiple of) the error locator at `x`.

The matrices are defined over an arbitrary commutative ring (`hankel`, `locMat`) so that they
can be formed over `K[Z]` and specialized along `Polynomial.eval`.
-/

namespace Verifier.RS

open Polynomial Finset Matrix

section Ring

variable {R : Type*} [CommRing R]

/-- The `ρ × ρ` Hankel matrix `(s (i + t))_{i, t < ρ}` of a sequence `s`. -/
def hankel (s : ℕ → R) (ρ : ℕ) : Matrix (Fin ρ) (Fin ρ) R :=
  Matrix.of fun i t => s (i + t)

/-- The *locator matrix*: the `ρ` rows `(s (i + t))_{t ≤ ρ}` for `i < ρ`, followed by the row
`(x ^ t)_{t ≤ ρ}`. -/
def locMat (s : ℕ → R) (ρ : ℕ) (x : R) : Matrix (Fin (ρ + 1)) (Fin (ρ + 1)) R :=
  Matrix.of fun i t => if (i : ℕ) < ρ then s (i + t) else x ^ (t : ℕ)

theorem hankel_map {S : Type*} [CommRing S] (f : R →+* S) (s : ℕ → R) (ρ : ℕ) :
    f.mapMatrix (hankel s ρ) = hankel (fun i => f (s i)) ρ := by
  ext i t; simp [hankel]

theorem locMat_map {S : Type*} [CommRing S] (f : R →+* S) (s : ℕ → R) (ρ : ℕ) (x : R) :
    f.mapMatrix (locMat s ρ x) = locMat (fun i => f (s i)) ρ (f x) := by
  ext i t; simp only [RingHom.mapMatrix_apply, map_apply, locMat, of_apply]
  split_ifs <;> simp

end Ring

section Field

variable {K : Type*} [Field K]

/-- The polynomial `Σ_{t < m} v t * X ^ t` with coefficient vector `v`. -/
noncomputable def vecPoly {m : ℕ} (v : Fin m → K) : K[X] :=
  ∑ t : Fin m, C (v t) * X ^ (t : ℕ)

theorem eval_vecPoly {m : ℕ} (v : Fin m → K) (y : K) :
    (vecPoly v).eval y = ∑ t : Fin m, v t * y ^ (t : ℕ) := by
  simp [vecPoly, eval_finsetSum]

theorem coeff_vecPoly {m : ℕ} (v : Fin m → K) (t : Fin m) : (vecPoly v).coeff t = v t := by
  simp only [vecPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ hb
    simp [Fin.val_ne_of_ne (Ne.symm hb)]
  · simp

theorem natDegree_vecPoly_lt {m : ℕ} (v : Fin m → K) (hm : 0 < m) : (vecPoly v).natDegree < m := by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := m - 1) ?_) (by omega)
  intro t _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  omega

/-- A polynomial of degree `< m` is the `vecPoly` of its first `m` coefficients. -/
theorem vecPoly_coeff_eq {q : K[X]} {m : ℕ} (hq : q.natDegree < m) :
    (vecPoly fun t : Fin m => q.coeff t) = q := by
  apply Polynomial.ext; intro n
  by_cases hn : n < m
  · exact coeff_vecPoly (fun t : Fin m => q.coeff t) ⟨n, hn⟩
  · rw [show q.coeff n = 0 from coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [vecPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right (by omega), mul_zero]

theorem vecPoly_eq_zero {m : ℕ} {v : Fin m → K} (h : vecPoly v = 0) : v = 0 := by
  funext t
  rw [← coeff_vecPoly v t, h, coeff_zero, Pi.zero_apply]

/-- `eval y q = Σ_{t < m} q_t y ^ t` for `natDegree q < m`. -/
theorem eval_eq_sum_fin {q : K[X]} {m : ℕ} (hq : q.natDegree < m) (y : K) :
    q.eval y = ∑ t : Fin m, q.coeff t * y ^ (t : ℕ) := by
  rw [eval_eq_sum_range' hq, ← Fin.sum_univ_eq_sum_range (fun t => q.coeff t * y ^ t)]

/-- The power sums `σ i = Σ_{y ∈ E} c y * y ^ i`. -/
def psum (E : Finset K) (c : K → K) (i : ℕ) : K := ∑ y ∈ E, c y * y ^ i

/-- A row of a Hankel-type matrix of power sums applied to a vector. -/
theorem row_sum {E : Finset K} {c : K → K} {s : ℕ → K} {N : ℕ} (hs : ∀ j < N, s j = psum E c j)
    {m : ℕ} (i : ℕ) (him : i + m ≤ N) (v : Fin m → K) :
    ∑ t : Fin m, s (i + t) * v t = ∑ y ∈ E, c y * y ^ i * (vecPoly v).eval y := by
  have h1 : ∀ t : Fin m, s (i + t) * v t = ∑ y ∈ E, c y * y ^ i * (v t * y ^ (t : ℕ)) := by
    intro t
    rw [hs _ (by omega), psum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [pow_add]; ring
  simp_rw [h1, eval_vecPoly, Finset.mul_sum]
  exact Finset.sum_comm

/-- If the weighted power sums `Σ_{y ∈ E} a y * y ^ i` vanish for `i < n`, then
`Σ_{y ∈ E} a y * q y = 0` for every `q` of degree `< n`. -/
theorem sum_mul_eval_eq_zero {E : Finset K} {a : K → K} {n : ℕ}
    (h : ∀ i < n, ∑ y ∈ E, a y * y ^ i = 0) {q : K[X]} (hq : q.natDegree < n) :
    ∑ y ∈ E, a y * q.eval y = 0 := by
  simp_rw [eval_eq_sum_range' hq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [show ∑ y ∈ E, a y * (q.coeff i * y ^ i) = q.coeff i * ∑ y ∈ E, a y * y ^ i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring]
  rw [h i (Finset.mem_range.1 hi), mul_zero]

/-- The transposed Vandermonde system on distinct points is injective: if
`Σ_{y ∈ E} a y * y ^ i = 0` for all `i < |E|` then `a` vanishes on `E`. -/
theorem eq_zero_of_psum_eq_zero {E : Finset K} {a : K → K}
    (h : ∀ i < E.card, ∑ y ∈ E, a y * y ^ i = 0) : ∀ y ∈ E, a y = 0 := by
  classical
  intro y₀ hy₀
  set L : K[X] := Lagrange.nodal (E.erase y₀) id
  have hL : L.natDegree < E.card := by
    rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem hy₀]
    have := Finset.card_pos.2 ⟨y₀, hy₀⟩
    omega
  have hsum := sum_mul_eval_eq_zero h hL
  rw [Finset.sum_eq_single y₀] at hsum
  · rcases mul_eq_zero.1 hsum with h0 | h0
    · exact h0
    · exfalso
      rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at h0
      obtain ⟨y, hy, hy0⟩ := h0
      exact (Finset.mem_erase.1 hy).1 (sub_eq_zero.1 hy0).symm
  · intro y hy hne
    rw [Lagrange.eval_nodal, Finset.prod_eq_zero (i := y) (Finset.mem_erase.2 ⟨hne, hy⟩)
      (by simp), mul_zero]
  · intro h'; exact absurd hy₀ h'

/-- The error locator `Π_{y ∈ E} (X - y)`, as a polynomial. -/
noncomputable abbrev locator (E : Finset K) : K[X] := Lagrange.nodal E id

theorem locator_coeff_card (E : Finset K) : (locator E).coeff E.card = 1 := by
  have h := (Lagrange.nodal_monic (s := E) (v := id)).coeff_natDegree
  rwa [Lagrange.natDegree_nodal] at h

theorem eval_locator_eq_zero {E : Finset K} {y : K} (hy : y ∈ E) : (locator E).eval y = 0 := by
  rw [Lagrange.eval_nodal]
  exact Finset.prod_eq_zero hy (by simp)

/-- **Singular Hankel matrix.** With fewer than `ρ` error positions the `ρ × ρ` Hankel matrix
of the power sums is singular. -/
theorem det_hankel_eq_zero {E : Finset K} {c : K → K} {s : ℕ → K} {ρ : ℕ}
    (hs : ∀ i < 2 * ρ, s i = psum E c i) (hE : E.card < ρ) : (hankel s ρ).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨fun t => (locator E).coeff t, ?_, ?_⟩
  · intro h
    have := congr_fun h ⟨E.card, hE⟩
    simp only [Pi.zero_apply] at this
    rw [locator_coeff_card] at this
    exact one_ne_zero this
  · funext i
    simp only [mulVec, dotProduct, hankel, of_apply, Pi.zero_apply]
    rw [row_sum hs i (by omega)]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hdeg : (locator E).natDegree < ρ := by rw [Lagrange.natDegree_nodal]; exact hE
    rw [vecPoly_coeff_eq hdeg, eval_locator_eq_zero hy, mul_zero]

/-- **Nonsingular Hankel matrix.** With exactly `ρ = |E|` error positions (and nonzero
weights) the `ρ × ρ` Hankel matrix of the power sums is nonsingular. -/
theorem det_hankel_ne_zero {E : Finset K} {c : K → K} (hc : ∀ y ∈ E, c y ≠ 0) {s : ℕ → K}
    (hs : ∀ i < 2 * E.card, s i = psum E c i) : (hankel s E.card).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  apply hv
  rcases Nat.eq_zero_or_pos E.card with h0 | hpos
  · funext t; exact absurd t.2 (by omega)
  have h1 : ∀ i < E.card, ∑ y ∈ E, c y * (vecPoly v).eval y * y ^ i = 0 := by
    intro i hi
    have := congr_fun hMv ⟨i, hi⟩
    simp only [mulVec, dotProduct, hankel, of_apply, Pi.zero_apply] at this
    rw [row_sum hs i (by omega)] at this
    rw [← this]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 := eq_zero_of_psum_eq_zero h1
  apply vecPoly_eq_zero
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ E (fun y hy => ?_)
    (natDegree_vecPoly_lt v hpos)
  rcases mul_eq_zero.1 (h2 y hy) with h | h
  · exact absurd h (hc y hy)
  · exact h

/-- **The locator determinant.** With exactly `ρ = |E|` error positions, the locator matrix
at `x` is singular exactly when `x` is an error position. -/
theorem det_locMat_eq_zero_iff {E : Finset K} {c : K → K} (hc : ∀ y ∈ E, c y ≠ 0) {s : ℕ → K}
    (hs : ∀ i < 2 * E.card, s i = psum E c i) (x : K) :
    (locMat s E.card x).det = 0 ↔ x ∈ E := by
  classical
  constructor
  · intro hdet
    by_contra hx
    obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 hdet
    apply hv
    have h1 : ∀ i < E.card, ∑ y ∈ E, c y * (vecPoly v).eval y * y ^ i = 0 := by
      intro i hi
      have := congr_fun hMv ⟨i, by omega⟩
      simp only [mulVec, dotProduct, locMat, of_apply, Pi.zero_apply] at this
      simp only [show (i : ℕ) < E.card from hi, ite_true] at this
      rw [row_sum hs i (by omega)] at this
      rw [← this]
      exact Finset.sum_congr rfl fun y _ => by ring
    have h2 := eq_zero_of_psum_eq_zero h1
    have hlast : (vecPoly v).eval x = 0 := by
      have := congr_fun hMv (Fin.last E.card)
      simp only [mulVec, dotProduct, locMat, of_apply, Pi.zero_apply, Fin.val_last,
        lt_irrefl, ite_false] at this
      rw [eval_vecPoly, ← this]
      exact Finset.sum_congr rfl fun t _ => by ring
    apply vecPoly_eq_zero
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (insert x E) (fun y hy => ?_) ?_
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hlast
      · rcases mul_eq_zero.1 (h2 y hy) with h | h
        · exact absurd h (hc y hy)
        · exact h
    · rw [Finset.card_insert_of_notMem hx]
      exact natDegree_vecPoly_lt v (by omega)
  · intro hx
    rw [← exists_mulVec_eq_zero_iff]
    have hdeg : (locator E).natDegree < E.card + 1 := by
      rw [Lagrange.natDegree_nodal]; omega
    have hvp := vecPoly_coeff_eq hdeg
    refine ⟨fun t => (locator E).coeff t, ?_, ?_⟩
    · intro h
      have := congr_fun h (Fin.last E.card)
      simp only [Pi.zero_apply, Fin.val_last] at this
      rw [locator_coeff_card] at this
      exact one_ne_zero this
    · funext i
      simp only [mulVec, dotProduct, locMat, of_apply, Pi.zero_apply]
      by_cases hi : (i : ℕ) < E.card
      · simp only [hi, ite_true]
        rw [row_sum hs i (by omega)]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [hvp, eval_locator_eq_zero hy, mul_zero]
      · simp only [hi, ite_false]
        have := eval_vecPoly (fun t : Fin (E.card + 1) => (locator E).coeff t) x
        rw [hvp, eval_locator_eq_zero hx] at this
        rw [this]
        exact Finset.sum_congr rfl fun t _ => by ring

end Field

end Verifier.RS
