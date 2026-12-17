import Mathlib.LinearAlgebra.Lagrange
import Verifier.Proof.Roots
import Verifier.Proof.Numeric.Ntt

/-!
# The low-degree extension of the preprocessed columns

`ldeColumn col logN` (`Verifier/Exec/Dft.lean`) is `coset_lde_batch(col, 1, 7)` followed by
`bit_reverse_rows`.  We prove (`ldeColumn_spec`): if `P` is any polynomial of degree
`< 2^logN` with `P(ω_logN^j) = col[j]` for `j < 2^logN` (there is exactly one,
`exists_interp`), then for every `i < 2^(logN+1)`

  `ldeColumn col logN [i] = P(7 · ω_{logN+1}^(reverseBits i (logN+1)))`,

and the row-wise matrix version (`ldeMatrix_spec`).  So the verifier's recomputed preprocessed
matrices are the bit-reversed evaluations of the interpolants of the honest columns on the
coset `7·⟨ω_{logN+1}⟩`, i.e. exactly what an honest prover commits to.

The proof: `intt` gives the coefficients of the interpolant (`intt_coeffPoly_eval`, by
orthogonality of the characters of `⟨ω_logN⟩`); scaling the `j`-th by `7^j` and padding to
length `2^(logN+1)` makes `ntt` evaluate the polynomial at `7·ω_{logN+1}^i` (`ntt_spec`).
-/

namespace Verifier

open Soundness.Model Finset Polynomial

namespace Numeric

/-! ## Polynomials from coefficient vectors -/

/-- `Σ_{j < n} c_j X^j`. -/
noncomputable def coeffPoly (c : ℕ → Fp) (n : ℕ) : Fp[X] := ∑ j ∈ range n, C (c j) * X ^ j

theorem eval_coeffPoly (c : ℕ → Fp) (n : ℕ) (x : Fp) :
    (coeffPoly c n).eval x = ∑ j ∈ range n, c j * x ^ j := by
  simp [coeffPoly, eval_finsetSum]

theorem degree_coeffPoly_lt (c : ℕ → Fp) (n : ℕ) : (coeffPoly c n).degree < n := by
  rw [← mem_degreeLT]
  exact Submodule.sum_mem _ fun j hj => mem_degreeLT.mpr
    (lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast mem_range.mp hj))

/-- Character orthogonality on `⟨ω_logN⟩`. -/
theorem sum_ωF_pow_mul_inv {logN : ℕ} (h : logN ≤ 32) {m l : ℕ} (hm : m < 2 ^ logN)
    (hl : l < 2 ^ logN) :
    ∑ j ∈ range (2 ^ logN), (ωF logN ^ m * (ωF logN)⁻¹ ^ l) ^ j =
      if m = l then ((2 ^ logN : ℕ) : Fp) else 0 := by
  have hne := ωF_ne_zero h
  split_ifs with hml
  · subst hml
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hne)]
    simp
  · set ζ := ωF logN ^ m * (ωF logN)⁻¹ ^ l
    have hζ : ζ ≠ 1 := by
      intro h1
      apply hml
      apply ωF_pow_inj h hm hl
      have h1' : ωF logN ^ m * (ωF logN ^ l)⁻¹ = 1 := by rw [← inv_pow]; exact h1
      exact (mul_inv_eq_one₀ (pow_ne_zero _ hne)).mp h1'
    have hζn : ζ ^ 2 ^ logN = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, inv_pow, mul_comm m, mul_comm l, pow_mul, pow_mul,
        ωF_pow_n h]
      simp
    have := geom_sum_mul ζ (2 ^ logN)
    rw [hζn, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hζ)

/-- The coefficients returned by `intt` are those of the interpolant. -/
theorem intt_coeffPoly_eval (col : Array FE) {logN : ℕ} (h : logN ≤ 32) {m : ℕ}
    (hm : m < 2 ^ logN) :
    (coeffPoly (val (intt col logN)) (2 ^ logN)).eval (ωF logN ^ m) = val col m := by
  obtain ⟨-, hi⟩ := intt_spec col h
  rw [eval_coeffPoly]
  rw [sum_congr rfl fun j hj => by rw [hi j (mem_range.mp hj)]]
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  have hn : ((2 ^ logN : ℕ) : Fp) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hle : goldilocks ≤ 2 ^ logN := Nat.le_of_dvd (by positivity) hd
    have : 2 ^ logN ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) h
    unfold goldilocks at hle; omega
  calc ∑ l ∈ range (2 ^ logN), ∑ j ∈ range (2 ^ logN),
        ((2 ^ logN : ℕ) : Fp)⁻¹ * (val col l * (ωF logN)⁻¹ ^ (j * l)) * (ωF logN ^ m) ^ j
      = ∑ l ∈ range (2 ^ logN), ((2 ^ logN : ℕ) : Fp)⁻¹ * val col l *
          ∑ j ∈ range (2 ^ logN), (ωF logN ^ m * (ωF logN)⁻¹ ^ l) ^ j := by
        refine sum_congr rfl fun l _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l j]
        ring
    _ = ∑ l ∈ range (2 ^ logN), if l = m then val col m else 0 := by
        refine sum_congr rfl fun l hl => ?_
        rw [sum_ωF_pow_mul_inv h hm (mem_range.mp hl)]
        by_cases hlm : l = m
        · subst hlm; rw [ite_eq_left rfl, ite_eq_left rfl, mul_comm _ (val col l), mul_assoc,
            inv_mul_cancel₀ hn, mul_one]
        · rw [ite_eq_right (Ne.symm hlm), ite_eq_right hlm, mul_zero]
    _ = val col m := by rw [sum_ite_eq' (range (2 ^ logN)) m, ite_eq_left (mem_range.mpr hm)]

/-- A polynomial of degree `< 2^logN` is determined by its values on `⟨ω_logN⟩`. -/
theorem eq_of_eval_ωF {logN : ℕ} (h : logN ≤ 32) {P Q : Fp[X]} (hP : P.degree < 2 ^ logN)
    (hQ : Q.degree < 2 ^ logN) (hPQ : ∀ j < 2 ^ logN, P.eval (ωF logN ^ j) = Q.eval (ωF logN ^ j)) :
    P = Q := by
  have hcard : ((range (2 ^ logN)).image (ωF logN ^ ·)).card = 2 ^ logN := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb hab
    exact ωF_pow_inj h (mem_range.mp ha) (mem_range.mp hb) hab
  refine eq_of_degree_sub_lt_of_eval_finset_eq ((range (2 ^ logN)).image (ωF logN ^ ·)) ?_ ?_
  · rw [hcard]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (by exact_mod_cast hP) (by exact_mod_cast hQ))
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact hPQ j (mem_range.mp hj)

/-- The interpolant through the values of `col` on `⟨ω_logN⟩` exists. -/
theorem exists_interp (col : Array FE) {logN : ℕ} (h : logN ≤ 32) :
    ∃ P : Fp[X], P.degree < 2 ^ logN ∧ ∀ j < 2 ^ logN, P.eval (ωF logN ^ j) = val col j :=
  ⟨_, by exact_mod_cast degree_coeffPoly_lt _ _, fun _ hj => intt_coeffPoly_eval col h hj⟩

/-! ## The two loops of `ldeColumn` -/

theorem val_push (v : Array FE) (x : FE) (j : ℕ) :
    val (v.push x) j = if j = v.size then x.toF else val v j := by
  unfold val
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

theorem val_of_size_le (v : Array FE) {j : ℕ} (hj : v.size ≤ j) : val v j = 0 := by
  unfold val
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hj]
  exact FE.toF_zero

theorem getD_map_range {α : Type} (N : ℕ) (g : ℕ → α) {i : ℕ} (hi : i < N) (d : α) :
    ((Array.range N).map g).getD i d = g i := by
  simp [Array.getD_eq_getD_getElem?, hi]

theorem val_map_range (N : ℕ) (g : ℕ → FE) {i : ℕ} (hi : i < N) :
    val ((Array.range N).map g) i = (g i).toF := by
  unfold val; rw [getD_map_range _ _ hi]

/-- The scaled coefficient vector `(c_j · 7^j)_j`, padded with `2^logN` zeros. -/
def ldeScaled (coeffs : Array FE) (logN : ℕ) : Array FE :=
  Id.run (forIn [:2 ^ logN] (Id.run (forIn coeffs (Array.mkEmpty (2 ^ (logN + 1)), FE.one)
    fun c st => pure (ForInStep.yield (st.1.push (c * st.2), st.2 * GEN)))).1
    fun _ sc => pure (ForInStep.yield (sc.push FE.zero)))

theorem ldeColumn_eq (col : Array FE) (logN : ℕ) :
    ldeColumn col logN =
      (Array.range (2 ^ (logN + 1))).map fun i =>
        (ntt (ldeScaled (intt col logN) logN) (logN + 1) (twoAdicGen (logN + 1))).getD
          (reverseBits i (logN + 1)) FE.zero := rfl

theorem ldeScaled_spec (coeffs : Array FE) (logN : ℕ) (hc : coeffs.size = 2 ^ logN) :
    (ldeScaled coeffs logN).size = 2 ^ (logN + 1) ∧ ∀ j,
      val (ldeScaled coeffs logN) j = if j < 2 ^ logN then val coeffs j * 7 ^ j else 0 := by
  unfold ldeScaled
  rw [← Array.forIn_toList]
  obtain ⟨s1, -, v1⟩ := forIn_list_inv coeffs.toList
    (init := (Array.mkEmpty (2 ^ (logN + 1)), FE.one))
    (f := fun c st => pure (ForInStep.yield (st.1.push (c * st.2), st.2 * GEN)))
    (fun k (st : Array FE × FE) => st.1.size = k ∧ st.2.toF = 7 ^ k ∧
      ∀ j, val st.1 j = if j < k then val coeffs j * 7 ^ j else 0)
    ⟨rfl, by simp [FE.toF_one], fun j => by
      rw [ite_eq_right (by omega)]; exact val_of_size_le _ (by simp [Array.mkEmpty])⟩
    (by
      rintro k hk ⟨sc, s⟩ ⟨hs, hss, hv⟩
      dsimp only at hs hss hv
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · simp [hs]
      · simp only; rw [FE.toF_mul, hss, FE.toF_GEN, pow_succ]
      · intro j
        simp only
        rw [val_push, hs, hv]
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left rfl, ite_eq_left (by omega), FE.toF_mul, hss, Array.getElem_toList]
          unfold val
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hk)]
          rfl
        · rw [ite_eq_right hjk]
          by_cases hj : j < k
          · rw [ite_eq_left hj, ite_eq_left (by omega)]
          · rw [ite_eq_right hj, ite_eq_right (by omega)])
  simp only [Array.length_toList, hc] at s1 v1
  obtain ⟨s2, v2⟩ := forIn_range_inv (n := 2 ^ logN)
    (init := (Id.run (forIn coeffs.toList (Array.mkEmpty (2 ^ (logN + 1)), FE.one)
      fun c st => pure (ForInStep.yield (st.1.push (c * st.2), st.2 * GEN)))).1)
    (f := fun _ sc => pure (ForInStep.yield (sc.push FE.zero)))
    (fun k (sc : Array FE) => sc.size = 2 ^ logN + k ∧
      ∀ j, val sc j = if j < 2 ^ logN then val coeffs j * 7 ^ j else 0)
    ⟨by simpa using s1, v1⟩
    (by
      rintro k hk sc ⟨hs, hv⟩
      refine ⟨_, rfl, by simp [hs]; ring, fun j => ?_⟩
      rw [val_push, hv]
      split_ifs with h1 h2 <;> first | omega | exact FE.toF_zero | rfl)
  exact ⟨by rw [s2]; ring, v2⟩

/-! ## `ldeColumn` -/

/-- **The LDE of one column.**  For the interpolant `P` (degree `< 2^logN`, `P(ω_logN^j) =
col[j]`), entry `i` of `ldeColumn col logN` is `P(7 · ω_{logN+1}^(reverseBits i (logN+1)))`. -/
theorem ldeColumn_spec (col : Array FE) {logN : ℕ} (h : logN < 32) (P : Fp[X])
    (hdeg : P.degree < 2 ^ logN) (hP : ∀ j < 2 ^ logN, P.eval (ωF logN ^ j) = val col j) :
    (ldeColumn col logN).size = 2 ^ (logN + 1) ∧ ∀ i < 2 ^ (logN + 1),
      val (ldeColumn col logN) i = P.eval (7 * ωF (logN + 1) ^ reverseBits i (logN + 1)) := by
  have hPQ : P = coeffPoly (val (intt col logN)) (2 ^ logN) :=
    eq_of_eval_ωF h.le hdeg (by exact_mod_cast degree_coeffPoly_lt _ _)
      fun j hj => by rw [hP j hj, intt_coeffPoly_eval col h.le hj]
  subst hPQ
  obtain ⟨hcs, -⟩ := intt_spec col h.le
  obtain ⟨hss, hsv⟩ := ldeScaled_spec (intt col logN) logN hcs
  obtain ⟨hes, hev⟩ := ntt_twoAdicGen_spec (ldeScaled (intt col logN) logN) (logN := logN + 1)
    (by omega)
  rw [ldeColumn_eq]
  refine ⟨by simp, fun i hi => ?_⟩
  rw [val_map_range _ _ hi]
  show val _ _ = _
  rw [hev _ (reverseBits_lt _ _), eval_coeffPoly,
    show 2 ^ (logN + 1) = 2 ^ logN + 2 ^ logN by ring, sum_range_add]
  have hz : ∀ x ∈ range (2 ^ logN), val (ldeScaled (intt col logN) logN) (2 ^ logN + x) *
      ωF (logN + 1) ^ (reverseBits i (logN + 1) * (2 ^ logN + x)) = 0 := fun x _ => by
    rw [hsv, ite_eq_right (by omega), zero_mul]
  rw [sum_eq_zero hz, add_zero]
  refine sum_congr rfl fun j hj => ?_
  rw [hsv, ite_eq_left (mem_range.mp hj), mul_pow, ← pow_mul]
  ring

/-! ## `ldeMatrix` -/

theorem ldeMatrix_column (rows : Array (Array FE)) (c j : ℕ) :
    val (rows.map fun r => r.getD c FE.zero) j = ((rows.getD j #[]).getD c FE.zero).toF := by
  unfold val
  by_cases hj : j < rows.size
  · rw [getD_map_of_lt _ _ hj #[]]
  · have h1 : rows.getD j #[] = #[] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    have h2 : (rows.map fun r => r.getD c FE.zero).getD j FE.zero = FE.zero := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp; omega)]; rfl
    rw [h1, h2]; rfl

/-- **The LDE of a matrix, row by row.**  If `P c` interpolates column `c` of `rows` on
`⟨ω_logN⟩` (degree `< 2^logN`), then row `i` of `ldeMatrix rows width logN` has `width`
entries and its entry `c` is `(P c)(7 · ω_{logN+1}^(reverseBits i (logN+1)))`. -/
theorem ldeMatrix_spec (rows : Array (Array FE)) (width : ℕ) {logN : ℕ} (h : logN < 32)
    (P : ℕ → Fp[X]) (hdeg : ∀ c < width, (P c).degree < 2 ^ logN)
    (hP : ∀ c < width, ∀ j < 2 ^ logN,
      (P c).eval (ωF logN ^ j) = ((rows.getD j #[]).getD c FE.zero).toF) :
    (ldeMatrix rows width logN).size = 2 ^ (logN + 1) ∧ ∀ i < 2 ^ (logN + 1),
      ((ldeMatrix rows width logN).getD i #[]).size = width ∧ ∀ c < width,
        (((ldeMatrix rows width logN).getD i #[]).getD c FE.zero).toF =
          (P c).eval (7 * ωF (logN + 1) ^ reverseBits i (logN + 1)) := by
  unfold ldeMatrix
  refine ⟨by simp, fun i hi => ?_⟩
  rw [getD_map_range _ _ hi]
  refine ⟨by simp, fun c hc => ?_⟩
  rw [getD_map_of_lt _ _ (by simpa using hc) #[], getD_map_range _ _ hc]
  exact (ldeColumn_spec _ h (P c) (hdeg c hc)
    (fun j hj => by rw [hP c hc j hj, ldeMatrix_column])).2 i hi

end Numeric

end Verifier
