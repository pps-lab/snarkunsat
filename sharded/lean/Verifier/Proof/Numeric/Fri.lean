import Mathlib.LinearAlgebra.Lagrange
import Verifier.Proof.Numeric.Lde
import Verifier.Exec.Fri
import Verifier.Exec.Verify

/-!
# The numeric helpers of the FRI verifier

Functional correctness of the arithmetic of `Verifier/Exec/Fri.lean` and of the two
vanishing-polynomial helpers of `Verifier/Exec/Verify.lean`, read in `Fp` / `K`:

* `queryPoint_toF` — the queried point of a matrix of LDE height `2^lh` is
  `7 · ω_lh ^ reverseBits (index >>> (logMax − lh)) lh`;
* `lagrangeAt_spec` — on `2^logN` distinct points with a common `2^logN`-th power (a coset of
  `⟨ω_logN⟩`), `lagrangeAt` evaluates the Lagrange interpolant (`Lagrange.interpolate`) at
  `z`, through both of its branches (`z` a node, and the barycentric formula
  `bary_formula`);
* `foldRow_spec` — `foldRow` evaluates at `β` the interpolant through the fiber
  `foldPoint index lh la i = ω_{lh+la}^{rev(index, lh)} · ω_la^{rev(i, la)}`, `i < 2^la`, with
  values `evals[i]`; the fiber is exactly the set of `2^la`-th roots of `ω_lh^{rev(index, lh)}`
  (`foldPoint_pow`, `foldPoint_injective`, `foldPoint_surj`);
* `vanishingAt_toK` — `Z(x) = (x / shift)^(2^logSize) − 1`;
* `quotientAt_toK'` — the recombination of the quotient chunks at `ζ`.
-/

namespace Verifier

open Soundness.Model Finset Polynomial

namespace Numeric

/-! ## `queryPoint` -/

/-- **The queried point**: `queryPoint logMax lh index = 7 · ω_lh ^ rev(index >>> (logMax − lh))`
(`>>>` is division by `2^(logMax − lh)`, `Nat.shiftRight_eq_div_pow`). -/
theorem queryPoint_toF (logMax lh index : ℕ) (hlh : lh ≤ 64) :
    (queryPoint logMax lh index).toF =
      7 * ωF lh ^ reverseBits (index >>> (logMax - lh)) lh := by
  unfold queryPoint
  rw [FE.toF_mul, FE.toF_GEN, FE.toF_pow]
  congr 2
  apply UInt64.toNat_ofNat_of_lt'
  exact lt_of_lt_of_le (reverseBits_lt _ _) (Nat.pow_le_pow_right (by norm_num) hlh)

/-! ## Barycentric interpolation on a coset -/

section Bary

variable {F : Type*} [Field F]

/-- The nodal polynomial of `n` distinct `n`-th roots of `c` is `X^n − c`. -/
theorem nodal_eq_X_pow_sub_C {n : ℕ} (hn : 0 < n) (v : Fin n → F)
    (hv : Function.Injective v) (c : F) (hpow : ∀ i, v i ^ n = c) :
    Lagrange.nodal univ v = X ^ n - C c := by
  classical
  have hcard : (univ.image v).card = n := by
    rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin]
  have hdeg : (Lagrange.nodal univ v).degree = n := by
    rw [Lagrange.degree_nodal, card_univ, Fintype.card_fin]
  refine eq_of_degree_sub_lt_of_eval_finset_eq (univ.image v) ?_ ?_
  · rw [hcard, ← hdeg]
    apply degree_sub_lt_left
    · rw [hdeg, degree_X_pow_sub_C hn]
    · exact Lagrange.nodal_monic.ne_zero
    · rw [Lagrange.nodal_monic.leadingCoeff, (monic_X_pow_sub_C c hn.ne').leadingCoeff]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    rw [Lagrange.eval_nodal_at_node (mem_univ i)]
    simp [hpow i]

/-- **Barycentric formula on a coset.**  If the `n` distinct nodes `v i` all have
`v i ^ n = c ≠ 0`, the interpolant at a non-node `z` is
`(Σ_i r_i · (v_i / (n·c)) / (z − v_i)) · Π_i (z − v_i)`. -/
theorem bary_formula {n : ℕ} (hn : (n : F) ≠ 0) (v : Fin n → F)
    (hv : Function.Injective v) (c : F) (hc : c ≠ 0) (hpow : ∀ i, v i ^ n = c)
    (r : Fin n → F) (z : F) (hz : ∀ i, z ≠ v i) :
    (Lagrange.interpolate univ v r).eval z =
      (∑ i, r i * (v i * ((n : F) * c)⁻¹) * (z - v i)⁻¹) * ∏ i, (z - v i) := by
  classical
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by simp [h])
  rw [Lagrange.eval_interpolate_not_at_node r (fun i _ => hz i), Lagrange.eval_nodal, mul_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hvi : v i ≠ 0 := by
    intro h0; apply hc; rw [← hpow i, h0, zero_pow hn0.ne']
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
    ← Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i),
    nodal_eq_X_pow_sub_C hn0 v hv c hpow]
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
    eval_pow, eval_X]
  have hc' : c = v i ^ (n - 1) * v i := by
    rw [← pow_succ, Nat.sub_add_cancel hn0, hpow i]
  rw [hc']
  have : v i ^ (n - 1) ≠ 0 := pow_ne_zero _ hvi
  field_simp

end Bary

/-! ## `lagrangeAt` -/

theorem forIn_find {α : Type} (l : List α) (P : α → Bool) (g : α → EF)
    (f : α → Option EF × Unit → Id (ForInStep (Option EF × Unit)))
    (hf : ∀ a b, f a b = if P a then pure (.done (some (g a), ())) else pure (.yield (none, ()))) :
    (Id.run (forIn l (none, ()) f)).1 = (l.find? P).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, hf]
    by_cases h : P a
    · simp [h]
    · simp [h]; exact ih

theorem foldl_bary {α : Type} (l : List α) (G H : α → EF) : ∀ r0 l0 : EF,
    (l.foldl (fun b a => (b.1 + G a, b.2 * H a)) (r0, l0)).1.toK =
      r0.toK + (l.map fun a => (G a).toK).sum ∧
    (l.foldl (fun b a => (b.1 + G a, b.2 * H a)) (r0, l0)).2.toK =
      l0.toK * (l.map fun a => (H a).toK).prod := by
  induction l with
  | nil => intro r0 l0; simp
  | cons a l ih =>
    intro r0 l0
    obtain ⟨h1, h2⟩ := ih (r0 + G a) (l0 * H a)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.prod_cons]
    rw [h1, h2, EF.toK_add, EF.toK_mul]
    constructor <;> ring

/-- `xs.toList.zip ys.toList`, as a list indexed by `Fin n`. -/
theorem zip_eq_ofFn (xs : Array FE) (ys : Array EF) {n : ℕ} (hx : xs.size = n)
    (hy : ys.size = n) :
    xs.toList.zip ys.toList =
      List.ofFn (fun i : Fin n => (xs.getD i FE.zero, ys.getD i EF.zero)) := by
  apply List.ext_getElem
  · simp [hx, hy]
  · intro i h1 h2
    simp only [List.getElem_zip, Array.getElem_toList, List.getElem_ofFn]
    have hi : i < n := by simpa using h2
    simp [Array.getD_eq_getD_getElem?, hx, hy, hi]

/-- **`lagrangeAt` evaluates the Lagrange interpolant.**  If the `2^logN` words `xs` denote
distinct field elements with a common nonzero `2^logN`-th power (e.g. a coset of
`⟨ω_logN⟩`, in any order), and `ys` has the same length, then `lagrangeAt xs ys z logN`
denotes the value at `z` of the interpolant through the points `xs[i]` with values `ys[i]`. -/
theorem lagrangeAt_spec (xs : Array FE) (ys : Array EF) (z : EF) {logN : ℕ} (hlog : logN ≤ 32)
    (hx : xs.size = 2 ^ logN) (hy : ys.size = 2 ^ logN)
    (hinj : ∀ i < 2 ^ logN, ∀ j < 2 ^ logN,
      (xs.getD i FE.zero).toF = (xs.getD j FE.zero).toF → i = j)
    (hpow : ∀ i < 2 ^ logN,
      (xs.getD i FE.zero).toF ^ 2 ^ logN = (xs.getD 0 FE.zero).toF ^ 2 ^ logN)
    (h0 : (xs.getD 0 FE.zero).toF ≠ 0) :
    (lagrangeAt xs ys z logN).toK =
      (Lagrange.interpolate (univ : Finset (Fin (2 ^ logN)))
        (fun i => ι (xs.getD i FE.zero).toF) (fun i => (ys.getD i EF.zero).toK)).eval z.toK := by
  set v : Fin (2 ^ logN) → K := fun i => ι (xs.getD i FE.zero).toF with hv_def
  have hv : Function.Injective v := fun i j h =>
    Fin.ext (hinj i i.2 j j.2 ((algebraMap Fp K).injective h))
  have hzip := zip_eq_ofFn xs ys hx hy
  unfold lagrangeAt
  simp only [Id.run_bind]
  rw [forIn_find (P := fun p => (z - EF.ofBase p.1).isZero) (g := Prod.snd) _ _
    (fun _ _ => rfl)]
  split
  · -- `z` is a node
    rename_i r heq
    obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp heq
    have hmem := List.mem_of_find?_eq_some hfind
    have hP := List.find?_some hfind
    rw [hzip] at hmem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
    simp only [EF.isZero_iff, EF.toK_sub, EF.toK_ofBase, sub_eq_zero] at hP
    show (ys.getD i EF.zero).toK = _
    rw [hP]
    exact (Lagrange.eval_interpolate_at_node (s := univ) (v := v) (i := i)
      (fun i => (ys.getD i EF.zero).toK) (fun a _ b _ h => hv h) (mem_univ i)).symm
  · -- `z` is not a node: the barycentric formula
    rename_i heq
    have hfind := Option.map_eq_none_iff.mp heq
    rw [List.forIn_pure_yield_eq_foldl]
    have hz : ∀ i, z.toK ≠ v i := by
      intro i hzi
      have hmem : (xs.getD i FE.zero, ys.getD i EF.zero) ∈ xs.toList.zip ys.toList := by
        rw [hzip]; exact List.mem_ofFn.mpr ⟨i, rfl⟩
      have := List.find?_eq_none.mp hfind _ hmem
      apply this
      rw [EF.isZero_iff, EF.toK_sub, EF.toK_ofBase, sub_eq_zero]
      exact hzi
    obtain ⟨b1, b2⟩ := foldl_bary (xs.toList.zip ys.toList)
      (fun x => x.2 * EF.ofBase (x.1 * (FE.ofNat xs.size * FE.powTwo logN (xs.getD 0 FE.zero)).inv) *
        (z - EF.ofBase x.1).inv)
      (fun x => z - EF.ofBase x.1) EF.zero EF.one
    change EF.toK ((List.foldl _ (EF.zero, EF.one) (xs.toList.zip ys.toList)).1 *
      (List.foldl _ (EF.zero, EF.one) (xs.toList.zip ys.toList)).2) = _
    rw [EF.toK_mul, b1, b2, EF.toK_zero, EF.toK_one, zero_add, one_mul, hzip, List.map_ofFn,
      List.map_ofFn, List.sum_ofFn, List.prod_ofFn]
    have hn : ((2 ^ logN : ℕ) : K) ≠ 0 := two_pow_ne_zero_K hlog
    have hc : ι ((xs.getD 0 FE.zero).toF ^ 2 ^ logN) ≠ 0 :=
      (map_ne_zero ι).mpr (pow_ne_zero _ h0)
    rw [bary_formula (by exact_mod_cast hn) v hv _ hc (fun i => by
        rw [hv_def]; simp only; rw [← map_pow, hpow i i.2])
      _ _ hz]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, EF.toK_mul, EF.toK_inv, EF.toK_sub, EF.toK_ofBase,
        FE.toF_mul, FE.toF_inv, FE.toF_ofNat, FE.toF_powTwo, hx, hv_def]
      rw [map_mul, map_inv₀, map_mul, map_natCast]
    · refine prod_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, EF.toK_sub, EF.toK_ofBase, hv_def]

/-! ## `foldRow` -/

/-- The `i`-th point of the fiber `foldRow index logHeight logArity` interpolates on:
`ω_{lh+la}^{rev(index, lh)} · ω_la^{rev(i, la)}`.  Row entry `i` (`evals[i]`) is the value at
this point. -/
def foldPoint (index logHeight logArity i : ℕ) : Fp :=
  ωF (logHeight + logArity) ^ reverseBits index logHeight * ωF logArity ^ reverseBits i logArity

/-- The points `foldRow` builds, as words. -/
def foldXs (index logHeight logArity : ℕ) : Array FE :=
  let arity := 2 ^ logArity
  let start := (twoAdicGen (logHeight + logArity)).pow (reverseBits index logHeight).toUInt64
  let g := twoAdicGen logArity
  let xs0 := (Array.range arity).map fun k => start * g.pow k.toUInt64
  (Array.range arity).map fun i => xs0.getD (reverseBits i logArity) FE.zero

theorem foldRow_eq (index logHeight logArity : ℕ) (beta : EF) (evals : Array EF) :
    foldRow index logHeight logArity beta evals =
      lagrangeAt (foldXs index logHeight logArity) evals beta logArity := rfl

theorem size_foldXs (index lh la : ℕ) : (foldXs index lh la).size = 2 ^ la := by
  simp [foldXs]

theorem getD_foldXs (index lh la : ℕ) (h : lh + la ≤ 32) {i : ℕ} (hi : i < 2 ^ la) :
    ((foldXs index lh la).getD i FE.zero).toF = foldPoint index lh la i := by
  have h64 : ∀ {m b : ℕ}, m < 2 ^ b → b ≤ 32 → m < 2 ^ 64 := fun hm hb =>
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold foldXs
  simp only
  rw [getD_map_range _ _ hi, getD_map_range _ _ (reverseBits_lt _ _), FE.toF_mul, FE.toF_pow,
    FE.toF_pow, UInt64.toNat_ofNat_of_lt' (h64 (reverseBits_lt _ _) (by omega : lh ≤ 32)),
    UInt64.toNat_ofNat_of_lt' (h64 (reverseBits_lt _ _) (by omega : la ≤ 32))]
  rfl

theorem foldPoint_ne_zero (index lh la i : ℕ) (h : lh + la ≤ 32) :
    foldPoint index lh la i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (ωF_ne_zero h)) (pow_ne_zero _ (ωF_ne_zero (by omega)))

/-- Every fiber point is a `2^la`-th root of the folded point `ω_lh^{rev(index, lh)}`. -/
theorem foldPoint_pow (index lh la i : ℕ) (h : lh + la ≤ 32) :
    foldPoint index lh la i ^ 2 ^ la = ωF lh ^ reverseBits index lh := by
  unfold foldPoint
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (reverseBits index lh), pow_mul,
    ωF_pow_two_pow h, mul_comm (reverseBits i la), pow_mul, ωF_pow_n (by omega), one_pow,
    mul_one]

/-- The `2^la` fiber points are distinct. -/
theorem foldPoint_injective (index lh la : ℕ) (h : lh + la ≤ 32) {i j : ℕ} (hi : i < 2 ^ la)
    (hj : j < 2 ^ la) (hij : foldPoint index lh la i = foldPoint index lh la j) : i = j := by
  unfold foldPoint at hij
  have := mul_left_cancel₀ (pow_ne_zero _ (ωF_ne_zero h)) hij
  exact reverseBits_injOn hi hj
    (ωF_pow_inj (by omega) (reverseBits_lt _ _) (reverseBits_lt _ _) this)

/-- The fiber is all of the `2^la`-th roots of the folded point. -/
theorem foldPoint_surj (index lh la : ℕ) (h : lh + la ≤ 32) {x : Fp}
    (hx : x ^ 2 ^ la = ωF lh ^ reverseBits index lh) :
    ∃ i < 2 ^ la, foldPoint index lh la i = x := by
  have : NeZero (2 ^ la) := ⟨by positivity⟩
  set s := ωF (lh + la) ^ reverseBits index lh with hs
  have hs0 : s ≠ 0 := pow_ne_zero _ (ωF_ne_zero h)
  have hspow : s ^ 2 ^ la = ωF lh ^ reverseBits index lh := by
    have := foldPoint_pow index lh la 0 h
    rwa [foldPoint, reverseBits_zero_left, pow_zero, mul_one] at this
  have h1 : (x / s) ^ 2 ^ la = 1 := by
    rw [div_pow, hx, hspow, div_self (pow_ne_zero _ (ωF_ne_zero (by omega)))]
  obtain ⟨t, ht, hts⟩ := (ωF_isPrimitiveRoot (n := la) (by omega)).eq_pow_of_pow_eq_one h1
  refine ⟨reverseBits t la, reverseBits_lt _ _, ?_⟩
  unfold foldPoint
  rw [← hs, reverseBits_reverseBits ht, hts]
  field_simp

/-- The fiber of `foldRow (idx >>> la) lh la` contains the point of `idx` (at height
`lh + la`, bit-reversed order) at position `idx % 2^la`: this is the position `verifyQuery`
puts the current folded value at. -/
theorem foldPoint_self (idx lh la : ℕ) (h : lh + la ≤ 32) :
    foldPoint (idx >>> la) lh la (idx % 2 ^ la) = ωF (lh + la) ^ reverseBits idx (lh + la) := by
  rw [foldPoint, reverseBits_add, Nat.shiftRight_eq_div_pow, pow_add, pow_mul',
    show lh + la = la + lh by omega, ωF_pow_two_pow (by omega), mul_comm]

/-- **`foldRow` evaluates the interpolant through the fiber.**  For a row `evals` of
`2^la` values, `foldRow index lh la β evals` is the value at `β` of the interpolant (over `K`)
through the points `foldPoint index lh la i` with values `evals[i]`, `i < 2^la`; these points
are exactly the `2^la`-th roots of `ω_lh^{rev(index, lh)}` (`foldPoint_pow`,
`foldPoint_injective`, `foldPoint_surj`). -/
theorem foldRow_spec (index lh la : ℕ) (beta : EF) (evals : Array EF) (h : lh + la ≤ 32)
    (hev : evals.size = 2 ^ la) :
    (foldRow index lh la beta evals).toK =
      (Lagrange.interpolate (univ : Finset (Fin (2 ^ la)))
        (fun i => ι (foldPoint index lh la i)) (fun i => (evals.getD i EF.zero).toK)).eval
        beta.toK := by
  have hpt : ∀ i < 2 ^ la, ((foldXs index lh la).getD i FE.zero).toF = foldPoint index lh la i :=
    fun i hi => getD_foldXs index lh la h hi
  rw [foldRow_eq, lagrangeAt_spec _ evals beta (by omega) (size_foldXs index lh la) hev
    (fun i hi j hj hij => by
      rw [hpt i hi, hpt j hj] at hij; exact foldPoint_injective index lh la h hi hj hij)
    (fun i hi => by
      rw [hpt i hi, hpt 0 (by positivity), foldPoint_pow _ _ _ _ h, foldPoint_pow _ _ _ _ h])
    (by rw [hpt 0 (by positivity)]; exact foldPoint_ne_zero _ _ _ _ h)]
  have hfun : (fun i : Fin (2 ^ la) => ι ((foldXs index lh la).getD i FE.zero).toF) =
      fun i : Fin (2 ^ la) => ι (foldPoint index lh la i) := funext fun i => by rw [hpt i i.2]
  rw [hfun]

/-! ## Vanishing polynomials and the quotient recombination (`Exec/Verify.lean`) -/

/-- **`vanishingAt`** is the vanishing polynomial of the coset `shift·⟨ω_logSize⟩`:
`Z(x) = (x / shift)^(2^logSize) − 1`. -/
theorem vanishingAt_eq (shift : FE) (logSize : ℕ) (x : EF) :
    (vanishingAt shift logSize x).toK = (x.toK / ι shift.toF) ^ 2 ^ logSize - 1 := by
  rw [vanishingAt, EF.toK_sub, EF.toK_powTwo, EF.toK_smul, EF.toK_one, FE.toF_inv, map_inv₀,
    div_eq_inv_mul]

/-- The shift of the `c`-th quotient chunk domain: `7 · ω_{db+lc}^c`. -/
def chunkPt (db lc c : ℕ) : Fp := 7 * ωF (db + lc) ^ c

theorem toK_foldl_mul2 {α : Type} (g h : α → EF) (l : List α) :
    (l.foldl (fun acc j => acc * g j * h j) EF.one).toK =
      (l.map fun j => (g j).toK * (h j).toK).prod := by
  suffices hs : ∀ a : EF, (l.foldl (fun acc j => acc * g j * h j) a).toK =
      a.toK * (l.map fun j => (g j).toK * (h j).toK).prod by simpa [EF.toK_one] using hs EF.one
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ih, EF.toK_mul, EF.toK_mul]
    ring

theorem list_range_sum {R : Type} [AddCommMonoid R] (k : ℕ) (f : ℕ → R) :
    ((List.range k).map f).sum = ∑ j ∈ range k, f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem list_range_filter_prod {R : Type} [CommMonoid R] (k t : ℕ) (f : ℕ → R) :
    (((List.range k).filter (· ≠ t)).map f).prod = ∏ j ∈ (range k).erase t, f j := by
  rw [← List.prod_toFinset _ ((List.nodup_range).filter _)]
  congr 1; ext x; simp [and_comm]

/-- **`quotientAt`** recombines the quotient chunks at `ζ`:
`Σ_{c < 2^lc} (Π_{j ≠ c} Z_j(ζ) / Z_j(s_c)) · (q_c,0 + q_c,1 · ω)`, where `s_c = chunkPt db lc c`
and `Z_j(x) = (x / s_j)^(2^db) − 1` is the vanishing polynomial of the `j`-th chunk domain. -/
theorem quotientAt_eq (db lc : ℕ) (chunks : Array (Array EF)) (zeta : EF) (hlc : lc ≤ 64) :
    (quotientAt db lc chunks zeta).toK =
      ∑ c ∈ range (2 ^ lc),
        (∏ j ∈ (range (2 ^ lc)).erase c,
            ((zeta.toK / ι (chunkPt db lc j)) ^ 2 ^ db - 1) *
              ((ι (chunkPt db lc c) / ι (chunkPt db lc j)) ^ 2 ^ db - 1)⁻¹) *
          (((chunks.getD c #[]).getD 0 EF.zero).toK +
            ((chunks.getD c #[]).getD 1 EF.zero).toK * ωK) := by
  have hpt : ∀ c < 2 ^ lc, (GEN * (twoAdicGen (db + lc)).pow c.toUInt64).toF = chunkPt db lc c :=
    fun c hc => by
      rw [FE.toF_mul, FE.toF_GEN, FE.toF_pow, chunkPt, UInt64.toNat_ofNat_of_lt'
        (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hlc))]
      rfl
  unfold quotientAt
  rw [EF.toK_sum, List.map_map, ← list_range_sum]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have hc' := List.mem_range.mp hc
  simp only [Function.comp_apply]
  rw [EF.toK_mul, EF.toK_ofCoeffs, toK_foldl_mul2, list_range_filter_prod]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hj' := mem_range.mp (mem_of_mem_erase hj)
  rw [EF.toK_inv, vanishingAt_eq, vanishingAt_eq, EF.toK_ofBase, hpt c hc', hpt j hj']

end Numeric

end Verifier
