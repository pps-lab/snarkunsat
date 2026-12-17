import Verifier.Proof.Numeric.All
import Verifier.V4.Proof.FieldSpec
import Verifier.V4.Exec.Verify

/-!
# The numeric helpers of the v4 FRI verifier, read in `K3`

The v4 FRI code (`Verifier/V4/Exec/Fri.lean`) and the vanishing helpers of
`Verifier/V4/Exec/Verify.lean` are `Verifier/Exec/` with the quadratic words `EF` replaced by
the cubic words `EF3`.  The base-field parts are shared, so the results of
`Proof/Numeric/*` ( `foldPoint`, `foldXs`, `ωF_*`, `reverseBits_*`, `bary_formula`) are reused
unchanged; this file redoes only what reads extension words, in `K3`:

* `queryPoint_eq` — `V4.queryPoint` *is* `Verifier.queryPoint` (same body over the shared base field), so
  `queryPoint_toF`: the queried point of LDE height `2^lh` is
  `7 · ω_lh ^ reverseBits (index >>> (logMax − lh)) lh`;
* `lagrangeAt_spec` — on `2^logN` distinct points with a common nonzero `2^logN`-th power,
  `lagrangeAt` evaluates the Lagrange interpolant over `K3` at `z` (both branches);
* `foldRow_spec` — `foldRow index lh la β evals` is the value at `β` of the interpolant through
  the fiber points `foldPoint index lh la i` (`Proof/Numeric/Fri.lean`), with values `evals[i]`;
* `vanishingAt_eq`, `quotientAt_eq` — `Z(x) = (x / shift)^(2^logSize) − 1`, and the
  recombination of the quotient chunks at `ζ` (each chunk three extension coordinates,
  `Σ_i q_{c,i} · ω3^i`).
-/

namespace Verifier.V4

open Soundness.Model Finset Polynomial

namespace Numeric

/-! ## `queryPoint` -/

/-- `V4.queryPoint` is `Verifier.queryPoint`. -/
theorem queryPoint_eq (logMax lh index : ℕ) :
    queryPoint logMax lh index = Verifier.queryPoint logMax lh index := rfl

/-- **The queried point**: `queryPoint logMax lh index = 7 · ω_lh ^ rev(index >>> (logMax − lh))`. -/
theorem queryPoint_toF (logMax lh index : ℕ) (hlh : lh ≤ 64) :
    (queryPoint logMax lh index).toF =
      7 * ωF lh ^ reverseBits (index >>> (logMax - lh)) lh :=
  Verifier.Numeric.queryPoint_toF logMax lh index hlh

/-! ## `lagrangeAt` -/

/-- `2^db ≠ 0` in `K3` for `db ≤ 32`. -/
theorem two_pow_ne_zero_K3 {db : ℕ} (hdb : db ≤ 32) : ((2 ^ db : ℕ) : K3) ≠ 0 := by
  have : ((2 ^ db : ℕ) : Fp) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hle : goldilocks ≤ 2 ^ db := Nat.le_of_dvd (by positivity) hd
    have : 2 ^ db ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hdb
    unfold goldilocks at hle; omega
  intro h
  apply this
  apply ι3_injective
  rw [map_natCast, h, map_zero]

theorem forIn_find {α : Type} (l : List α) (P : α → Bool) (g : α → EF3)
    (f : α → Option EF3 × Unit → Id (ForInStep (Option EF3 × Unit)))
    (hf : ∀ a b, f a b = if P a then pure (.done (some (g a), ())) else pure (.yield (none, ()))) :
    (Id.run (forIn l (none, ()) f)).1 = (l.find? P).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, hf]
    by_cases h : P a
    · simp [h]
    · simp [h]; exact ih

theorem foldl_bary {α : Type} (l : List α) (G H : α → EF3) : ∀ r0 l0 : EF3,
    (l.foldl (fun b a => (b.1 + G a, b.2 * H a)) (r0, l0)).1.toK3 =
      r0.toK3 + (l.map fun a => (G a).toK3).sum ∧
    (l.foldl (fun b a => (b.1 + G a, b.2 * H a)) (r0, l0)).2.toK3 =
      l0.toK3 * (l.map fun a => (H a).toK3).prod := by
  induction l with
  | nil => intro r0 l0; simp
  | cons a l ih =>
    intro r0 l0
    obtain ⟨h1, h2⟩ := ih (r0 + G a) (l0 * H a)
    rw [List.foldl_cons, List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, h1, h2,
      EF3.toK3_add, EF3.toK3_mul]
    constructor <;> ring

/-- `xs.toList.zip ys.toList`, as a list indexed by `Fin n`. -/
theorem zip_eq_ofFn (xs : Array FE) (ys : Array EF3) {n : ℕ} (hx : xs.size = n)
    (hy : ys.size = n) :
    xs.toList.zip ys.toList =
      List.ofFn (fun i : Fin n => (xs.getD i FE.zero, ys.getD i EF3.zero)) := by
  apply List.ext_getElem
  · simp [hx, hy]
  · intro i h1 h2
    simp only [List.getElem_zip, Array.getElem_toList, List.getElem_ofFn]
    have hi : i < n := by simpa using h2
    simp [Array.getD_eq_getD_getElem?, hx, hy, hi]

/-- **`lagrangeAt` evaluates the Lagrange interpolant** (over `K3`).  If the `2^logN` words
`xs` denote distinct field elements with a common nonzero `2^logN`-th power, and `ys` has the
same length, then `lagrangeAt xs ys z logN` denotes the value at `z` of the interpolant through
the points `xs[i]` with values `ys[i]`. -/
theorem lagrangeAt_spec (xs : Array FE) (ys : Array EF3) (z : EF3) {logN : ℕ}
    (hlog : logN ≤ 32) (hx : xs.size = 2 ^ logN) (hy : ys.size = 2 ^ logN)
    (hinj : ∀ i < 2 ^ logN, ∀ j < 2 ^ logN,
      (xs.getD i FE.zero).toF = (xs.getD j FE.zero).toF → i = j)
    (hpow : ∀ i < 2 ^ logN,
      (xs.getD i FE.zero).toF ^ 2 ^ logN = (xs.getD 0 FE.zero).toF ^ 2 ^ logN)
    (h0 : (xs.getD 0 FE.zero).toF ≠ 0) :
    (lagrangeAt xs ys z logN).toK3 =
      (Lagrange.interpolate (univ : Finset (Fin (2 ^ logN)))
        (fun i => ι3 (xs.getD i FE.zero).toF) (fun i => (ys.getD i EF3.zero).toK3)).eval
        z.toK3 := by
  set v : Fin (2 ^ logN) → K3 := fun i => ι3 (xs.getD i FE.zero).toF with hv_def
  have hv : Function.Injective v := fun i j h =>
    Fin.ext (hinj i i.2 j j.2 (ι3_injective h))
  have hzip := zip_eq_ofFn xs ys hx hy
  unfold lagrangeAt
  simp only [Id.run_bind]
  rw [forIn_find (P := fun p => (z - EF3.ofBase p.1).isZero) (g := Prod.snd) _ _
    (fun _ _ => rfl)]
  split
  · -- `z` is a node
    rename_i r heq
    obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp heq
    have hmem := List.mem_of_find?_eq_some hfind
    have hP := List.find?_some hfind
    rw [hzip] at hmem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
    simp only [EF3.isZero_iff, EF3.toK3_sub, EF3.toK3_ofBase, sub_eq_zero] at hP
    show (ys.getD i EF3.zero).toK3 = _
    rw [hP]
    exact (Lagrange.eval_interpolate_at_node (s := univ) (v := v) (i := i)
      (fun i => (ys.getD i EF3.zero).toK3) (fun a _ b _ h => hv h) (mem_univ i)).symm
  · -- `z` is not a node: the barycentric formula
    rename_i heq
    have hfind := Option.map_eq_none_iff.mp heq
    rw [List.forIn_pure_yield_eq_foldl]
    have hz : ∀ i, z.toK3 ≠ v i := by
      intro i hzi
      have hmem : (xs.getD i FE.zero, ys.getD i EF3.zero) ∈ xs.toList.zip ys.toList := by
        rw [hzip]; exact List.mem_ofFn.mpr ⟨i, rfl⟩
      have := List.find?_eq_none.mp hfind _ hmem
      apply this
      rw [EF3.isZero_iff, EF3.toK3_sub, EF3.toK3_ofBase, sub_eq_zero]
      exact hzi
    obtain ⟨b1, b2⟩ := foldl_bary (xs.toList.zip ys.toList)
      (fun x => x.2 * EF3.ofBase (x.1 *
        (FE.ofNat xs.size * FE.powTwo logN (xs.getD 0 FE.zero)).inv) *
        (z - EF3.ofBase x.1).inv)
      (fun x => z - EF3.ofBase x.1) EF3.zero EF3.one
    change EF3.toK3 ((List.foldl _ (EF3.zero, EF3.one) (xs.toList.zip ys.toList)).1 *
      (List.foldl _ (EF3.zero, EF3.one) (xs.toList.zip ys.toList)).2) = _
    rw [EF3.toK3_mul, b1, b2, EF3.toK3_zero, EF3.toK3_one, zero_add, one_mul, hzip,
      List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.prod_ofFn]
    have hn : ((2 ^ logN : ℕ) : K3) ≠ 0 := two_pow_ne_zero_K3 hlog
    have hc : ι3 ((xs.getD 0 FE.zero).toF ^ 2 ^ logN) ≠ 0 :=
      (map_ne_zero ι3).mpr (pow_ne_zero _ h0)
    rw [Verifier.Numeric.bary_formula (by exact_mod_cast hn) v hv _ hc (fun i => by
        rw [hv_def]; simp only; rw [← map_pow, hpow i i.2])
      _ _ hz]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, EF3.toK3_mul, EF3.toK3_inv, EF3.toK3_sub,
        EF3.toK3_ofBase, FE.toF_mul, FE.toF_inv, FE.toF_ofNat, FE.toF_powTwo, hx, hv_def]
      rw [map_mul, map_inv₀, map_mul, map_natCast]
    · refine prod_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, EF3.toK3_sub, EF3.toK3_ofBase, hv_def]

/-! ## `foldRow` -/

/-- v4's `foldRow` interpolates through the points `foldXs` of `Proof/Numeric/Fri.lean`. -/
theorem foldRow_eq (index logHeight logArity : ℕ) (beta : EF3) (evals : Array EF3) :
    foldRow index logHeight logArity beta evals =
      lagrangeAt (Verifier.Numeric.foldXs index logHeight logArity) evals beta logArity := rfl

/-- **`foldRow` evaluates the interpolant through the fiber** (over `K3`): for a row `evals`
of `2^la` values, `foldRow index lh la β evals` is the value at `β` of the interpolant through
the points `foldPoint index lh la i` with values `evals[i]`, `i < 2^la`. -/
theorem foldRow_spec (index lh la : ℕ) (beta : EF3) (evals : Array EF3) (h : lh + la ≤ 32)
    (hev : evals.size = 2 ^ la) :
    (foldRow index lh la beta evals).toK3 =
      (Lagrange.interpolate (univ : Finset (Fin (2 ^ la)))
        (fun i => ι3 (Verifier.Numeric.foldPoint index lh la i))
        (fun i => (evals.getD i EF3.zero).toK3)).eval beta.toK3 := by
  have hpt : ∀ i < 2 ^ la, ((Verifier.Numeric.foldXs index lh la).getD i FE.zero).toF =
      Verifier.Numeric.foldPoint index lh la i :=
    fun i hi => Verifier.Numeric.getD_foldXs index lh la h hi
  rw [foldRow_eq, lagrangeAt_spec _ evals beta (by omega)
    (Verifier.Numeric.size_foldXs index lh la) hev
    (fun i hi j hj hij => by
      rw [hpt i hi, hpt j hj] at hij
      exact Verifier.Numeric.foldPoint_injective index lh la h hi hj hij)
    (fun i hi => by
      rw [hpt i hi, hpt 0 (by positivity), Verifier.Numeric.foldPoint_pow _ _ _ _ h,
        Verifier.Numeric.foldPoint_pow _ _ _ _ h])
    (by rw [hpt 0 (by positivity)]; exact Verifier.Numeric.foldPoint_ne_zero _ _ _ _ h)]
  have hfun : (fun i : Fin (2 ^ la) => ι3 ((Verifier.Numeric.foldXs index lh la).getD i
      FE.zero).toF) = fun i : Fin (2 ^ la) => ι3 (Verifier.Numeric.foldPoint index lh la i) :=
    funext fun i => by rw [hpt i i.2]
  rw [hfun]

/-! ## Vanishing polynomials and the quotient recombination (`V4/Exec/Verify.lean`) -/

/-- **`vanishingAt`** is the vanishing polynomial of the coset `shift·⟨ω_logSize⟩`:
`Z(x) = (x / shift)^(2^logSize) − 1`. -/
theorem vanishingAt_eq (shift : FE) (logSize : ℕ) (x : EF3) :
    (vanishingAt shift logSize x).toK3 = (x.toK3 / ι3 shift.toF) ^ 2 ^ logSize - 1 := by
  rw [vanishingAt, EF3.toK3_sub, EF3.toK3_powTwo, EF3.toK3_smul, EF3.toK3_one, FE.toF_inv,
    map_inv₀, div_eq_inv_mul]

theorem toK3_foldl_mul2 {α : Type} (g h : α → EF3) (l : List α) :
    (l.foldl (fun acc j => acc * g j * h j) EF3.one).toK3 =
      (l.map fun j => (g j).toK3 * (h j).toK3).prod := by
  suffices hs : ∀ a : EF3, (l.foldl (fun acc j => acc * g j * h j) a).toK3 =
      a.toK3 * (l.map fun j => (g j).toK3 * (h j).toK3).prod by
    simpa [EF3.toK3_one] using hs EF3.one
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, EF3.toK3_mul, EF3.toK3_mul]
    ring

/-- **`quotientAt`** recombines the quotient chunks at `ζ`:
`Σ_{c < 2^lc} (Π_{j ≠ c} Z_j(ζ) / Z_j(s_c)) · Σ_{i<3} q_{c,i} · ω3^i`, where
`s_c = chunkPt db lc c = 7·ω_{db+lc}^c` and `Z_j(x) = (x / s_j)^(2^db) − 1` is the vanishing
polynomial of the `j`-th chunk domain. -/
theorem quotientAt_eq (db lc : ℕ) (chunks : Array (Array EF3)) (zeta : EF3) (hlc : lc ≤ 64) :
    (quotientAt db lc chunks zeta).toK3 =
      ∑ c ∈ range (2 ^ lc),
        (∏ j ∈ (range (2 ^ lc)).erase c,
            ((zeta.toK3 / ι3 (Verifier.Numeric.chunkPt db lc j)) ^ 2 ^ db - 1) *
              ((ι3 (Verifier.Numeric.chunkPt db lc c) /
                ι3 (Verifier.Numeric.chunkPt db lc j)) ^ 2 ^ db - 1)⁻¹) *
          ∑ i : Fin 3, ((chunks.getD c #[]).getD i EF3.zero).toK3 * ω3 ^ (i : ℕ) := by
  have hpt : ∀ c < 2 ^ lc, (GEN * (twoAdicGen (db + lc)).pow c.toUInt64).toF =
      Verifier.Numeric.chunkPt db lc c :=
    fun c hc => by
      rw [FE.toF_mul, FE.toF_GEN, FE.toF_pow, Verifier.Numeric.chunkPt,
        UInt64.toNat_ofNat_of_lt' (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hlc))]
      rfl
  unfold quotientAt
  rw [EF3.toK3_sum, List.map_map, ← Verifier.Numeric.list_range_sum]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have hc' := List.mem_range.mp hc
  simp only [Function.comp_apply]
  rw [EF3.toK3_mul, EF3.toK3_ofExtCoeffs, toK3_foldl_mul2,
    Verifier.Numeric.list_range_filter_prod]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hj' := mem_range.mp (mem_of_mem_erase hj)
  rw [EF3.toK3_inv, vanishingAt_eq, vanishingAt_eq, EF3.toK3_ofBase, hpt c hc', hpt j hj']

end Numeric

end Verifier.V4
