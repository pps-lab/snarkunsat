import Verifier.Proof.Fri.Curve

/-!
# FRI domains, fibers and folding

The commit-phase layers of FRI live on the (unshifted) subgroups `H_n = {y | y^{2^n} = 1}`
(`dom n`).  `foldRow` (`Exec/Fri.lean`) folds with arity `a = 2^la`: the value of the folded
function at a point `y'` of `H_{n−la}` is the interpolant of the layer's values on the
**fiber** `{y ∈ H_n | y^a = y'}` (`fiber`), evaluated at `β` (`fold`).  `foldRow`'s points
`xs` carry no coset shift: they are exactly the fiber of the folded point (`start^a = y'`).

* `fold_add_eq_curve`: the folded-and-rolled-in function `fold_β(g) + β^a · ro` is the
  point at `β` of the curve whose components are the coefficients of the fiber interpolants
  (`foldComps g n la ro j`, `j < a`) and, as its top component, `ro`.
* `eq_eval_liftPoly`: if the fiber coefficients agree with polynomials `P_j` (degree `< k`)
  on `S`, then `g` agrees with `Σ_j X^j · P_j(X^a)` (degree `< a·k`,
  `degree_liftPoly_lt`) on every point of `H_n` above `S`.
* `card_le_mul_card_image_pow`: the map `y ↦ y^{2^e}` is at most `2^e`-to-one.
-/

namespace Verifier.Fri

open Polynomial Finset Verifier.RS

variable {K : Type*} [Field K] [DecidableEq K]

/-- The (unshifted) FRI domain of log-size `n`: the `2^n`-th roots of unity. -/
noncomputable def dom (n : ℕ) : Finset K := nthRootsFinset (2 ^ n) (1 : K)

omit [DecidableEq K] in
theorem mem_dom {n : ℕ} {y : K} : y ∈ dom n ↔ y ^ 2 ^ n = 1 :=
  mem_nthRootsFinset (by positivity) 1

omit [DecidableEq K] in
theorem card_dom_le (n : ℕ) : (dom n : Finset K).card ≤ 2 ^ n := by
  classical
  rw [dom, nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)

omit [DecidableEq K] in
/-- `y ↦ y^{2^e}` maps `H_{n+e}` into `H_n`. -/
theorem pow_mem_dom {n e : ℕ} {y : K} (hy : y ∈ dom (n + e)) : y ^ 2 ^ e ∈ dom n := by
  rw [mem_dom] at *
  rw [← pow_mul, ← pow_add, add_comm]; exact hy

/-- The map `y ↦ y^{2^e}` is at most `2^e`-to-one. -/
theorem card_le_mul_card_image_pow (P : Finset K) (e : ℕ) :
    P.card ≤ 2 ^ e * (P.image fun x => x ^ 2 ^ e).card := by
  refine card_le_mul_card_image P _ fun b _ => ?_
  calc (P.filter fun x => x ^ 2 ^ e = b).card ≤ (nthRoots (2 ^ e) b).toFinset.card := by
        refine card_le_card fun x hx => ?_
        rw [Multiset.mem_toFinset, mem_nthRoots (by positivity)]
        exact (mem_filter.1 hx).2
    _ ≤ 2 ^ e := (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)

/-- The fiber of `y'` under `y ↦ y^{2^la}`, inside `H_n`. -/
noncomputable def fiber (n la : ℕ) (y' : K) : Finset K :=
  (dom n).filter fun y => y ^ 2 ^ la = y'

theorem card_fiber_le (n la : ℕ) (y' : K) : (fiber n la y').card ≤ 2 ^ la := by
  calc (fiber n la y').card ≤ (nthRoots (2 ^ la) y').toFinset.card := by
        refine card_le_card fun x hx => ?_
        rw [Multiset.mem_toFinset, mem_nthRoots (by positivity)]
        exact (mem_filter.1 hx).2
    _ ≤ 2 ^ la := (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)

/-- The interpolant of `g` on the fiber of `y'`. -/
noncomputable def fiberInterp (g : K → K) (n la : ℕ) (y' : K) : K[X] :=
  Lagrange.interpolate (fiber n la y') id g

theorem natDegree_fiberInterp_lt (g : K → K) (n la : ℕ) (y' : K) :
    (fiberInterp g n la y').natDegree < 2 ^ la := by
  have hdeg : (fiberInterp g n la y').degree < (fiber n la y').card :=
    Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
  by_cases h0 : fiberInterp g n la y' = 0
  · rw [h0, natDegree_zero]; positivity
  · rw [natDegree_lt_iff_degree_lt h0]
    exact lt_of_lt_of_le hdeg (by exact_mod_cast card_fiber_le n la y')

theorem eval_fiberInterp {g : K → K} {n la : ℕ} {y : K} (hy : y ∈ dom n) :
    (fiberInterp g n la (y ^ 2 ^ la)).eval y = g y :=
  Lagrange.eval_interpolate_at_node (v := id) g (Set.injOn_id _) (mem_filter.2 ⟨hy, rfl⟩)

/-- **The fold** (`foldRow`): the interpolant of `g` on the fiber of `y'`, evaluated at `β`. -/
noncomputable def fold (g : K → K) (n la : ℕ) (β y' : K) : K :=
  (fiberInterp g n la y').eval β

theorem mem_fiber {n la : ℕ} {y' y : K} :
    y ∈ fiber n la y' ↔ y ^ 2 ^ n = 1 ∧ y ^ 2 ^ la = y' := by
  rw [fiber, mem_filter, mem_dom]

/-- A set of `2^la` points of the fiber is the whole fiber (e.g. `foldRow`'s `xs`). -/
theorem eq_fiber_of_card {n la : ℕ} {y' : K} {s : Finset K} (hs : s ⊆ fiber n la y')
    (hcard : s.card = 2 ^ la) : s = fiber n la y' :=
  eq_of_subset_of_card_le hs (hcard ▸ card_fiber_le n la y')

/-- **Bridge to `foldRow`.**  Any polynomial of degree `< |fiber|` through the values of `g`
on the fiber computes the fold. -/
theorem fold_eq_of_interp {g : K → K} {n la : ℕ} {y' : K} (β : K) {I : K[X]}
    (hdeg : I.degree < (fiber n la y').card) (hI : ∀ x ∈ fiber n la y', I.eval x = g x) :
    fold g n la β y' = I.eval β := by
  rw [fold, fiberInterp,
    ← Lagrange.eq_interpolate_of_eval_eq (v := id) g (Set.injOn_id _) hdeg hI]

/-- The components of the folding curve: the coefficients of the fiber interpolants, and on
top (index `2^la`) the rolled-in function `ro`. -/
noncomputable def foldComps (g : K → K) (n la : ℕ) (ro : K → K) (j : ℕ) (y' : K) : K :=
  if j < 2 ^ la then (fiberInterp g n la y').coeff j else ro y'

/-- Folding and rolling in is a point of a curve of degree `2^la`. -/
theorem fold_add_eq_curve (g : K → K) (n la : ℕ) (ro : K → K) (β y' : K) :
    fold g n la β y' + β ^ 2 ^ la * ro y' = curve (2 ^ la) (foldComps g n la ro) β y' := by
  rw [curve, sum_range_succ, fold, eval_eq_sum_range' (natDegree_fiberInterp_lt g n la y')]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [foldComps, ite_eq_left (mem_range.1 hj), mul_comm]
  · rw [foldComps, ite_eq_right (lt_irrefl _)]

/-- The polynomial `Σ_{j < a} X^j · P_j(X^a)`. -/
noncomputable def liftPoly (a : ℕ) (P : ℕ → K[X]) : K[X] :=
  ∑ j ∈ range a, X ^ j * (P j).comp (X ^ a)

omit [DecidableEq K] in
theorem degree_liftPoly_lt {a k : ℕ} {P : ℕ → K[X]} (hP : ∀ j < a, (P j).degree < k) :
    (liftPoly a P).degree < (a * k : ℕ) := by
  rw [liftPoly, ← mem_degreeLT]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hja := mem_range.1 hj
  rw [mem_degreeLT]
  by_cases hQ : X ^ j * (P j).comp (X ^ a) = 0
  · rw [hQ, degree_zero]; exact WithBot.bot_lt_coe _
  have hPj : P j ≠ 0 := by
    intro h; apply hQ; rw [h, zero_comp, mul_zero]
  rw [← natDegree_lt_iff_degree_lt hQ]
  have hPk : (P j).natDegree < k := (natDegree_lt_iff_degree_lt hPj).2 (hP j hja)
  have h1 : (X ^ j * (P j).comp (X ^ a) : K[X]).natDegree ≤ j + (P j).natDegree * a := by
    refine (natDegree_mul_le).trans (Nat.add_le_add ?_ ?_)
    · exact natDegree_X_pow_le _
    · refine natDegree_comp_le.trans (Nat.mul_le_mul_left _ ?_)
      exact natDegree_X_pow_le _
  have h2 : (P j).natDegree * a + a ≤ k * a := by
    have := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hPk)
    rw [Nat.succ_mul] at this; exact this
  have h3 : k * a = a * k := Nat.mul_comm _ _
  omega

/-- **Lifting through a fold.**  If the fiber coefficients of `g` agree with `P_j` on `S`,
then `g` agrees with `liftPoly` at every point of `H_n` whose image lies in `S`. -/
theorem eq_eval_liftPoly {g : K → K} {n la : ℕ} {S : Finset K} {P : ℕ → K[X]}
    (hP : ∀ j < 2 ^ la, ∀ y' ∈ S, (fiberInterp g n la y').coeff j = (P j).eval y')
    {y : K} (hy : y ∈ dom n) (hyS : y ^ 2 ^ la ∈ S) :
    g y = (liftPoly (2 ^ la) P).eval y := by
  rw [← eval_fiberInterp (g := g) (la := la) hy,
    eval_eq_sum_range' (natDegree_fiberInterp_lt g n la _), liftPoly, eval_finsetSum]
  refine sum_congr rfl fun j hj => ?_
  rw [hP j (mem_range.1 hj) _ hyS, eval_mul, eval_comp, eval_pow, eval_pow, eval_X, mul_comm]

end Verifier.Fri
