import Verifier.Proof.RS.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Bad challenges of a curve, unique-decoding regime

Both kinds of FRI challenge (the batching `α` and each folding `β_r`) feed a word of the form
`u_z = Σ_{j ≤ l} z^j u_j` (`Verifier.RS.curve`) to the next stage.  Here we define, for a
curve on a domain `D` and a degree bound `k`, the set of **bad** challenges `z`:

> some polynomial `p` of degree `< k` agrees with `u_z` on more than `(|D| + k)/2` points of
> `D` (the unique-decoding regime), but there is **no** set `S ⊇ agree(u_z, p)` on which all
> the components `u_0, …, u_l` agree with polynomials of degree `< k`.

and prove `card_curveBadSet_le`: there are at most `2·l·|D|` of them.

This is a *structural* form of correlated agreement.  For a good `z`, the agreement set of
`u_z` with any close codeword is contained in a common agreement set of the components, so
**any** weighting of `D` that `u_z` carries is carried by the components too.  This is what
makes the FRI query bound sharp (`3/4` per query, not `3/4` minus a loss per round), and it
is why the bad set does not depend on the weights (the fraction of query indices through each
point that pass the later rounds), which would depend on challenges sampled later.

The proof uses `Verifier.RS.correlated_agreement_weighted` with the trivial weight `μ ≡ 1`:
if there were more than `2·l·|D|` bad `z`, the components would agree with polynomials
`P_j` on a common set of size above `(|D| + k)/2`; then for a bad `z` its codeword is
`Σ z^j P_j` (unique decoding on the intersection), and some point `x` of its agreement set
lies outside `{x | ∀ j, u_j x = P_j x}`, so `z` is a root of the nonzero polynomial
`Σ_j (u_j x − P_j x) Z^j` of degree `≤ l`: at most `l·|D|` such `z` in all.
-/

namespace Verifier.Fri

open Polynomial Finset Verifier.RS

variable {K : Type*} [Field K] [DecidableEq K]

/-- All components `u_0, …, u_l` agree on `S` with polynomials of degree `< k`. -/
def JointAgree (S : Finset K) (k l : ℕ) (u : ℕ → K → K) : Prop :=
  ∀ j ≤ l, ∃ P : K[X], P.degree < k ∧ ∀ x ∈ S, u j x = P.eval x

/-- `z` is a **bad challenge** for the curve `u` on `D` (degree bound `k`): the curve point
`u_z` agrees with a polynomial `p` of degree `< k` on more than `(|D| + k)/2` points of `D`,
but no set containing that agreement set carries a joint agreement of the components. -/
def CurveBad (D : Finset K) (k l : ℕ) (u : ℕ → K → K) (z : K) : Prop :=
  ∃ p : K[X], p.degree < k ∧ D.card + k < 2 * (agreeSet D (curve l u z) p.eval).card ∧
    ¬ ∃ S, agreeSet D (curve l u z) p.eval ⊆ S ∧ S ⊆ D ∧ JointAgree S k l u

open Classical in
/-- The bad challenges of a curve, as a finite set. -/
noncomputable def curveBadSet [Fintype K] (D : Finset K) (k l : ℕ) (u : ℕ → K → K) :
    Finset K :=
  univ.filter (CurveBad D k l u)

theorem mem_curveBadSet [Fintype K] {D : Finset K} {k l : ℕ} {u : ℕ → K → K} {z : K} :
    z ∈ curveBadSet D k l u ↔ CurveBad D k l u z := by
  classical
  simp [curveBadSet]

/-- A good challenge: every close codeword of `u_z` has its agreement set inside a joint
agreement set of the components. -/
theorem jointAgree_of_not_curveBad {D : Finset K} {k l : ℕ} {u : ℕ → K → K} {z : K}
    (hz : ¬ CurveBad D k l u z) {p : K[X]} (hp : p.degree < k)
    (hA : D.card + k < 2 * (agreeSet D (curve l u z) p.eval).card) :
    ∃ S, agreeSet D (curve l u z) p.eval ⊆ S ∧ S ⊆ D ∧ JointAgree S k l u := by
  by_contra h
  exact hz ⟨p, hp, hA, h⟩

/-! ## Small polynomial facts -/

omit [DecidableEq K] in
/-- `Σ_j c_j • P_j` has degree `< k` when every `P_j` does. -/
theorem degree_sum_smul_lt {ι : Type*} (s : Finset ι) (c : ι → K) (P : ι → K[X]) {k : ℕ}
    (h : ∀ j ∈ s, (P j).degree < k) : (∑ j ∈ s, c j • P j).degree < k := by
  rw [← mem_degreeLT]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (mem_degreeLT.2 (h j hj))

omit [DecidableEq K] in
/-- Two polynomials of degree `< k` that agree on `k` points of a set are equal. -/
theorem eq_of_agree_card {p q : K[X]} {k : ℕ} (hp : p.degree < k) (hq : q.degree < k)
    (s : Finset K) (hs : k ≤ s.card) (h : ∀ x ∈ s, p.eval x = q.eval x) : p = q := by
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq s ?_ h
  calc (p - q).degree ≤ max p.degree q.degree := degree_sub_le _ _
    _ < k := max_lt hp hq
    _ ≤ s.card := by exact_mod_cast hs

/-- The polynomial `Σ_{j ≤ l} c_j Z^j` has at most `l` roots, if some `c_j` (`j ≤ l`) is
nonzero. -/
theorem card_roots_sum_le (l : ℕ) (c : ℕ → K) {j : ℕ} (hj : j ≤ l) (hc : c j ≠ 0) :
    let E : K[X] := ∑ i ∈ range (l + 1), C (c i) * X ^ i
    E ≠ 0 ∧ E.roots.toFinset.card ≤ l := by
  intro E
  have hcoeff : E.coeff j = c j := by
    simp only [E, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Nat.lt_succ_of_le hj]
  have hE : E ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hcoeff; exact hc hcoeff.symm
  refine ⟨hE, ?_⟩
  calc E.roots.toFinset.card ≤ Multiset.card E.roots := Multiset.toFinset_card_le _
    _ ≤ E.natDegree := card_roots' _
    _ ≤ l := natDegree_sum_le_of_forall_le _ _ fun i hi =>
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hi))

/-! ## The count -/

open Classical in
/-- **At most `2·l·|D|` bad challenges** (from `correlated_agreement_weighted`, `μ ≡ 1`). -/
theorem card_curveBadSet_le [Fintype K] (D : Finset K) (k l : ℕ) (u : ℕ → K → K) :
    (curveBadSet D k l u).card ≤ 2 * l * D.card := by
  by_contra hlt
  push Not at hlt
  set Bad := curveBadSet D k l u with hBad
  set A := (D.card + k) / 2 + 1 with hAdef
  have hA : D.card + k < 2 * A := by omega
  -- every bad `z` satisfies the hypothesis of correlated agreement with threshold `A`
  have hsub : Bad ⊆ univ.filter fun z : K => ∃ p : K[X], p.degree < k ∧
      A ≤ (agreeSet D (curve l u z) p.eval).card ∧
      (0 : ℚ) ≤ ∑ x ∈ agreeSet D (curve l u z) p.eval, (fun _ => (1 : ℚ)) x := by
    intro z hz
    obtain ⟨p, hp, hc, -⟩ := mem_curveBadSet.1 hz
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨p, hp, by omega, sum_nonneg fun _ _ => zero_le_one⟩
  obtain ⟨S, hSD, hAS, -, hS⟩ := correlated_agreement_weighted D k A l hA u (fun _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) 0 (lt_of_lt_of_le hlt (card_le_card hsub))
  -- the common polynomials
  have hS' : ∀ j, ∃ P : K[X], j ≤ l → P.degree < k ∧ ∀ x ∈ S, u j x = P.eval x := by
    intro j
    by_cases hj : j ≤ l
    · obtain ⟨P, hP⟩ := hS j hj; exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose P hP using hS'
  set Sstar := D.filter fun x => ∀ j ≤ l, u j x = (P j).eval x with hSstar
  have hSSstar : S ⊆ Sstar := fun x hx =>
    mem_filter.2 ⟨hSD hx, fun j hj => (hP j hj).2 x hx⟩
  let E : K → K[X] := fun x => ∑ i ∈ range (l + 1), C (u i x - (P i).eval x) * X ^ i
  -- every bad challenge is a root of some `E x`, `x ∈ D \ S*`
  have hcover : Bad ⊆ (D \ Sstar).biUnion fun x => (E x).roots.toFinset := by
    intro z hz
    obtain ⟨p, hp, hc, hnot⟩ := mem_curveBadSet.1 hz
    set T := agreeSet D (curve l u z) p.eval with hT
    have hTD : T ⊆ D := filter_subset _ _
    -- `T ⊄ S*`
    have hnsub : ¬ T ⊆ Sstar := fun h => hnot ⟨Sstar, h, filter_subset _ _,
      fun j hj => ⟨P j, (hP j hj).1, fun x hx => (mem_filter.1 hx).2 j hj⟩⟩
    obtain ⟨x, hxT, hxS⟩ := not_subset.1 hnsub
    have hxD : x ∈ D := hTD hxT
    -- the codeword of `u_z` is `Σ z^j P_j`
    set Q : K[X] := ∑ j ∈ range (l + 1), z ^ j • P j with hQ
    have hQk : Q.degree < k :=
      degree_sum_smul_lt _ _ _ fun j hj => (hP j (Nat.lt_succ_iff.1 (mem_range.1 hj))).1
    have hQeval : ∀ y, Q.eval y = ∑ j ∈ range (l + 1), z ^ j * (P j).eval y := by
      intro y; simp [hQ, eval_finsetSum]
    have hinter : k ≤ (T ∩ S).card := by
      have h1 := card_union_add_card_inter T S
      have h2 : (T ∪ S).card ≤ D.card := card_le_card (union_subset hTD hSD)
      omega
    have hpQ : p = Q := eq_of_agree_card hp hQk (T ∩ S) hinter fun y hy => by
      obtain ⟨hyT, hyS⟩ := mem_inter.1 hy
      have h1 : curve l u z y = p.eval y := (mem_filter.1 hyT).2
      rw [← h1, hQeval, curve]
      refine sum_congr rfl fun j hj => ?_
      rw [(hP j (Nat.lt_succ_iff.1 (mem_range.1 hj))).2 y hyS]
    -- a component that disagrees at `x`
    have hxbad : ∃ j ≤ l, u j x - (P j).eval x ≠ 0 := by
      by_contra h
      push Not at h
      exact hxS (mem_filter.2 ⟨hxD, fun j hj => sub_eq_zero.1 (h j hj)⟩)
    obtain ⟨j, hj, hjne⟩ := hxbad
    obtain ⟨hE0, -⟩ := card_roots_sum_le l (fun i => u i x - (P i).eval x) hj hjne
    refine mem_biUnion.2 ⟨x, mem_sdiff.2 ⟨hxD, hxS⟩, ?_⟩
    rw [Multiset.mem_toFinset, mem_roots hE0, IsRoot.def]
    have h1 : curve l u z x = p.eval x := (mem_filter.1 hxT).2
    rw [hpQ, hQeval, curve] at h1
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [← sub_eq_zero.2 h1, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hcount : Bad.card ≤ l * D.card :=
    calc Bad.card ≤ ((D \ Sstar).biUnion fun x => (E x).roots.toFinset).card :=
          card_le_card hcover
      _ ≤ ∑ x ∈ D \ Sstar, ((E x).roots.toFinset).card := card_biUnion_le
      _ ≤ ∑ _x ∈ D \ Sstar, l := sum_le_sum fun x hx => by
          by_cases h : ∃ j ≤ l, u j x - (P j).eval x ≠ 0
          · obtain ⟨j, hj, hjne⟩ := h
            exact (card_roots_sum_le l (fun i => u i x - (P i).eval x) hj hjne).2
          · push Not at h
            exact absurd (mem_filter.2 ⟨(mem_sdiff.1 hx).1, fun j hj => sub_eq_zero.1 (h j hj)⟩)
              (mem_sdiff.1 hx).2
      _ = l * (D \ Sstar).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ l * D.card := Nat.mul_le_mul_left _ (card_le_card sdiff_subset)
  have : 2 * l * D.card < l * D.card := lt_of_lt_of_le hlt hcount
  nlinarith

end Verifier.Fri
