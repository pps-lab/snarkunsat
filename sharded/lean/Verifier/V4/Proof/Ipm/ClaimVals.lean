import Verifier.V4.Proof.Ipm.Claims
import Verifier.V4.Proof.Ipm.PcsRounds

/-!
# The claimed values

`obsClaims` absorbs the claimed values in term order (`encClaims_terms`), `cObs` of them
(`length_encClaims`), so the absorbed values give back each term's value (`efAt_encClaims`,
`termsK_eq_map`), and the PCS openings are `opsK` of the claims' terms read in `K3`
(`openingsOf_eq`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.V4.Pcs Verifier.Fri

/-- A term read in `K3`. -/
noncomputable def toK (t : Term) : TermK := ⟨t.a, t.b, t.c, t.lh, t.z.toK3, t.v.toK3⟩

theorem flatMap_range_getD {α β : Type} [Inhabited α] (l : List α) (F : α → List β) :
    (List.range l.length).flatMap (fun i => F (l.getD i default)) = l.flatMap F := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton]
    congr 1
    · rw [← ih]
      refine List.flatMap_congr fun i hi => ?_
      have hi' := List.mem_range.1 hi
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.sub_self]; rfl

theorem flatMap_range_arr {β : Type} (arr : Array EF3) (g : EF3 → List β) :
    (List.range arr.size).flatMap (fun c => g (arr.getD c EF3.zero)) = arr.toList.flatMap g := by
  have := flatMap_range_getD (α := EF3) arr.toList g
  rw [Array.length_toList] at this
  rw [← this]
  refine List.flatMap_congr fun c hc => ?_
  have hc' := List.mem_range.1 hc
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rfl

theorem encClaims_terms (rounds : List RoundClaim) :
    encClaims rounds = (termList rounds).flatMap fun t => encEF t.v := by
  unfold encClaims termList roundTerms
  rw [List.flatMap_assoc, ← flatMap_range_getD rounds]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.flatMap_assoc, ← flatMap_range_getD (rounds.getD a default).mats]
  refine List.flatMap_congr fun b _ => ?_
  unfold matTerms
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun pt _ => ?_
  rw [List.flatMap_map]
  exact (flatMap_range_arr pt.2 encEF).symm

theorem termsK_eq_map (ts : List Term) (vals : List Fp)
    (h : ∀ i (hi : i < ts.length), efAt vals (3 * i) = (ts[i]'hi).v.toK3) :
    termsK ts vals = ts.map toK := by
  unfold termsK
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_zipIdx] at h1
  simp only [List.getElem_map, List.getElem_zipIdx, toK]
  rw [Nat.zero_add, h i h1]

theorem efAt_encClaims (rounds : List RoundClaim) (rest : List Fp) (i : ℕ)
    (hi : i < (termList rounds).length) :
    efAt (encClaims rounds ++ rest) (3 * i) = ((termList rounds)[i]'hi).v.toK3 := by
  rw [encClaims_terms]
  apply efAt_of_rd
  intro j hj
  rw [rd_append_left (by
    rw [length_flatMap_uniform _ (fun t : Term => length_encEF t.v)]; omega),
    rd_flatMap _ (fun t : Term => length_encEF t.v) _ i j hi hj]

theorem toK_default : toK default = default := by
  show (⟨0, 0, 0, 0, (default : EF3).toK3, (default : EF3).toK3⟩ : TermK) = ⟨0, 0, 0, 0, 0, 0⟩
  rw [show (default : EF3) = EF3.zero from rfl, EF3.toK3_zero]

theorem filter_toK (ts : List Term) (hh : ℕ) :
    (ts.map toK).filter (·.lh == hh) = (ts.filter (·.lh == hh)).map toK := by
  rw [List.filter_map]; rfl

/-- **The PCS openings are the openings of the claims read in `K3`.** -/
theorem openingsOf_eq (rounds : List RoundClaim) (C : Committed) :
    openingsOf rounds C = opsK ((termList rounds).map toK) C := by
  unfold openingsOf opsK termsAt
  congr 1
  · funext hh; rw [filter_toK, List.length_map]
  all_goals funext hh k; rw [filter_toK, ← toK_default, getD_map']; rfl

theorem map_range_getD {α β : Type} (l : List α) (g : α → β) (d : α) :
    (List.range l.length).map (fun i => g (l.getD i d)) = l.map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1), Option.getD_some]

theorem length_termsOfShape (S : List (List (ℕ × List (EF3 × ℕ)))) :
    (termsOfShape S).length = (S.map fun ms => (ms.map fun m => (m.2.map (·.2)).sum).sum).sum := by
  unfold termsOfShape
  simp only [List.length_flatMap, List.length_map, List.length_range]
  rw [← map_range_getD S _ []]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [← map_range_getD (S.getD a []) _ (0, [])]

theorem sum_flatMap' {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- **The number of claimed values** of a shard passing `shapeOK`. -/
theorem length_encClaims {sh : Shard} (S : ShapeSizes sh.spec sh.proof) (zeta : EF3) :
    (encClaims (openingClaims sh zeta)).length = cObs sh.spec.withInput := by
  rw [encClaims_terms, length_flatMap_uniform _ (fun t : Term => length_encEF t.v)]
  have hl : (termList (openingClaims sh zeta)).length =
      (termsOfShape (claimsShape (openingClaims sh zeta))).length := by
    rw [← termList_proj, List.length_map]
  rw [hl, claimsShape_eq S, length_termsOfShape]
  unfold shapeOf cObs
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_map,
    List.map_flatMap, sum_flatMap', List.map_replicate, List.sum_replicate, Function.comp,
    smul_eq_mul, sum_filter_list, list_sum_range, add_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hp
  · ring
  · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hp
    rw [hp]; ring

end Verifier.V4.Ipm
