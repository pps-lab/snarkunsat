import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Verifier.Spec.Ideal

/-!
# Lazy sampling of a random permutation

The combinatorial heart of the ideal permutation model.  A finite list `E` of edges
`(u, v)` (meaning `π u = v`) is a partial description of a permutation `π` of a finite type
`D`; `consistentPerms E` is the set of permutations satisfying it.  Conditioned on `E`, the
image of a point `x` not yet an input of `E` is uniform over the `|D| − m` outputs not yet
used (`m` the number of distinct outputs of `E`): the swap `a ↔ a'` of two unused outputs
maps the permutations with `π x = a` bijectively onto those with `π x = a'`.  We only need
the resulting inequality

  `#{π ⊨ E, π x = a} · (|D| − |E|) ≤ #{π ⊨ E}`             (`card_fwd_mul_le`)

and its mirror image for the inverse (`card_inv_mul_le`), plus the fiber decompositions
(`card_filter_eq_sum_fwd`, `card_filter_eq_sum_inv`).
-/

namespace Verifier.IPM

open Finset

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The permutations of `D` consistent with the edge list `E`: `π u = v` for every edge
`(u, v) ∈ E`. -/
def consistentPerms (E : List (D × D)) : Finset (Equiv.Perm D) :=
  univ.filter fun π => ∀ e ∈ E, π e.1 = e.2


theorem mem_consistentPerms {E : List (D × D)} {π : Equiv.Perm D} :
    π ∈ consistentPerms E ↔ ∀ e ∈ E, π e.1 = e.2 := by
  simp [consistentPerms]

theorem consistentPerms_nil : consistentPerms ([] : List (D × D)) = univ := by
  ext π; simp [consistentPerms]

theorem mem_consistentPerms_append {E : List (D × D)} {e : D × D} {π : Equiv.Perm D} :
    π ∈ consistentPerms (E ++ [e]) ↔ π ∈ consistentPerms E ∧ π e.1 = e.2 := by
  simp [mem_consistentPerms, or_imp, forall_and]

/-- Splitting the permutations consistent with `E` by the image of `x`. -/
theorem card_filter_eq_sum_fwd (E : List (D × D)) (x : D) (P : Equiv.Perm D → Prop)
    [DecidablePred P] :
    ((consistentPerms E).filter P).card =
      ∑ a, ((consistentPerms (E ++ [(x, a)])).filter P).card := by
  rw [card_eq_sum_card_fiberwise (f := fun π => π x) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ext π
  simp only [mem_filter, mem_consistentPerms_append]
  tauto

/-- Splitting the permutations consistent with `E` by the preimage of `y`. -/
theorem card_filter_eq_sum_inv (E : List (D × D)) (y : D) (P : Equiv.Perm D → Prop)
    [DecidablePred P] :
    ((consistentPerms E).filter P).card =
      ∑ a, ((consistentPerms (E ++ [(a, y)])).filter P).card := by
  rw [card_eq_sum_card_fiberwise (f := fun π => π.symm y) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ext π
  simp only [mem_filter, mem_consistentPerms_append, Equiv.symm_apply_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3.symm⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3.symm⟩

/-- The fibers over the image of `x` partition the consistent permutations. -/
theorem card_eq_sum_fwd (E : List (D × D)) (x : D) :
    (consistentPerms E).card = ∑ a, (consistentPerms (E ++ [(x, a)])).card := by
  have h := card_filter_eq_sum_fwd E x (fun _ => True)
  simpa only [filter_true] using h

/-- An abstract form of the symmetry argument: if the fibers over the values outside a set
`O` of size `≤ m` all have the same size as the fiber over `a`, and the fibers over `O` are
empty, then `#fiber(a) · (|D| − m) ≤ #total`. -/
private theorem mul_le_of_symm (f : D → ℕ) (O : Finset D) (m : ℕ) (hO : O.card ≤ m)
    (a : D) (hin : a ∈ O → f a = 0) (hsymm : a ∉ O → ∀ a' ∉ O, f a ≤ f a') :
    f a * (Fintype.card D - m) ≤ ∑ a', f a' := by
  by_cases ha : a ∈ O
  · simp [hin ha]
  calc f a * (Fintype.card D - m) ≤ f a * Oᶜ.card := by
        rw [card_compl]; exact Nat.mul_le_mul_left _ (by omega)
    _ = ∑ _a' ∈ Oᶜ, f a := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ a' ∈ Oᶜ, f a' := sum_le_sum fun a' ha' => hsymm ha a' (by simpa using ha')
    _ ≤ ∑ a', f a' := sum_le_sum_of_subset (subset_univ _)

/-- **Lazy sampling, forward.**  If `x` is not yet an input of `E`, then for every `a`,
`#{π ⊨ E, π x = a} · (|D| − |E|) ≤ #{π ⊨ E}`. -/
theorem card_fwd_mul_le {E : List (D × D)} {x : D} (hx : x ∉ E.map Prod.fst) (a : D) :
    (consistentPerms (E ++ [(x, a)])).card * (Fintype.card D - E.length) ≤
      (consistentPerms E).card := by
  have hsum := card_filter_eq_sum_fwd E x (fun _ => True)
  simp only [filter_true] at hsum
  rw [hsum]
  refine mul_le_of_symm (fun a => (consistentPerms (E ++ [(x, a)])).card)
    (E.map Prod.snd).toFinset _ ((List.toFinset_card_le _).trans (by simp)) a ?_ ?_
  · intro ha
    simp only [card_eq_zero, eq_empty_iff_forall_notMem]
    intro π hπ
    rw [mem_consistentPerms_append, mem_consistentPerms] at hπ
    obtain ⟨e, he, rfl⟩ : ∃ e ∈ E, e.2 = a := by simpa using ha
    have : e.1 = x := π.injective (by rw [hπ.1 e he, ← hπ.2])
    exact hx (List.mem_map.2 ⟨e, he, this⟩)
  · intro ha a' ha'
    apply card_le_card_of_injOn (fun π => Equiv.swap a a' * π)
    · intro π hπ
      simp only [mem_coe] at hπ ⊢
      rw [mem_consistentPerms_append, mem_consistentPerms] at hπ ⊢
      refine ⟨fun e he => ?_, ?_⟩
      · have hv : e.2 ∈ (E.map Prod.snd).toFinset := by simpa using ⟨e.1, he⟩
        rw [Equiv.Perm.mul_apply, hπ.1 e he]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hv)) (fun h => ha' (h ▸ hv))
      · simp [hπ.2]
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h

/-- **Lazy sampling, inverse.**  If `y` is not yet an output of `E`, then for every `a`,
`#{π ⊨ E, π a = y} · (|D| − |E|) ≤ #{π ⊨ E}`. -/
theorem card_inv_mul_le {E : List (D × D)} {y : D} (hy : y ∉ E.map Prod.snd) (a : D) :
    (consistentPerms (E ++ [(a, y)])).card * (Fintype.card D - E.length) ≤
      (consistentPerms E).card := by
  have hsum := card_filter_eq_sum_inv E y (fun _ => True)
  simp only [filter_true] at hsum
  rw [hsum]
  refine mul_le_of_symm (fun a => (consistentPerms (E ++ [(a, y)])).card)
    (E.map Prod.fst).toFinset _ ((List.toFinset_card_le _).trans (by simp)) a ?_ ?_
  · intro ha
    simp only [card_eq_zero, eq_empty_iff_forall_notMem]
    intro π hπ
    rw [mem_consistentPerms_append, mem_consistentPerms] at hπ
    obtain ⟨e, he, rfl⟩ : ∃ e ∈ E, e.1 = a := by simpa using ha
    have : e.2 = y := by rw [← hπ.1 e he, hπ.2]
    exact hy (List.mem_map.2 ⟨e, he, this⟩)
  · intro ha a' ha'
    apply card_le_card_of_injOn (fun π => π * Equiv.swap a a')
    · intro π hπ
      simp only [mem_coe] at hπ ⊢
      rw [mem_consistentPerms_append, mem_consistentPerms] at hπ ⊢
      refine ⟨fun e he => ?_, ?_⟩
      · have hu : e.1 ∈ (E.map Prod.fst).toFinset := by simpa using ⟨e.2, he⟩
        rw [Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (fun h => ha (by rw [← h]; exact hu))
            (fun h => ha' (by rw [← h]; exact hu)), hπ.1 e he]
      · simp [hπ.2]
    · intro π₁ _ π₂ _ h
      exact mul_right_cancel h

/-- `card_fwd_mul_le` over `ℚ`, with any denominator `|D| − L`, `|E| ≤ L < |D|`. -/
theorem card_fwd_le_div {E : List (D × D)} {x : D} (hx : x ∉ E.map Prod.fst) (a : D)
    {L : ℕ} (hL : E.length ≤ L) (hLD : L < Fintype.card D) :
    ((consistentPerms (E ++ [(x, a)])).card : ℚ) ≤
      (consistentPerms E).card / ((Fintype.card D : ℚ) - L) := by
  have h := card_fwd_mul_le hx a
  have h' : (consistentPerms (E ++ [(x, a)])).card * (Fintype.card D - L) ≤
      (consistentPerms E).card :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) h
  rw [le_div_iff₀ (by have : (L : ℚ) < Fintype.card D := by exact_mod_cast hLD
                      linarith)]
  have := (Nat.cast_le (α := ℚ)).2 h'
  push_cast [Nat.cast_sub hLD.le] at this
  exact this

/-- `card_inv_mul_le` over `ℚ`, with any denominator `|D| − L`, `|E| ≤ L < |D|`. -/
theorem card_inv_le_div {E : List (D × D)} {y : D} (hy : y ∉ E.map Prod.snd) (a : D)
    {L : ℕ} (hL : E.length ≤ L) (hLD : L < Fintype.card D) :
    ((consistentPerms (E ++ [(a, y)])).card : ℚ) ≤
      (consistentPerms E).card / ((Fintype.card D : ℚ) - L) := by
  have h := card_inv_mul_le hy a
  have h' : (consistentPerms (E ++ [(a, y)])).card * (Fintype.card D - L) ≤
      (consistentPerms E).card :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) h
  rw [le_div_iff₀ (by have : (L : ℚ) < Fintype.card D := by exact_mod_cast hLD
                      linarith)]
  have := (Nat.cast_le (α := ℚ)).2 h'
  push_cast [Nat.cast_sub hLD.le] at this
  exact this

end Verifier.IPM
