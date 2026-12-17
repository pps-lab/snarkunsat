import Verifier.Proof.Rows

/-!
# The public formula as a core CNF

`maxVar` bounds every variable and is `< 2^31`; the Model's formula `formulaOf cnf` is the
encoding `encodeCNF (cnfOf cnf)` of the core CNF.
-/

namespace Verifier.Bridge

open Soundness.Model Verifier

theorem inner_ge (l : List ℤ) (m0 : ℕ) : m0 ≤ l.foldl (fun m x => max m x.natAbs) m0 := by
  induction l generalizing m0 with
  | nil => exact le_refl _
  | cons x xs ih => exact le_trans (le_max_left _ _) (ih _)

theorem inner_mem (l : List ℤ) (m0 : ℕ) {x : ℤ} (hx : x ∈ l) :
    x.natAbs ≤ l.foldl (fun m x => max m x.natAbs) m0 := by
  induction l generalizing m0 with
  | nil => exact absurd hx List.not_mem_nil
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_trans (le_max_right _ _) (inner_ge _ _)
    · exact ih _ h

theorem inner_lt (l : List ℤ) (m0 B : ℕ) (h0 : m0 < B) (h : ∀ x ∈ l, x.natAbs < B) :
    l.foldl (fun m x => max m x.natAbs) m0 < B := by
  induction l generalizing m0 with
  | nil => exact h0
  | cons y ys ih =>
    exact ih _ (max_lt h0 (h y List.mem_cons_self)) fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem outer_ge (l : List (Array ℤ)) (m0 : ℕ) :
    m0 ≤ l.foldl (fun m c => c.foldl (fun m x => max m x.natAbs) m) m0 := by
  induction l generalizing m0 with
  | nil => exact le_refl _
  | cons c cs ih =>
    rw [List.foldl_cons]
    refine le_trans ?_ (ih _)
    rw [← Array.foldl_toList]
    exact inner_ge _ _

theorem outer_mem (l : List (Array ℤ)) (m0 : ℕ) {c : Array ℤ} (hc : c ∈ l) {x : ℤ}
    (hx : x ∈ c) : x.natAbs ≤ l.foldl (fun m c => c.foldl (fun m x => max m x.natAbs) m) m0 := by
  induction l generalizing m0 with
  | nil => exact absurd hc List.not_mem_nil
  | cons d ds ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | h
    · refine le_trans ?_ (outer_ge _ _)
      rw [← Array.foldl_toList]
      exact inner_mem _ _ (Array.mem_toList_iff.mpr hx)
    · exact ih _ h

theorem outer_lt (l : List (Array ℤ)) (m0 B : ℕ) (h0 : m0 < B)
    (h : ∀ c ∈ l, ∀ x ∈ c, x.natAbs < B) :
    l.foldl (fun m c => c.foldl (fun m x => max m x.natAbs) m) m0 < B := by
  induction l generalizing m0 with
  | nil => exact h0
  | cons d ds ih =>
    rw [List.foldl_cons]
    refine ih _ ?_ fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [← Array.foldl_toList]
    exact inner_lt _ _ _ h0 fun x hx => h d List.mem_cons_self x (Array.mem_toList_iff.mp hx)

theorem maxVar_eq (cnf : Cnf) :
    maxVar cnf = cnf.clauses.toList.foldl (fun m c => c.foldl (fun m x => max m x.natAbs) m) 0 := by
  rw [maxVar, Array.foldl_toList]

theorem var_le_maxVar (cnf : Cnf) {c : Array ℤ} (hc : c ∈ cnf.clauses) {x : ℤ} (hx : x ∈ c) :
    x.natAbs ≤ maxVar cnf := by
  rw [maxVar_eq]
  exact outer_mem _ _ (Array.mem_toList_iff.mpr hc) hx

theorem litOK_iff (x : ℤ) : litOK x = true ↔ x ≠ 0 ∧ x.natAbs < 2 ^ 31 := by
  simp [litOK]

theorem maxVar_lt (cnf : Cnf) (h : ∀ c ∈ cnf.clauses, ∀ l ∈ c, litOK l = true) :
    maxVar cnf < 2 ^ 31 := by
  rw [maxVar_eq]
  exact outer_lt _ _ _ (by norm_num) fun c hc x hx =>
    ((litOK_iff x).mp (h c (Array.mem_toList_iff.mp hc) x hx)).2

theorem formulaOf_eq (cnf : Cnf) : formulaOf cnf = encodeCNF (cnfOf cnf) := by
  unfold formulaOf encodeCNF cnfOf
  simp only [Array.toList_map, List.map_map]
  congr 1
  funext c
  simp only [Function.comp_apply, Std.Sat.CNF.Clause.literals_ofLiterals, List.map_map]
  congr 1
  funext l
  simp only [Function.comp_apply, encodeLit, litF, decide_eq_true_eq]

theorem cnf_vars (cnf : Cnf) (h : ∀ c ∈ cnf.clauses, ∀ l ∈ c, litOK l = true) :
    ∀ C ∈ (cnfOf cnf).clauses, ∀ l ∈ C, 1 ≤ l.1 ∧ l.1 ≤ maxVar cnf := by
  intro C hC l hl
  simp only [cnfOf, Array.mem_map] at hC
  obtain ⟨c, hc, rfl⟩ := hC
  rw [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals] at hl
  simp only [List.mem_map, Array.mem_toList_iff] at hl
  obtain ⟨x, hx, rfl⟩ := hl
  have := (litOK_iff x).mp (h c hc x hx)
  exact ⟨Int.natAbs_pos.mpr this.1, var_le_maxVar cnf hc hx⟩

/-- What core's `Std.Sat.CNF.eval` computes on `cnfOf cnf`, with core's definitions unfolded:
every DIMACS clause has a literal `l` with `a |l| = (l > 0)`.  This is the body the
definitions had while core's `CNF.Clause` was a plain list; it records that the move to a
packed `Clause` structure (Lean v4.35, where `cnfOf` builds clauses with
`Clause.ofLiterals`) left the meaning of `Std.Sat.CNF.Unsat (cnfOf cnf)` unchanged. -/
theorem eval_cnfOf (a : ℕ → Bool) (cnf : Cnf) :
    Std.Sat.CNF.eval a (cnfOf cnf) =
      cnf.clauses.all fun c =>
        (c.toList.map fun l => (l.natAbs, decide (l > 0))).any fun (i, n) => a i == n := by
  simp only [Std.Sat.CNF.eval, cnfOf, Array.all_map, Function.comp_def,
    Std.Sat.CNF.Clause.eval, Std.Sat.CNF.Clause.literals_ofLiterals]

end Verifier.Bridge
