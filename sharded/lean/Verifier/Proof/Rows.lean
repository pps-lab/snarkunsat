import Verifier.Proof.Iop
import Soundness.Model.ProblemSetting

/-!
# The public formula, as the bridge to the model sees it

`AirRowsOK` (a table satisfies its AIR row by row), the model's view of the parsed formula
(`formulaOf`, `maxVar`), and the well-formedness `parseDimacs` guarantees (`CnfWF`, which
the verifier's `cnfOK` check establishes: `cnfWF_of_ok`).
-/

namespace Verifier

open Soundness.Model

/-- Every base constraint of the AIR vanishes on every row. -/
def AirRowsOK (a : Air) (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) : Prop :=
  ∀ j < n, ∀ C ∈ a.base, C.eval (rowAssign n main pre pub j) = 0

/-- The formula as the Model sees it: clause `i` (0-based) is the `i`-th CNF clause. -/
def formulaOf (cnf : Cnf) : Formula := cnf.clauses.toList.map fun c => c.toList.map litF

/-- The largest variable mentioned. -/
def maxVar (cnf : Cnf) : ℕ := cnf.clauses.foldl (fun m c => c.foldl (fun m l => max m l.natAbs) m) 0

/-- The well-formedness `parseDimacs` guarantees. -/
structure CnfWF (cnf : Cnf) : Prop where
  nonempty : 0 < cnf.clauses.size
  clause_nonempty : ∀ c ∈ cnf.clauses, 0 < c.size
  lit_ok : ∀ c ∈ cnf.clauses, ∀ l ∈ c, litOK l = true

/-- The verifier's formula check `cnfOK` establishes `CnfWF`. -/
theorem cnfWF_of_ok {cnf : Cnf} (h : cnfOK cnf = true) : CnfWF cnf := by
  simp only [cnfOK, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun c hc => ?_, fun c hc l hl => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hc
    exact (h2 k hk).1
  · obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hc
    obtain ⟨m, hm, rfl⟩ := Array.getElem_of_mem hl
    exact (h2 k hk).2 m hm

end Verifier
