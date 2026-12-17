import Soundness.Model.Prelude
import Soundness.Analysis.ProblemSettingProof
import Std.Sat.CNF

/-!
# The property the theorem is about: unsatisfiability of the public formula

`Unsat m Φ` — no assignment satisfies every clause of `Φ` — is the whole point of the
soundness theorem, and the only quantity outside the certificate that the conclusion
mentions.

## Why it is defined here rather than reused

Lean core does ship a CNF vocabulary, `Std.Sat.CNF` with `Std.Sat.CNF.Unsat`, but over
an abstract alphabet of literals `α × Bool`.  The trace's literals are *field elements*
(`T_derived`'s `lit` column is a free witness and may hold an element decoding to no
literal at all), so stating the theorem against `Std.Sat.CNF.Unsat` would require a
decoding step inside the statement — a partial function in the audit surface, for a
property that is one line to define directly.  Mathlib's own SAT vocabulary
(`Mathlib/Tactic/Sat/FromLRAT.lean`) is unusable here for a different reason: the whole
file is inside a `meta` section, so its constants cannot occur in an ordinary theorem.

So `Unsat` is defined natively, and the agreement with the core notion is recorded as a
*cross-check* — `unsat_iff_cnf_unsat` below — rather than assumed.  It is stated for
formulas that do come from ordinary literals, which is the only case where the two
notions can be compared at all.
-/

namespace Soundness.Model

/-- `σ` satisfies a formula iff it satisfies every clause. -/
def SatFormula (m : ℕ) (σ : ℕ → Bool) (Φ : Formula) : Prop := ∀ C ∈ Φ, SatClause m σ C

/-- The property the theorem concludes: no assignment satisfies `Φ`. -/
def Unsat (m : ℕ) (Φ : Formula) : Prop := ∀ σ : ℕ → Bool, ¬ SatFormula m σ Φ

/-- The paper's literal encoding: `x_v ↦ (v : F)` and `¬x_v ↦ -(v : F)`. -/
def encodeLit (l : Std.Sat.Literal ℕ) : F := if l.2 then (l.1 : F) else -(l.1 : F)

/-- A core `Std.Sat.CNF` read as a formula over the field alphabet: each clause's literal
list (`Clause.literals`, the list `Clause.eval` reads) encoded literal by literal. -/
def encodeCNF (Ψ : Std.Sat.CNF ℕ) : Formula :=
  Ψ.clauses.toList.map (fun C => C.literals.map encodeLit)

/-- **Cross-check, not part of the theorem.**  On formulas whose literals really are
literals of the variables `1, …, m`, the natively defined `Unsat` agrees with core's
`Std.Sat.CNF.Unsat`.  The variable bounds and `2 * m < goldilocks` are what make the
encoding injective and negation-reversing; without them `(v : F)` and `-(w : F)` can
collide and the two notions genuinely differ. -/
theorem unsat_iff_cnf_unsat (m : ℕ) (Ψ : Std.Sat.CNF ℕ) (hm : 2 * m < goldilocks)
    (hvars : ∀ C ∈ Ψ.clauses, ∀ l ∈ C, 1 ≤ l.1 ∧ l.1 ≤ m) :
    Unsat m (encodeCNF Ψ) ↔ Std.Sat.CNF.Unsat Ψ := by
  exact Soundness.Analysis.unsat_iff_cnf_unsat m Ψ hm hvars

end Soundness.Model
