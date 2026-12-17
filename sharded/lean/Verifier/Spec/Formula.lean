import Std.Sat.CNF
import Verifier.Spec.Fields

/-!
# The public statement

What the verifier is a verifier *of*: the parsed DIMACS formula (`Cnf`, `parseDimacs`,
`Exec/Verify.lean`) as a core `Std.Sat.CNF` (`cnfOf`).
-/

namespace Verifier

/-- The formula as a core `Std.Sat.CNF` over variables `ℕ`: literal `±v` is `(v, ±)`. -/
def cnfOf (cnf : Cnf) : Std.Sat.CNF ℕ :=
  ⟨cnf.clauses.map fun c =>
    Std.Sat.CNF.Clause.ofLiterals (c.toList.map fun l => (l.natAbs, decide (l > 0)))⟩

end Verifier
