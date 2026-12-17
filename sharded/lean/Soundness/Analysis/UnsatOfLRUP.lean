import Soundness.Model.Prelude
import Soundness.Model.ProblemSetting
import Mathlib.Data.List.Basic

/-!
# From a valid LRUP certificate to unsatisfiability

The second conjunct of the soundness theorem, and it needs no trace: `LRUPValid` alone
says everything.  Two bridges say which clause each id names — `hin`, that an id below
`n` names the corresponding clause of `Φ`, and `hder`, that an id in `[n, n+L)` names the
derived clause of that line — and they are exactly what `readOff`'s `clauseOf` supplies.

The argument is the paper's outer induction.  Fix a satisfying assignment `σ`.  By strong
induction on `a < n + L`, every clause named by an id below `n + L` is σ-true: below `n`
because it is a clause of `Φ`, and above because `LRUPValid.entails` derives line `a`
from the strictly earlier ones, which is precisely the induction hypothesis.  Then
`entails` at the terminal line `n + L` gives `SatClause m σ (κ.clause (n + L))`, and
`terminal` says that clause is `⊥`.  No assignment satisfies `⊥`.
-/

namespace Soundness.Analysis

open Soundness.Model

/-- **The semantic half of the soundness theorem.**  A valid LRUP certificate over `Φ`
refutes `Φ`.  Self-contained: only `entails` and `terminal` of `LRUPValid` are used, and
the two bridges pinning `clauseOf` to `Φ` below `n` and to the derived clauses above. -/
theorem unsat_of_lrupValid {m n L : ℕ} {Φ : Formula} {κ : Certificate}
    (hκ : LRUPValid m n L κ) (hlen : Φ.length = n)
    (hin : ∀ a, a < n → κ.clauseOf a = Φ.getD a [])
    (hder : ∀ a, n ≤ a → a < n + L → κ.clauseOf a = κ.clause a) :
    Unsat m Φ := by
  intro σ hσ
  -- Every clause named by an id strictly below the terminal line is σ-true.
  have hall : ∀ a, a < n + L → SatClause m σ (κ.clauseOf a) := by
    intro a
    induction a using Nat.strongRecOn with
    | _ a ih =>
      intro ha
      by_cases hlt : a < n
      · rw [hin a hlt]
        refine hσ _ ?_
        have hlt' : a < Φ.length := by omega
        rw [← List.getElem_eq_getD (h := hlt')]
        exact List.getElem_mem hlt'
      · have hlt := Nat.not_lt.1 hlt
        rw [hder a hlt ha]
        exact hκ.entails a σ hlt (le_of_lt ha) fun b hb => ih b hb (lt_trans hb ha)
  -- The terminal line is `⊥`, and `σ` would have to satisfy it.
  have hterm := hκ.entails (n + L) σ (Nat.le_add_right _ _) (le_refl _) hall
  rw [hκ.terminal] at hterm
  simp [SatClause] at hterm

end Soundness.Analysis
