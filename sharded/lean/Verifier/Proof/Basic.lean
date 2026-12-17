import Mathlib.Algebra.QuadraticAlgebra.Basic
import Verifier.Spec.Formula

/-!
# The field layer for the proof files

Not on the audit surface: no headline statement mentions these.

* `K = QuadraticAlgebra Fp 7 0`, i.e. `Fp[ω]/(ω² = 7)`, is the challenge field; it is a
  field because `7` is not a square mod `p` (`Proof/FieldPrime.lean`).  A pair `x : EF`
  denotes `x.toK = ⟨x.c0.toF, x.c1.toF⟩`; `Proof/GoldilocksSpec.lean` proves that every
  executable operation commutes with `toF` and `toK`.
* The formula over `Fp`: the literal encoding `litF`, the input-clause skeleton the verifier
  commits to (`inputRowsF`, `inputTableF`) and the public values of the five AIR instances
  (`pubsF`).
-/

namespace Verifier

open Soundness.Model

instance : Fact (∀ r : Fp, r ^ 2 ≠ 7 + 0 * r) := ⟨fun r => by simpa using seven_not_square r⟩

/-- The challenge field `Fp[ω]/(ω² − 7)`. -/
abbrev K : Type := QuadraticAlgebra Fp 7 0

/-- What a pair denotes. -/
def EF.toK (x : EF) : K := ⟨x.c0.toF, x.c1.toF⟩

/-- The base field inside the challenge field. -/
abbrev ι : Fp →+* K := algebraMap Fp K

/-- The generator `ω` of `K` over `Fp`. -/
def ωK : K := ⟨0, 1⟩

/-- The field encoding of a literal, `v ↦ v`, `¬v ↦ −v`. -/
def litF (l : ℤ) : Fp := if l > 0 then (l.natAbs : Fp) else -(l.natAbs : Fp)

/-- The honest input skeleton (`InputAir::preprocessed_trace`) over `Fp`: one row
`(id, pos, lit, len, is_last, 1)` per literal, ids from `1`, then zero rows. -/
def inputRowsF (cnf : Cnf) : List (List Fp) :=
  (List.range cnf.clauses.size).flatMap fun i =>
    let c := cnf.clauses.getD i #[]
    (List.range c.size).map fun j =>
      [((1 + i : ℕ) : Fp), ((j + 1 : ℕ) : Fp), litF (c.getD j 0), (c.size : Fp),
       if j + 1 = c.size then 1 else 0, 1]

def inputTableF (cnf : Cnf) (j c : ℕ) : Fp := ((inputRowsF cnf).getD j []).getD c 0

/-- Public values per instance, over `Fp` (`build_pvs`). -/
def pubsF (idStart idEnd : ℕ) : ℕ → List Fp
  | 1 => [(idStart : Fp), (idEnd : Fp), 1]
  | 2 => [(idStart : Fp), (idEnd : Fp)]
  | 3 => [(idStart : Fp), (idEnd : Fp)]
  | _ => []

end Verifier
