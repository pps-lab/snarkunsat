import Verifier.Spec.Ideal
import Verifier.V4.Exec.Verify

/-!
# The v4 permutation in the ideal permutation model

The setup and the sharded verifier make every Poseidon2 call (width 12) through `perm` in
`setup perm` and `verifyWithCommitment perm` (`V4/Exec/FormulaCommitment.lean`; also
`verifySharded perm`, `V4/Exec/Verify.lean`).  In the ideal permutation model
(`Spec/Ideal.lean`) the calls are answered by an oracle permutation `π` of the state space
`St12 = Fp¹²`:

* `St12 = Fin (6 + 6) → Fp`: a width-12 state, written as rate (6 cells) then capacity
  (6 cells);
* a machine state `s : S12` (twelve 64-bit words) denotes the field state `s.toSt` (each word
  read as `FE.toF`), and a field state `y` is written back as the canonical words
  `S12.ofSt y`;
* `oraclePerm12 s` asks the oracle for `π s.toSt` and returns its canonical words, so
  `setup oraclePerm12` and `verifyWithCommitment oraclePerm12` are the setup and the sharded
  verifier with every call answered by `π`.
-/

namespace Verifier.V4

/-- The state space of the width-12 ideal permutation: the rate (cells `0..6`), then the
capacity (cells `6..12`). -/
abbrev St12 : Type := Fin (6 + 6) → Fp

/-- The field state a machine state denotes: each word read as a field element. -/
def S12.toSt (s : S12) : St12 := fun i => (s.get i.val).toF

/-- A field state written as canonical words. -/
def S12.ofSt (y : St12) : S12 :=
  ⟨FE.ofF (y 0), FE.ofF (y 1), FE.ofF (y 2), FE.ofF (y 3), FE.ofF (y 4), FE.ofF (y 5),
    FE.ofF (y 6), FE.ofF (y 7), FE.ofF (y 8), FE.ofF (y 9), FE.ofF (y 10), FE.ofF (y 11)⟩

/-- A permutation call answered by the oracle: query `π` at the field state `s` denotes and
return the answer as canonical words. -/
def oraclePerm12 (s : S12) : OracleComp St12 S12 := do
  let y ← OracleComp.perm s.toSt
  pure (S12.ofSt y)

end Verifier.V4
