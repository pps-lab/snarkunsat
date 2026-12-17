import Verifier.Proof.FieldPrime

/-!
# The base field, and what a machine word denotes

`Fp = ZMod goldilocks` is the Model's `F`; it is a field because `goldilocks` is prime
(proved in `Verifier/Proof/FieldPrime.lean`; here it only appears as the `Fact` instance
that makes `Fp` a field).  A machine word `x : FE` denotes `x.toF = (x.v.toNat : Fp)`.
-/

namespace Verifier

open Soundness.Model

/-- The base field: the Model's `F = ZMod goldilocks`. -/
abbrev Fp : Type := Soundness.Model.F

instance : Fact (Nat.Prime goldilocks) := ⟨Soundness.Analysis.goldilocks_prime⟩

/-- What a word denotes. -/
def FE.toF (x : FE) : Fp := (x.v.toNat : Fp)

end Verifier
