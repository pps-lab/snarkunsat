import Verifier.V4.Proof.FieldIrred
import Verifier.V4.Exec.Ext3

/-!
# The v4.1 challenge field, and what the cubic words denote

* `Fp = ZMod goldilocks` is the base field (`Verifier/Spec/Fields.lean`).
* `K3 = AdjoinRoot (X³ − X − 1) = F_p[X]/(X³ − X − 1)` is the v4.1 challenge field, Plonky3's
  `CubicTrinomialExtensionField<Goldilocks>`.  It is a field because `X³ − X − 1` is
  irreducible (it has no root mod `p`), proved in `Verifier/V4/Proof/FieldIrred.lean`; here
  that fact only appears as the `Fact` instance that makes `AdjoinRoot` a field.

`AdjoinRoot` is chosen over a hand-made structure of three coefficients because Mathlib then
supplies the field structure, the power basis `1, ω, ω²`, the dimension and the norm, so
nothing about the ring axioms of the cubic multiplication has to be re-proved; the
coefficient view is recovered from the power basis (`Verifier/V4/Proof/FieldSpec.lean`).

A cubic word `x : EF3` denotes `x.toK3 = Σ_i x.c_i.toF · ω3^i`, `c0` first: the order in
which the transcript observes and samples the coefficients, so `ofCoeffs3` (the same sum
over a 3-tuple of base elements) is the map from three sampled base elements to the sampled
challenge.  `Verifier/V4/Proof/FieldSpec.lean` proves that every executable operation of
`Verifier/V4/Exec/Ext3.lean` commutes with `toK3`, and that `ofCoeffs3` is a bijection.
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

/-- The defining polynomial `X³ − X − 1` of the challenge field. -/
noncomputable abbrev poly3 : Fp[X] := X ^ 3 - X - C 1

instance : Fact (Irreducible poly3) := ⟨irreducible_poly3⟩

/-- The challenge field `F_p[X]/(X³ − X − 1)`. -/
abbrev K3 : Type := AdjoinRoot poly3

instance : Finite K3 := finite_adjoinRoot3

noncomputable instance : Fintype K3 := Fintype.ofFinite K3

noncomputable instance : DecidableEq K3 := Classical.decEq K3

/-- The base field inside the challenge field. -/
noncomputable abbrev ι3 : Fp →+* K3 := algebraMap Fp K3

/-- The generator `ω3` of `K3` over `F_p`: the class of `X`, a root of `X³ − X − 1`. -/
noncomputable def ω3 : K3 := AdjoinRoot.root poly3

/-- The element with basis coefficients `v 0, v 1, v 2` (`v 0` first): `Σ_i v_i · ω3^i`.
Applied to three base elements sampled in order, it is the sampled challenge. -/
noncomputable def ofCoeffs3 (v : Fin 3 → Fp) : K3 :=
  ∑ i : Fin 3, ι3 (v i) * ω3 ^ (i : ℕ)

/-! ## Denotations -/

/-- The three coefficients a cubic word denotes, `c0` first. -/
def EF3.coeffs (x : EF3) : Fin 3 → Fp :=
  ![x.c0.toF, x.c1.toF, x.c2.toF]

/-- What a cubic word denotes: `c0 + c1·ω3 + c2·ω3²`. -/
noncomputable def EF3.toK3 (x : EF3) : K3 :=
  ι3 x.c0.toF + ι3 x.c1.toF * ω3 + ι3 x.c2.toF * ω3 ^ 2

end Verifier.V4
