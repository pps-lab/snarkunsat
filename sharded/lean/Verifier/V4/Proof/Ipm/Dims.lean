import Verifier.V4.Proof.Ipm.Geo

/-!
# The committed rows depend only on the commitments' dimensions

`inputAt_dimPart`: the rows read off a history depend on the claims only through each
matrix's log-size and width (`dimPart`), which for a shard's claims do not depend on `ζ`
(`dimPart_skel`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.V4.Pcs

/-- The dimensions part of a shape: per matrix, log-size and width (of the first point). -/
def dimPart (S : List (List (ℕ × List (EF3 × ℕ)))) : List (List (ℕ × ℕ)) :=
  S.map fun ms => ms.map fun m => (m.1, (m.2.headD (default, 0)).2)

theorem inputAt_dimPart {OC1 OC2 : List RoundClaim}
    (h : dimPart (claimsShape OC1) = dimPart (claimsShape OC2))
    (hist : HashW.Hist 6) (roots : ℕ → HashW.Blk 6) : inputAt hist OC1 roots = inputAt hist OC2 roots := by
  funext a b j
  unfold inputAt
  have ha := congrArg (fun S => S.getD a []) h
  simp only [dimPart] at ha
  rw [show ([] : List (ℕ × ℕ)) = (fun ms : List (ℕ × List (EF3 × ℕ)) =>
      ms.map fun m => (m.1, (m.2.headD (default, 0)).2)) [] from rfl, getD_map', getD_map',
    shape_getD, shape_getD, List.map_map, List.map_map] at ha
  have e1 : ∀ OC : List RoundClaim, dimsOf (OC.getD a default) =
      ((OC.getD a default).mats.map ((fun m => (m.1, (m.2.headD (default, 0)).2)) ∘ matShape)).map
        fun d => (d.2, 2 ^ (d.1 + logBlowup)) := by
    intro OC
    rw [dimsOf_shape, List.map_map, List.map_map]
    rfl
  have e2 : ∀ OC : List RoundClaim, maxLhOf (OC.getD a default) =
      (((OC.getD a default).mats.map ((fun m => (m.1, (m.2.headD (default, 0)).2)) ∘ matShape)).map
        fun d => d.1 + logBlowup).foldl max 0 := by
    intro OC
    rw [maxLhOf_shape, List.map_map, List.map_map]
    rfl
  have e3 : ∀ OC : List RoundClaim, lhOf ((OC.getD a default).mats.getD b default) =
      (((OC.getD a default).mats.map ((fun m => (m.1, (m.2.headD (default, 0)).2)) ∘
        matShape)).getD b (0, 0)).1 + logBlowup := by
    intro OC
    rw [lhOf_shape, ← List.map_map, show ((0, 0) : ℕ × ℕ) =
      (fun m : ℕ × List (EF3 × ℕ) => (m.1, (m.2.headD (default, 0)).2)) (0, []) from rfl,
      getD_map']
  rw [e1, e1 OC2, e2, e2 OC2, e3, e3 OC2, ha]

theorem dimPart_shapeOf (w : Bool) (db : ℕ → ℕ) (z z' : EF3) :
    dimPart (shapeOf w db z) = dimPart (shapeOf w db z') := by
  unfold dimPart shapeOf
  simp [List.map_flatMap, List.map_replicate]

/-- **The absorbed shape's commitments have the shard's dimensions**, whatever `ζ`. -/
theorem dimPart_skel {sh : Shard} (S : ShapeSizes sh.spec sh.proof) (z zeta : EF3) :
    dimPart (claimsShape (skelClaims sh.spec.withInput (fun i => sh.proof.degreeBits[i]!) z)) =
      dimPart (claimsShape (openingClaims sh zeta)) := by
  rw [← claimsShape_skel S zeta, skelClaims, skelClaims,
    claimsShape_eq (shapeSizes_skel _ _ fun i hi => S.db_le i hi),
    claimsShape_eq (shapeSizes_skel _ _ fun i hi => S.db_le i hi), dimPart_shapeOf]

end Verifier.V4.Ipm
