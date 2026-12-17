import Verifier.V4.Exec.ZkOpening

/-!
# `#guard`s for `decodeSkeleton` (built explicitly, not a default target)

An opening built from a clause list as `input_zk::skeleton` does (zero random cells, zero
salts) decodes to that clause list, whatever the variable indices (I8' is the nonzero check
`lit · inv = is_real`: no variable cap); a gap in the ids, a nonzero pad cell, a zero literal,
a wrong `inv` and a missing reserved pad row are rejected.
-/

namespace Verifier.V4.ZkOpeningTest

open Verifier Verifier.V4

/-- `input_zk::skeleton` at `2^lh` rows, interleaved with zero rows, 4 zero codeword cells. -/
def honest (cls : List (List Int)) (lh : Nat) : ZkOpening :=
  let lits := (cls.zipIdx.flatMap fun (c, i) => c.zipIdx.map fun (l, j) => (i, j, l, c.length))
  let nLits := lits.length
  let skel := lits.zipIdx.map fun ((i, j, l, len), r) =>
    #[FE.ofNat (i + 1), FE.ofNat (j + 1), litGL l, if j + 1 == len then 1 else 0, 1,
      (litGL l).inv, if r + 1 == nLits then 1 else 0,
      0, 0, 0, 0]
  let rows := (List.range (2 ^ lh)).flatMap fun i =>
    [skel.getD i (Array.replicate 11 FE.zero), Array.replicate 11 FE.zero]
  ⟨lh, rows.toArray, #[]⟩

def cls : List (List Int) := [[1, -2], [2], [-1, 3, -1048576]]

/-- The largest literal magnitude, `(p − 1)/2`. -/
def half : Int := ((P - 1) / 2 : Nat)

#guard (decodeSkeleton (honest cls 3)).map (·.clauses) == some #[#[1, -2], #[2], #[-1, 3, -1048576]]
#guard (decodeSkeleton (honest cls 3)).map (·.numVars) == some 1048576
#guard (decodeSkeleton (honest [[1]] 1)).map (·.clauses) == some #[#[1]]
-- six literals need a reserved pad row: 2^3 rows suffice, 2^2 do not
#guard (decodeSkeleton (honest cls 2)).isNone
#guard (decodeSkeleton (honest [[1, 2, 3, 4]] 2)).isNone
-- a zero literal is rejected; there is no variable cap (2^20 + 1, 2^31 − 1, (p − 1)/2)
#guard (decodeSkeleton (honest [[1, 0]] 2)).isNone
#guard (decodeSkeleton (honest [[1048577, -2147483647]] 2)).map (·.clauses) ==
  some #[#[1048577, -2147483647]]
#guard (decodeSkeleton (honest [[1048577, -2147483647]] 2)).map (·.numVars) == some 2147483647
#guard (decodeSkeleton (honest [[half, -half]] 2)).map (·.clauses) == some #[#[half, -half]]
-- an id gap (clause 2's id raised to 3), a nonzero pad cell, a nonzero codeword cell is fine
def edit (o : ZkOpening) (r c : Nat) (v : FE) : ZkOpening :=
  { o with matrix := o.matrix.modify r (·.set! c v) }
#guard (decodeSkeleton (edit (honest cls 3) 4 0 3)).isNone
#guard (decodeSkeleton (edit (honest cls 3) 14 2 1)).isNone
-- a wrong `inv` on a real row, a nonzero `inv` on a pad row
#guard (decodeSkeleton (edit (honest cls 3) 0 5 7)).isNone
#guard (decodeSkeleton (edit (honest cls 3) 14 5 1)).isNone
#guard (decodeSkeleton (edit (honest cls 3) 0 9 5)).isSome
#guard (decodeSkeleton (edit (honest cls 3) 1 3 5)).isSome
-- a non-canonical word denotes its residue
#guard (decodeSkeleton (edit (honest cls 3) 0 0 ⟨P.toUInt64 + 1⟩)).isSome

end Verifier.V4.ZkOpeningTest
