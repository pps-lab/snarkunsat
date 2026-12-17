import Verifier.V4.Proof.Hash.Calls
import Verifier.Proof.Hash.Geom

/-!
# The Merkle geometry of an accepted v4 opening

The width-independent geometry of `Proof/Hash/Geom.lean` (`mshape`, `assemble`,
`assemble_gen`, …), applied to the v4 `merkleVerify`:

* `mvSteps_shape`: the shape of the path it checks is `mshape dims index`;
* `assemble_mv`: splitting the extracted rows by height back into matrices gives the opened
  rows.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Hash

open Verifier.HashW
open Verifier.Hash (mshape mshape_eq length_mvRows assemble assemble_gen getD_steps width_eq)

theorem mvSteps_eq (dims : List (ℕ × ℕ)) (rows : Array (Array FE)) (path : Array Digest)
    (index maxH n : ℕ) :
    mvSteps dims rows path index maxH n = (List.range n).reverse.map fun k =>
      (index / 2 ^ k % 2 == 1, digestBlk (path.getD k default),
        if (dims.map (·.2)).contains (maxH / 2 ^ (k + 1)) then
          some ((Hash.mvRows dims rows (maxH / 2 ^ (k + 1))).map FE.toF) else none) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mvSteps, ih, List.range_succ, List.reverse_append]; rfl

theorem mvSteps_shape {dims : List (ℕ × ℕ)} {rows : Array (Array FE)} {path : Array Digest}
    {index : ℕ} (hlen : dims.length = rows.size)
    (hw : ∀ p ∈ dims.zip rows.toList, p.1.1 = p.2.size) :
    (mvSteps dims rows path index ((dims.map (·.2)).foldl max 0)
        (log2 ((dims.map (·.2)).foldl max 0))).map
      (fun s => (s.1, s.2.2.map List.length)) = mshape dims index := by
  rw [mvSteps_eq, mshape_eq, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp [length_mvRows hlen hw]

/-- **Splitting the extracted rows back into matrices** gives the opened rows. -/
theorem assemble_mv {dims : List (ℕ × ℕ)} {rows : Array (Array FE)} {path : Array Digest}
    {index : ℕ} (hlen : dims.length = rows.size)
    (hw : ∀ p ∈ dims.zip rows.toList, p.1.1 = p.2.size) (hne : dims.map (·.2) ≠ [])
    (hpow : ∀ h ∈ dims.map (·.2), isPow2 h = true) :
    assemble dims ((Hash.mvRows dims rows ((dims.map (·.2)).foldl max 0)).map FE.toF)
      ((mvSteps dims rows path index ((dims.map (·.2)).foldl max 0)
        (log2 ((dims.map (·.2)).foldl max 0))).map (·.2.2)) =
      rows.toList.map fun r => r.toList.map FE.toF := by
  rw [assemble_gen (fun i => (rows.getD i #[]).toList.map FE.toF)
    (fun i hi => by simpa using width_eq hlen hw hi) hne hpow
    (by unfold Hash.mvRows; rw [List.map_flatMap])
    (fun h hh hmax => by
      obtain ⟨k, hk, hkh⟩ := getD_steps hne hpow hh hmax
        (fun k => ((if (dims.map (·.2)).contains ((dims.map (·.2)).foldl max 0 / 2 ^ (k + 1)) then
          some ((Hash.mvRows dims rows ((dims.map (·.2)).foldl max 0 / 2 ^ (k + 1))).map FE.toF)
          else none)))
      rw [mvSteps_eq, List.map_map]
      refine hk.trans ?_
      rw [hkh, ite_eq_left (List.elem_iff.2 hh)]
      unfold Hash.mvRows; rw [List.map_flatMap])]
  apply List.ext_getElem
  · simp [hlen]
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [Array.getD, show i < rows.size by omega]

end Verifier.V4.Hash
