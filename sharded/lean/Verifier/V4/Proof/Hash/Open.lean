import Verifier.V4.Proof.Hash.Geom

/-!
# Accepted v4 openings are extracted

`merkleVerify_extract_at`: if `merkleVerify` accepts an opening, all of its calls in the
trace and first occurring before `m`, the opened rows are `extractRows (t.take m)`; with the
timing of `mcalls_before'`, `m` can be the first occurrence of the duplex call absorbing the
root (`merkleVerify_extract'`), or the whole trace (`merkleVerify_extract_all'`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Hash

open OracleComp Verifier.HashW
open Verifier.Hash (mgeom widthAt mshape assemble rowsF length_mvRows)

section Trace

variable {t : Hist 6} {π : Equiv.Perm St12} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

omit ht hnc in
theorem mem_inputs_of_log {α : Type} {P : Prog α} (hlog : ∀ e ∈ P.log (liftPerm12 π), logEntry12 e ∈ t)
    {y : St12} (hy : y ∈ (P.log (liftPerm12 π)).map (·.1.toSt)) : y ∈ t.map inp := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  exact List.mem_map.2 ⟨_, hlog e he, rfl⟩

omit ht hnc in
/-- The field-level data of an accepted opening. -/
theorem merkleVerify_data {commit : Array Digest} {dims : List (ℕ × ℕ)} {index : ℕ}
    {rows : Array (Array FE)} {path : Array Digest}
    (hacc : (merkleVerify commit dims index rows path).eval (liftPerm12 π) = true)
    {root : Digest} (hroot : commit[0]? = some root) :
    let G0 := (Hash.mvRows dims rows ((dims.map (·.2)).foldl max 0)).map FE.toF
    let ss := mvSteps dims rows path index ((dims.map (·.2)).foldl max 0)
      (log2 ((dims.map (·.2)).foldl max 0))
    digestBlk root = mroot π G0 ss ∧
      ((merkleVerify commit dims index rows path).log (liftPerm12 π)).map (·.1.toSt) =
        mcalls π G0 ss ∧
      ∀ h' : Hist 6, mextract h' G0.length (mroot π G0 ss) (ss.map fun s => (s.1, s.2.2.map List.length))
          = some (G0, ss.map fun s => s.2.2) →
        extractRows h' (digestBlk root) dims index = some (rowsF rows) := by
  obtain ⟨hlen, hne, hpow, -, hw, -, root', hroot', hr, hl⟩ := merkleVerify_true π hacc
  rw [hroot] at hroot'
  obtain rfl := Option.some.inj hroot'
  refine ⟨hr, hl, fun h' hx => ?_⟩
  unfold extractRows
  rw [hr]
  have h1 : widthAt dims (mgeom dims).2.1 =
      ((Hash.mvRows dims rows ((dims.map (·.2)).foldl max 0)).map FE.toF).length := by
    rw [List.length_map, length_mvRows hlen hw]; rfl
  rw [h1, ← mvSteps_shape (path := path) hlen hw, hx]
  simp only [Option.map_some]
  exact congrArg some (assemble_mv hlen hw hne hpow)

/-- **Accepted openings are extracted** from any history containing their calls. -/
theorem merkleVerify_extract_at {commit : Array Digest} {dims : List (ℕ × ℕ)} {index : ℕ}
    {rows : Array (Array FE)} {path : Array Digest}
    (hacc : (merkleVerify commit dims index rows path).eval (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (merkleVerify commit dims index rows path).log (liftPerm12 π), logEntry12 e ∈ t)
    {root : Digest} (hroot : commit[0]? = some root) {m : ℕ}
    (hm : ∀ y ∈ ((merkleVerify commit dims index rows path).log (liftPerm12 π)).map (·.1.toSt),
      firstIdx t y < m) :
    extractRows (t.take m) (digestBlk root) dims index = some (rowsF rows) := by
  obtain ⟨-, hl, hext⟩ := merkleVerify_data hacc hroot
  refine hext _ (mroot_extract' ht hnc (fun y hy => ?_) (fun y hy => ?_))
  · exact mem_inputs_of_log hlog (by rw [hl]; exact hy)
  · exact hm y (by rw [hl]; exact hy)

/-- **Merkle timing.** -/
theorem merkleVerify_extract' {commit : Array Digest} {dims : List (ℕ × ℕ)} {index : ℕ}
    {rows : Array (Array FE)} {path : Array Digest}
    (hacc : (merkleVerify commit dims index rows path).eval (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (merkleVerify commit dims index rows path).log (liftPerm12 π), logEntry12 e ∈ t)
    {root : Digest} (hroot : commit[0]? = some root) {x' : St12}
    (hx' : AbsorbedIn π t (digestBlk root) x') :
    extractRows (t.take (firstIdx t x')) (digestBlk root) dims index = some (rowsF rows) := by
  obtain ⟨hr, hl, -⟩ := merkleVerify_data hacc hroot
  have hin : ∀ y ∈ mcalls π _ _, y ∈ t.map inp := fun y hy =>
    mem_inputs_of_log hlog (by rw [hl]; exact hy)
  rw [hr] at hx'
  refine merkleVerify_extract_at ht hnc hacc hlog hroot fun y hy => ?_
  rw [hl] at hy
  exact mcalls_before' ht hnc hin hx' y hy

/-- **Merkle binding.** -/
theorem merkleVerify_extract_all' {commit : Array Digest} {dims : List (ℕ × ℕ)} {index : ℕ}
    {rows : Array (Array FE)} {path : Array Digest}
    (hacc : (merkleVerify commit dims index rows path).eval (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (merkleVerify commit dims index rows path).log (liftPerm12 π), logEntry12 e ∈ t)
    {root : Digest} (hroot : commit[0]? = some root) :
    extractRows t (digestBlk root) dims index = some (rowsF rows) := by
  have := merkleVerify_extract_at ht hnc hacc hlog hroot (m := t.length) fun y hy =>
    firstIdx_lt (mem_inputs_of_log hlog hy)
  rwa [List.take_length] at this

end Trace

end Verifier.V4.Hash
