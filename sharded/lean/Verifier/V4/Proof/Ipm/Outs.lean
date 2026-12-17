import Verifier.V4.Proof.Ipm.ObsD

/-!
# Earlier outputs of a chain, recomputed from the history

`runH_dchain`: the chain's last output is recomputed from any history containing its calls;
`prefixWithLen_eq`: the shortest prefix of the blocks with a given absorbed length is the
chain of a call whose own block is nonempty.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash OracleComp

theorem outOf_eq {h : Hist 6} {π : Equiv.Perm St12} (hh : ∀ e ∈ h, π (inp e) = out e) {z : St12}
    (hz : z ∈ h.map inp) : outOf h z = some (π z) := by
  unfold outOf
  cases hf : h.find? (fun e => decide (inp e = z)) with
  | none =>
    exfalso
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
    have := List.find?_eq_none.1 hf e he
    simp at this
  | some e =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at h1
    simp only [Option.map_some, Option.some.injEq]
    rw [← hh e h2, h1]

/-- **The chain's outputs are recomputed from the history.** -/
theorem runH_dchain {h : Hist 6} {π : Equiv.Perm St12} (hh : ∀ e ∈ h, π (inp e) = out e) :
    ∀ {xs : List St12} {x : St12} {bs : List (List Fp)}, DChain π xs x bs →
      (∀ y ∈ xs ++ [x], y ∈ h.map inp) → runH h 0 bs = some (π x) := by
  intro xs x bs hc
  induction hc with
  | init b hb =>
    intro hin
    simp only [runH]
    rw [outOf_eq hh (hin _ (by simp))]
    rfl
  | @step xs x bs b hb hc ih =>
    intro hin
    have hrun : ∀ (s : St12) (bs : List (List Fp)) (b : List Fp),
        runH h s (bs ++ [b]) = (runH h s bs).bind fun y => runH h y [b] := by
      intro s bs b
      induction bs generalizing s with
      | nil => simp [runH]
      | cons b' bs ih' =>
        simp only [List.cons_append, runH]
        cases outOf h (duplexIn s b') with
        | none => rfl
        | some y => exact ih' y
    rw [hrun, ih (fun y hy => hin y (by simp at hy ⊢; tauto))]
    simp only [Option.bind_some, runH]
    rw [outOf_eq hh (hin _ (by simp))]
    rfl

theorem prefixWithLen_eq {bs bs' : List (List Fp)} (hp : bs' <+: bs) (hne : bs' ≠ [])
    (hlast : bs'.getLast hne ≠ []) :
    prefixWithLen bs bs'.flatten.length = some bs' := by
  classical
  obtain ⟨u, rfl⟩ := hp
  unfold prefixWithLen
  have hj : ∀ j < bs'.length, ((bs' ++ u).take j).flatten.length ≠ bs'.flatten.length := by
    intro j hj heq
    rw [List.take_append_of_le_length hj.le] at heq
    have hsplit : bs' = bs'.take j ++ bs'.drop j := (List.take_append_drop j bs').symm
    have hd : bs'.drop j ≠ [] := by simp; omega
    have hlen : (bs'.drop j).flatten.length = 0 := by
      have := congrArg (fun l => l.flatten.length) hsplit
      simp only [List.flatten_append, List.length_append] at this
      omega
    have hl : bs'.getLast hne ∈ bs'.drop j := by
      rw [List.getLast_eq_getElem]
      exact List.mem_iff_getElem.2 ⟨bs'.length - 1 - j, by simp; omega, by simp; congr 1; omega⟩
    have h0 : ((bs'.drop j).map List.length).sum = 0 := by
      rw [← List.length_flatten]; exact hlen
    have h1 := List.sum_eq_zero_iff.1 h0 _ (List.mem_map.2 ⟨_, hl, rfl⟩)
    exact hlast (List.length_eq_zero_iff.1 h1)
  have hfind : (List.range ((bs' ++ u).length + 1)).find? (fun j =>
      decide (((bs' ++ u).take j).flatten.length = bs'.flatten.length)) = some bs'.length := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, bs'.length, by simp, by simp, fun j hj' => ?_⟩
    simp only [List.getElem_range]
    simpa using hj j (by simpa using hj')
  rw [hfind]
  simp

end Verifier.V4.Ipm
