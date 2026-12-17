import Verifier.V4.Proof.Zk.Pcs.ExecW

/-!
# Exec ⟹ math for the hiding PCS check: `pcs_consistent_passZ`

`pcs_consistent_pass` (`Pcs/Sound.lean`) for `pcsVerifyZ chkI chkS` (any input and
commit-phase checks, in particular the hiding ones of `zkPcsVerify`): if it accepts and the
committed rows `C` are what the run's checks open (`Committed.AgreesW`, the analogue of
`Committed.Agrees` with the two checks in place of `merkleVerify`), the FRI layer's `Pcs` of the run
(`pcsOf … (toFriR proof) C`) is `Consistent` and every sampled query index passes.
-/

set_option autoImplicit false

namespace Verifier.V4.ZkPcs

open Verifier.V4.Pcs Verifier.Fri Verifier.V4.Fri Finset Soundness.Model
  _root_.Verifier.V4.Challenger

section
variable (chkI : Commitment → List (Nat × Nat) → Nat → ZkBatchOpening → Prog Bool)
    (chkS : Commitment → List (Nat × Nat) → Nat → Array (Array FE) → ZkCommitPhaseStep → Prog Bool)

/-- **The committed rows are what the checks open** (`Committed.Agrees` for any two checks):
every input check (at the dimensions `openInputWith` passes) and every commit-phase check (at
width `3·2^{la_r}`, height `2^{height (r+1)}`) that passes against `f` with its calls in `W`
opens the rows of `C` at its index. -/
structure _root_.Verifier.V4.Pcs.Committed.AgreesW (C : Committed) (f : S12 → S12)
    (W : List (S12 × S12)) (rounds : List RoundClaim) (proof : ZkFriProof) : Prop where
  input : ∀ a < rounds.length, ∀ idx (bo : ZkBatchOpening),
    (chkI (rounds.getD a default).commit (dimsOf (rounds.getD a default)) idx bo).eval f = true →
    (∀ e ∈ (chkI (rounds.getD a default).commit (dimsOf (rounds.getD a default)) idx bo).log f,
      e ∈ W) →
    ∀ b < bo.openedValues.size, Pcs.rowF (bo.openedValues.getD b #[]) = C.input a b
      (idx >>> (maxLhOf (rounds.getD a default) - lhOf ((rounds.getD a default).mats.getD b default)))
  fri : ∀ r < proof.commitPhaseCommits.size, ∀ idx (row : Array FE) (st : ZkCommitPhaseStep),
    (chkS (proof.commitPhaseCommits.getD r #[])
      [(3 * 2 ^ laOf (toFriR proof) r, 2 ^ heightOf (toFriR proof) (r + 1))] idx #[row] st).eval f
      = true →
    (∀ e ∈ (chkS (proof.commitPhaseCommits.getD r #[])
      [(3 * 2 ^ laOf (toFriR proof) r, 2 ^ heightOf (toFriR proof) (r + 1))] idx #[row] st).log f,
      e ∈ W) →
    Pcs.rowF row = C.fri r idx

/-- The facts about the arities and the log-sizes that `pcsVerify` checks, in the FRI layer's terms. -/
theorem run_factsZ {f : S12 → S12} {c : Challenger} {rounds : List RoundClaim} {proof : ZkFriProof}
    (A : PcsAcceptsZ chkI chkS f c rounds proof) (C : Committed) :
    let d := (pcsOf f c rounds (toFriR proof) C).run
    d.Valid ∧ (logAritiesOf (toFriR proof)).size = proof.commitPhaseCommits.size ∧
      ∀ q ∈ proof.queryProofs, ∀ r < d.R, (q.commitPhaseOpenings[r]!).logArity = d.la r := by
  intro d
  have hn : 0 < proof.queryProofs.size := by rw [A.num_queries]; decide
  have hq0 : proof.queryProofs[0] ∈ proof.queryProofs := Array.getElem_mem hn
  have hLA := A.arities _ hq0
  have hsz : (logAritiesOf (toFriR proof)).size = proof.commitPhaseCommits.size := by
    rw [← hLA, Array.size_map, A.rounds_size _ hq0]
  refine ⟨?_, hsz, fun q hq r hr => ?_⟩
  · show (∑ t ∈ range proof.commitPhaseCommits.size, laOf (toFriR proof) t) + 1 = logMaxOf (toFriR proof)
    rw [logMaxOf, array_foldl_add_eq_sum, hsz]
    rfl
  · have hr' : r < q.commitPhaseOpenings.size := by rw [A.rounds_size q hq]; exact hr
    show (q.commitPhaseOpenings[r]!).logArity = (logAritiesOf (toFriR proof)).getD r 0
    rw [← A.arities q hq, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_eq_getElem hr', getElem!_pos q.commitPhaseOpenings r hr']
    rfl

/-- **Exec ⟹ math.**  If `pcsVerify rounds proof` accepts from challenger state `c` against
`f` (some matrix opened), and the committed rows `C` are what the run's Merkle checks open,
then the FRI layer's `Pcs` of the run is `Consistent` and every sampled query index passes. -/
theorem pcs_consistent_passZ {f : S12 → S12} {c : Challenger} {rounds : List RoundClaim}
    {proof : ZkFriProof} (hacc : (((pcsVerifyZ chkI chkS rounds proof).run c).eval f).1 = true)
    (hne : (!rounds.all (·.mats.isEmpty)) = true) (C : Committed)
    (hC : C.AgreesW chkI chkS f (pcsLogZ chkI chkS f c rounds proof) rounds proof) :
    (pcsOf f c rounds (toFriR proof) C).Consistent ∧
      ∀ j < numQueries, (pcsChallenges f c rounds (toFriR proof)).idxs.getD j 0 ∈
        (pcsOf f c rounds (toFriR proof) C).passIdx omegaK3 := by
  have A := pcsVerifyZ_spec chkI chkS hacc
  obtain ⟨hv, -, hla⟩ := run_factsZ chkI chkS A C
  set ch := pcsChallenges f c rounds (toFriR proof) with hch
  set P := pcsOf f c rounds (toFriR proof) C with hP
  have hL : logMaxOf (toFriR proof) = maxHeight rounds := A.logMax_eq hne
  have hL32 : logMaxOf (toFriR proof) ≤ 32 := A.logMax_le
  refine ⟨⟨hv, seven_ne_zero_K3, fun _ _ => rfl⟩, fun j hj => ?_⟩
  obtain ⟨ro, folded, hoi, hoiW, hvq, hvqW, hfin⟩ := A.query j hj
  set i := ch.idxs.getD j 0 with hi_def
  set q := proof.queryProofs.getD j default with hq_def
  have hqmem : q ∈ proof.queryProofs := by
    have hj' : j < proof.queryProofs.size := by rw [A.num_queries]; exact hj
    rw [hq_def, getD_eq_getElem_arr hj']; exact Array.getElem_mem hj'
  have hi : i < 2 ^ logMaxOf (toFriR proof) := sampleIdxs_lt f _ hj _
  have OI := openInputWith_spec hoi hoiW
  -- the opened rows are the committed ones
  have hrow : ∀ h, ∀ t ∈ termsAt rounds h,
      pxOf (toBOs (·.openedValues) q.inputProof) t =
        entryK (C.input t.a t.b (i >>> (logMaxOf (toFriR proof) - h))) t.c := by
    intro h t ht
    obtain ⟨htl, rfl⟩ := termsAt_lh ht
    obtain ⟨ha, hb, hlh⟩ := mem_termList htl
    obtain ⟨-, -, hM⟩ := height_of_term htl
    have hr : rounds.getD t.a default ∈ rounds := by
      rw [getD_eq_getElem_list ha]; exact List.getElem_mem _
    have hML := maxLhOf_le_maxHeight hr
    obtain ⟨hmv, hmW⟩ := OI.merkle t.a ha
    have := hC.input t.a ha _ _ hmv hmW t.b (by rw [OI.osize t.a ha]; exact hb)
    have hta : t.a < q.inputProof.size := by rw [OI.size]; exact ha
    rw [pxOf, toBOs_getD _ _ hta]
    dsimp only
    rw [this, ← Nat.shiftRight_add]
    congr 3
    rw [lhOf, ← hlh]
    omega
  have hhL : ∀ p ∈ ro, p.1 ≤ logMaxOf (toFriR proof) := by
    intro p hp
    obtain ⟨rnd, hr, mat, hm, hh⟩ := mem_heightsOf.1 ((OI.heights p.1).2 ⟨p.2, hp⟩)
    rw [hL, ← hh]; exact le_maxHeight hr hm
  have hval : ∀ p ∈ ro, p.2.toK3 =
      P.run.input p.1 (ptTop omegaK3 (logMaxOf (toFriR proof)) i ^ 2 ^ (logMaxOf (toFriR proof) - p.1)) := by
    intro p hp
    rw [OI.value p hp]
    exact accSum_eq_batched C _ hL32 (hhL p hp) (hrow p.1) hi
  have hzero : ∀ hh, (∀ v, (hh, v) ∉ ro) → ∀ y, P.run.input hh y = 0 := by
    intro hh hno y
    have hnil : termsAt rounds hh = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro t ht
      obtain ⟨htl, rfl⟩ := termsAt_lh ht
      obtain ⟨v, hv'⟩ := (OI.heights t.lh).1 (height_of_term htl).1
      exact hno v hv'
    show (openingsOf rounds C).batched (ι3 7) ch.alpha.toK3 hh y = 0
    simp [Openings.batched, openingsOf, hnil]
  obtain ⟨hpass, hlast, hreach⟩ := verifyQueryWith_spec (d := P.run) C.fri hvq hvqW rfl hL32 hv
    (A.rounds_size q hqmem).symm (fun r hr => hla q hqmem r hr) (fun r _ => rfl) (fun r _ => rfl)
    (fun r hr => hC.fri r hr) hi OI.sorted hval hzero
  classical
  simp only [Pcs.passIdx, Finset.mem_filter]
  refine ⟨mem_range.2 hi, ⟨?_, ?_, hpass, ?_⟩⟩
  · intro h hh
    obtain ⟨v, hv'⟩ := (OI.heights h).1 hh
    exact hreach _ hv'
  · intro h hh k hk
    have hk' : k < (termsAt rounds h).length := hk
    set t := (termsAt rounds h).getD k default with ht
    have htm : t ∈ termsAt rounds h := by
      rw [ht, getD_eq_getElem_list hk']; exact List.getElem_mem _
    obtain ⟨htl, htlh⟩ := termsAt_lh htm
    have hhL' : h ≤ logMaxOf (toFriR proof) := by
      rw [hL, ← htlh]; exact (height_of_term htl).2.1
    have := OI.avoid t htl
    rw [htlh, xAt_eq hhL' hL32] at this
    exact this
  · exact hlast.symm.trans hfin

end

end Verifier.V4.ZkPcs
