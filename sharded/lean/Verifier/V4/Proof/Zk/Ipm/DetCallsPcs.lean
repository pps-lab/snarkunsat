import Verifier.V4.Proof.Zk.Ipm.DetCallsRun
import Verifier.V4.Proof.Ipm.DetPcsCallsAux
import Verifier.V4.Proof.Ipm.PcsLogs

/-!
# The challenge calls of a ZK shard's hiding PCS check (copy of `Ipm/DetPcsCalls*.lean`)

The hiding PCS check `zkPcsVerify` is `pcsVerifyWith` at the hiding Merkle checks
(`pcsVerifyZ hidI hidS`).  Its transcript part — the claimed values and FRI's `α`, the commit
phase, the final polynomial, the arities and the proof of work — is that of the non-ZK check on
the salt-free projection `toFriR proof` (`pcsVerifyZ_spec`; `pcsVerifyZ_logs` below, a copy
of `pcsVerify_logs`).  `pcs_chain_zk` is `pcs_chain` over it.
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm OracleComp Verifier
open Verifier.V4 Verifier.V4.ZkPcs _root_.Verifier.V4.Challenger Verifier.Fri Verifier.V4.Fri

namespace Calls

/-! ## The transcript calls of an accepting hiding PCS check -/

section Logs

variable (chkI : Commitment → List (Nat × Nat) → Nat → ZkBatchOpening → Prog Bool)
    (chkS : Commitment → List (Nat × Nat) → Nat → Array (Array FE) → ZkCommitPhaseStep → Prog Bool)

/-- The transcript calls of a hiding PCS check are calls of the run. -/
structure PcsLogsZ (f : S12 → S12) (c : Challenger) (rounds : List RoundClaim)
    (proof : ZkFriProof) : Prop where
  alpha1 : ∀ e ∈ ((obsClaims rounds).run c).log f, e ∈ pcsLogZ chkI chkS f c rounds proof
  alpha2 : ∀ e ∈ (sampleEF.run (((obsClaims rounds).run c).eval f).2).log f,
    e ∈ pcsLogZ chkI chkS f c rounds proof
  beta : ∀ e ∈ ((betaLoop (toFriR proof)).run (alphaRun f c rounds).2).log f,
    e ∈ pcsLogZ chkI chkS f c rounds proof
  qstart : ∀ e ∈ ((queryStart (toFriR proof)).run
      (betaRun f (alphaRun f c rounds).2 (toFriR proof)).2).log f,
    e ∈ pcsLogZ chkI chkS f c rounds proof

theorem pcsVerifyZ_logs {f : S12 → S12} {c : Challenger} {rounds : List RoundClaim}
    {proof : ZkFriProof} (hacc : (((pcsVerifyZ chkI chkS rounds proof).run c).eval f).1 = true) :
    PcsLogsZ chkI chkS f c rounds proof := by
  have hW : ∀ e ∈ ((pcsVerifyZ chkI chkS rounds proof).run c).log f,
      e ∈ pcsLogZ chkI chkS f c rounds proof := fun e he => he
  rw [pcsVerifyZ_eq] at hacc hW
  unfold pcsVerifyZL at hacc hW
  rw [← logAritiesOf_toFri] at hacc hW
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
  have L1 := fun e he => hW e (List.mem_append_left _ he)
  generalize hc0 : ((forIn rounds PUnit.unit _ : T PUnit).run c).eval f = p0 at hacc hW
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
  have L2 := fun e he => hW e (List.mem_append_left _ he)
  generalize hpa : (sampleEF.run p0.2).eval f = pa at hacc hW
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  dsimp only at hacc hW
  rw [zkLogMax_eq] at hacc hW
  by_cases c1 : (!proof.queryProofs.all fun x => x.commitPhaseOpenings.size == proof.commitPhaseCommits.size) = true
  · rw [ite_eq_left c1] at hacc; cases hacc
  rw [ite_eq_right c1] at hacc hW
  by_cases c2 : (!(logAritiesOf (toFriR proof)).all fun a => decide (1 ≤ a) && decide (a ≤ maxLogArity)) = true
  · rw [ite_eq_left c2] at hacc; cases hacc
  rw [ite_eq_right c2] at hacc hW
  by_cases c3 : (!proof.queryProofs.all fun q =>
      Array.map (fun x => x.logArity) q.commitPhaseOpenings == logAritiesOf (toFriR proof)) = true
  · rw [ite_eq_left c3] at hacc; cases hacc
  rw [ite_eq_right c3] at hacc hW
  by_cases c4 : logMaxOf (toFriR proof) > 32
  · rw [ite_eq_left c4] at hacc; cases hacc
  rw [ite_eq_right c4] at hacc hW
  by_cases c5 : ((!rounds.all fun x => x.mats.isEmpty) && logMaxOf (toFriR proof) != List.foldl max 0
      (List.flatMap (fun r => List.map (fun x => x.logSize + logBlowup) r.mats) rounds)) = true
  · rw [ite_eq_left c5] at hacc; cases hacc
  rw [ite_eq_right c5] at hacc hW
  by_cases c6 : (proof.commitPowWitnesses.size != proof.commitPhaseCommits.size) = true
  · rw [ite_eq_left c6] at hacc; cases hacc
  rw [ite_eq_right c6] at hacc hW
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
  have L3 := fun e he => hW e (List.mem_append_left _ he)
  rw [commitLoop_log' f (toFriR proof) _ ?hb0 pa.2] at L3
  rotate_left
  · intro k s; rfl
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  rw [commitLoop_eval' f (toFriR proof) _ ?hb1 pa.2] at hacc
  rotate_left
  · intro k s; rfl
  rw [commitLoop_eval' f (toFriR proof) _ ?hb2 pa.2] at hW
  rotate_left
  · intro k s; rfl
  generalize hpb : betaRun f pa.2 (toFriR proof) = pb at hacc hW
  dsimp only at hacc hW
  by_cases c7 : (proof.finalPoly.size != finalPolyLen) = true
  · rw [ite_eq_left c7] at hacc; cases hacc
  rw [ite_eq_right c7] at hacc hW
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
  have L4 := fun e he => hW e (List.mem_append_left _ he)
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  generalize hpf : ((observeEFs proof.finalPoly).run pb.2).eval f = pf at hacc hW
  by_cases c8 : (proof.queryProofs.size != numQueries) = true
  · rw [ite_eq_left c8] at hacc; cases hacc
  rw [ite_eq_right c8] at hacc hW
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
  have L5 := fun e he => hW e (List.mem_append_left _ he)
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  generalize hpar : ((forIn (logAritiesOf (toFriR proof)) PUnit.unit _ : T PUnit).run pf.2).eval f = par
    at hacc hW
  rw [T.log_bind] at hW
  have L6 := fun e he => hW e (List.mem_append_left _ he)
  have hA : alphaRun f c rounds = pa := by
    rw [← hpa, ← hc0]; unfold alphaRun obsClaims; simp only [T.eval_bind]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    unfold obsClaims at he
    rw [T.log_bind, T.log_pure, List.append_nil] at he
    exact L1 e he
  · have : ((obsClaims rounds).run c).eval f = p0 := by
      rw [← hc0]; unfold obsClaims; rw [T.eval_bind]; rfl
    rw [this]; exact L2
  · rw [hA]; exact L3
  · rw [hA, hpb]
    intro e he
    unfold queryStart at he
    rw [T.log_bind, T.log_bind] at he
    rcases List.mem_append.1 he with he | he
    · exact L4 e he
    rcases List.mem_append.1 he with he | he
    · rw [hpf] at he; exact L5 e he
    · rw [hpf, hpar] at he; exact L6 e he

end Logs

/-! ## The challenge calls -/

variable {π : Equiv.Perm St12}

/-- The calls of a hiding PCS check's run (after the ghost chain `xsT`). -/
abbrev pcsMZ (π : Equiv.Perm St12) (c : Challenger) (rounds : List RoundClaim) (proof : ZkFriProof)
    (xsT : List St12) : List St12 :=
  xsT ++ (((zkPcsVerify rounds proof).run c).log (liftPerm12 π)).map (·.1.toSt)

/-- **The challenge calls of a hiding PCS check** (`PcsG` over `toFriR proof`). -/
structure PcsGZ (π : Equiv.Perm St12) (c : Challenger) (rounds : List RoundClaim)
    (proof : ZkFriProof) (xsT : List St12) (A0 : List Fp) where
  fri : GCall π (pcsMZ π c rounds proof xsT) (A0 ++ encClaims rounds)
  beta : (r : ℕ) → r < proof.commitPhaseCommits.size → GCall π (pcsMZ π c rounds proof xsT)
    (A0 ++ encClaims rounds ++ (List.range (r + 1)).flatMap fun j =>
      encCommit proof.commitPhaseCommits[j]!)
  pow : GCall π (pcsMZ π c rounds proof xsT) (A0 ++ encClaims rounds ++
    (List.range proof.commitPhaseCommits.size).flatMap (fun j =>
      encCommit proof.commitPhaseCommits[j]!) ++ encQs (toFriR proof))
  fri_after : xsT <+: fri.xs
  beta_after : ∀ r (hr : r < proof.commitPhaseCommits.size), fri.xs ++ [fri.x] <+: (beta r hr).xs ∧
    ∀ s (hs : s < r), (beta s (hs.trans hr)).xs ++ [(beta s (hs.trans hr)).x] <+: (beta r hr).xs
  pow_after : fri.xs ++ [fri.x] <+: pow.xs ∧
    ∀ r (hr : r < proof.commitPhaseCommits.size), (beta r hr).xs ++ [(beta r hr).x] <+: pow.xs
  fri_eq : (pcsChallenges (liftPerm12 π) c rounds (toFriR proof)).alpha.toK3 =
    ofCoeffs3 fun i => sampleAt π fri.x (0 + i)
  beta_eq : ∀ r (hr : r < proof.commitPhaseCommits.size),
    ((pcsChallenges (liftPerm12 π) c rounds (toFriR proof)).betas.getD r EF3.zero).toK3 =
      ofCoeffs3 fun i => sampleAt π (beta r hr).x (0 + i)
  pow_eq : (sampleAt π pow.x 0).val % 2 ^ queryPowBits = 0
  idx_eq : ∀ j < numQueries, (pcsChallenges (liftPerm12 π) c rounds (toFriR proof)).idxs.getD j 0 =
    (sampleAt π pow.x (j + 1)).val % 2 ^ logMaxOf (toFriR proof)
  absFri : ∀ r (hr : r < proof.commitPhaseCommits.size),
    ∃ x' ys bs', DChain π ys x' bs' ∧ DigestIn (rootOf (proof.commitPhaseCommits.getD r #[])) bs' ∧
      ys ++ [x'] <+: (beta r hr).xs ++ [(beta r hr).x]

/-- **The challenge calls of an accepting hiding PCS check**, from any ghost state. -/
theorem pcs_chain_zk {c : Challenger} {rounds : List RoundClaim} {proof : ZkFriProof}
    {xsT : List St12} {bsT : List (List Fp)} {A0 : List Fp} (hinv : ChInv π c xsT bsT)
    (htot : absorbedTotal c bsT = A0)
    (hacc : (((zkPcsVerify rounds proof).run c).eval (liftPerm12 π)).1 = true)
    (hcl : encClaims rounds ≠ [])
    (hcm : ∀ r < proof.commitPhaseCommits.size, (proof.commitPhaseCommits[r]!).size = 1) :
    Nonempty (PcsGZ π c rounds proof xsT A0) := by
  subst htot
  rw [zkPcsVerify_eq] at hacc
  have HL := pcsVerifyZ_logs hidI hidS hacc
  have HA := pcsVerifyZ_spec hidI hidS hacc
  have memM : ∀ {L : List (S12 × S12)}, (∀ e ∈ L, e ∈ pcsLogZ hidI hidS (liftPerm12 π) c rounds proof) →
      ∀ y ∈ L.map (·.1.toSt), y ∈ pcsMZ π c rounds proof xsT := by
    intro L hL y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact List.mem_append_right _ (List.mem_map.2 ⟨e, hL e he, rfl⟩)
  -- FRI's `α`
  obtain ⟨x1, xs1, bs1, hd1, hf1, hl1, hpre1, heq1, hv1, bsA, hinvA, habsA⟩ :=
    obs_sampleEF' (obs_obsClaims (π := π) rounds) hcl hinv
  have hmem1 : ∀ y ∈ xs1 ++ [x1], y ∈ pcsMZ π c rounds proof xsT := by
    rw [← heq1, T.log_bind, List.map_append]
    intro y hy
    simp only [List.mem_append] at hy
    rcases hy with hy | hy | hy
    · exact List.mem_append_left _ hy
    · exact memM HL.alpha1 y hy
    · exact memM HL.alpha2 y hy
  have eA : ((obsClaims rounds >>= fun _ => sampleEF).run c).eval (liftPerm12 π) =
      alphaRun (liftPerm12 π) c rounds := rfl
  rw [eA] at hv1 hinvA habsA
  -- the commit phase
  have hcne : ∀ k ∈ List.range (toFriR proof).commitPhaseCommits.size,
      encCommit (toFriR proof).commitPhaseCommits[k]! ≠ [] :=
    fun k hk => encCommit_ne (hcm k (List.mem_range.1 hk))
  obtain ⟨-, F, hF, hord, bsB, hinvB, habsB⟩ := beta_chain (π := π) (toFriR proof) _ hcne #[]
    (alphaRun (liftPerm12 π) c rounds).2 _ _ hinvA
  have eBr : ((forIn (List.range (toFriR proof).commitPhaseCommits.size) (#[] : Array EF3)
      (betaBody (toFriR proof))).run (alphaRun (liftPerm12 π) c rounds).2).eval (liftPerm12 π) =
      betaRun (liftPerm12 π) (alphaRun (liftPerm12 π) c rounds).2 (toFriR proof) := by
    unfold betaRun; rw [betaLoop_range]
  have eBl : ((forIn (List.range (toFriR proof).commitPhaseCommits.size) (#[] : Array EF3)
      (betaBody (toFriR proof))).run (alphaRun (liftPerm12 π) c rounds).2).log (liftPerm12 π) =
      ((betaLoop (toFriR proof)).run (alphaRun (liftPerm12 π) c rounds).2).log (liftPerm12 π) := by
    rw [betaLoop_range]
  rw [eBr, eBl] at hF hinvB
  rw [eBr] at habsB
  simp only [List.length_range] at hF hord
  have hmemB : ∀ y ∈ xs1 ++ [x1] ++ (((betaLoop (toFriR proof)).run (alphaRun (liftPerm12 π) c
      rounds).2).log (liftPerm12 π)).map (·.1.toSt), y ∈ pcsMZ π c rounds proof xsT := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hmem1 y hy
    · exact memM HL.beta y hy
  -- the proof of work
  obtain ⟨x3, xs3, bs3, hd3, hf3, hl3, hpre3, heq3, hv3, xsS, bsS, hS⟩ :=
    obs_sample' (obs_qsObs (π := π) (toFriR proof)) (by simp [encQs]) hinvB
  set cB := (betaRun (liftPerm12 π) (alphaRun (liftPerm12 π) c rounds).2 (toFriR proof)).2
  set cQ := (((qsObs (toFriR proof)).run cB).eval (liftPerm12 π)).2
  have eQ : ((queryStart (toFriR proof)).run cB).eval (liftPerm12 π) =
      ((((sample.run cQ).eval (liftPerm12 π)).1.canon.toNat % 2 ^ queryPowBits == 0),
        ((sample.run cQ).eval (liftPerm12 π)).2) := by
    rw [queryStart_eq]; simp only [T.eval_bind, T.eval_pure, sampleBits_eval]; rfl
  have eQl : ((queryStart (toFriR proof)).run cB).log (liftPerm12 π) =
      ((qsObs (toFriR proof)).run cB).log (liftPerm12 π) ++ (sample.run cQ).log (liftPerm12 π) := by
    rw [queryStart_eq]
    simp only [T.log_bind, T.log_pure, sampleBits_log, List.append_nil]
    rfl
  have hmem3 : ∀ y ∈ xs3 ++ [x3], y ∈ pcsMZ π c rounds proof xsT := by
    rw [← heq3, ← List.map_append, ← eQl]
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hmemB y hy
    · exact memM HL.qstart y hy
  have hpow := HA.pow
  rw [eQ] at hpow
  have hpow' : (sampleAt π x3 0).val % 2 ^ queryPowBits = 0 := by
    simp only [beq_iff_eq] at hpow
    rw [FE.canon_toNat, hv3] at hpow
    exact hpow
  have hbflat : ∀ r (hr : r < proof.commitPhaseCommits.size), (F r).2.2.flatten =
      absorbedTotal c bsT ++ encClaims rounds ++ (List.range (r + 1)).flatMap fun j =>
        encCommit proof.commitPhaseCommits[j]! := fun r hr => by
    rw [(hF r hr).2.1, habsA, List.take_range, Nat.min_eq_left (by omega)]
  have habs : ∀ r (hr : r < proof.commitPhaseCommits.size), ∃ x' ys bs', DChain π ys x' bs' ∧
      DigestIn (rootOf (proof.commitPhaseCommits.getD r #[])) bs' ∧
      ys ++ [x'] <+: (F r).2.1 ++ [(F r).1] := fun r hr => by
    have e1 : (List.range proof.commitPhaseCommits.size).getD r 0 = r := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hr]
    have e2 : proof.commitPhaseCommits.getD r #[] = proof.commitPhaseCommits[r]! := by
      simp [Array.getD, getElem!_pos, hr]
    have h1 := hcm r hr
    have hd := (hF r hr).2.2.2.2.2.2
    rw [e1] at hd
    obtain ⟨x', ys, bs', a1, a2, a3⟩ := hd _ (Array.getElem_mem_toList (i := 0) (by omega))
    refine ⟨x', ys, bs', a1, ?_, a3⟩
    rw [e2]
    unfold rootOf
    rw [Array.getElem?_eq_getElem (by omega)]
    exact a2
  exact ⟨{
    fri := ⟨x1, xs1, bs1, hd1, hmem1, hf1, hl1⟩
    beta := fun r hr => ⟨(F r).1, (F r).2.1, (F r).2.2, (hF r hr).1,
      fun y hy => hmemB y ((hF r hr).2.2.2.2.1.subset hy), hbflat r hr, (hF r hr).2.2.1⟩
    pow := ⟨x3, xs3, bs3, hd3, hmem3, by rw [hf3, habsB, habsA], hl3⟩
    fri_after := hpre1
    beta_after := fun r hr => ⟨(hF r hr).2.2.2.1, fun s hs => hord s r hs hr⟩
    pow_after := ⟨(List.prefix_append _ _).trans hpre3,
      fun r hr => (hF r hr).2.2.2.2.1.trans hpre3⟩
    fri_eq := hv1
    beta_eq := fun r hr => by
      have := (hF r hr).2.2.2.2.2.1
      simp only [List.size_toArray, List.length_nil, Nat.zero_add] at this
      exact this
    pow_eq := hpow'
    idx_eq := fun j hj => by
      show (sampleIdxs (liftPerm12 π) (logMaxOf (toFriR proof)) numQueries
        (((queryStart (toFriR proof)).run cB).eval (liftPerm12 π)).2).getD j 0 = _
      rw [eQ]
      exact sampleIdxs_stream hS _ hj
    absFri := habs }⟩

end Calls

end Verifier.V4.Zk
