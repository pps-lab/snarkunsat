import Verifier.V4.Proof.Zk.Ipm.DetCallsRun
import Verifier.V4.Proof.Ipm.DetBatchCalls

/-!
# The calls of a ZK shard's transcript (copy of `Ipm/DetBatchCalls.lean`)

`zkBatchTranscript sh p` restated (`zkBatchTranscript_eq`): the observations before `α`
(`zkPreAlpha`: the ZK binding with `com_F` in shard `0`, the shared triple `α_L, β_L, γ`, the
permutation root, the terminals), `α`, the quotient and randomization roots (`zkMid`), `ζ`.
`Obs`/`ObsD` for each piece (copies of `obs_observeBinding`, `obsD_observeBinding`,
`obs_preAlpha`, `obsD_preAlpha`), then `batch_calls_zk_gen` (copy of `batch_calls_gen`): the `α`
and `ζ` calls, where the roots are absorbed, and the ghost state after `ζ`.
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm OracleComp Verifier
open Verifier.V4 _root_.Verifier.V4.Challenger

namespace Calls

variable {π : Equiv.Perm St12}

/-! ## The transcript, restated -/

/-- The observations of a ZK shard's transcript before `α`. -/
def zkPreAlpha (sh : ZkShard) (p : ZkShared) : T PUnit := do
  zkObserveBinding sh.spec sh.proof sh.preRoot
  observeEF p.alphaL
  observeEF p.betaL
  observeEF p.gamma
  observeCommit (sh.proof.permutationCommit.getD #[])
  termsLoop sh.proof.lookupTerminals

/-- The observations between `α` and `ζ`: the quotient and randomization roots. -/
def zkMid (sh : ZkShard) : T PUnit := do
  observeCommit sh.proof.quotientCommit
  observeCommit (sh.proof.randomCommit.getD #[])

theorem zkBatchTranscript_eq (sh : ZkShard) (p : ZkShared) :
    zkBatchTranscript sh p = (do
      zkPreAlpha sh p
      let alpha ← sampleEF
      zkMid sh
      let zeta ← sampleEF
      pure ⟨p, alpha, zeta⟩) := by
  simp only [zkBatchTranscript, zkPreAlpha, zkMid, termsLoop, bind_assoc]
  rfl

/-! ## What the pieces absorb -/

theorem obs_zkObserveBinding (s : ZkShardSpec) (pf : ZkBatchProof) (r : Option Digest) :
    Obs π (zkObserveBinding s pf r) (encBindingZk s pf r) := by
  cases r with
  | none =>
    have h := obs_bind (obs_observeUsize (π := π) s.zkAirs.length) fun _ =>
      obs_bind (obs_forIn_range s.zkAirs.length _ _ (fun i _ =>
        obs_bind (obs_observeUsize pf.degreeBits[i]!) fun _ =>
          obs_bind (obs_observeUsize (pf.degreeBits[i]! - 1)) fun _ =>
            obs_bind (obs_observeUsize (s.zkAirs.getD i default).mainWidth) fun _ =>
              obs_yield (obs_observeUsize zkNumChunks))
        (fun i u c => fst_bind_yield _ _ c fun _ c => fst_bind_yield _ _ c fun _ c =>
          fst_bind_yield _ _ c fun _ c => fst_bind_yield _ _ c fun _ c => fst_pure_yield c))
      fun _ => obs_bind (obs_observeCommit pf.mainCommit) fun _ =>
        obs_bind (obs_forIn_list s.publicValues _ _ (fun v _ => obs_yield (obs_observeList v))
          (fun v u c => fst_bind_yield _ _ c fun _ c => fst_pure_yield c)) fun _ =>
        obs_bind (obs_forIn_list s.zkAirs _ _ (fun a _ => obs_yield (obs_observeUsize a.preWidth))
          (fun a u c => fst_bind_yield _ _ c fun _ c => fst_pure_yield c)) fun _ =>
          obs_pure (π := π) PUnit.unit
    unfold zkObserveBinding encBindingZk
    simpa only [List.append_assoc, List.append_nil, encCommit] using h
  | some d =>
    have h := obs_bind (obs_observeUsize (π := π) s.zkAirs.length) fun _ =>
      obs_bind (obs_forIn_range s.zkAirs.length _ _ (fun i _ =>
        obs_bind (obs_observeUsize pf.degreeBits[i]!) fun _ =>
          obs_bind (obs_observeUsize (pf.degreeBits[i]! - 1)) fun _ =>
            obs_bind (obs_observeUsize (s.zkAirs.getD i default).mainWidth) fun _ =>
              obs_yield (obs_observeUsize zkNumChunks))
        (fun i u c => fst_bind_yield _ _ c fun _ c => fst_bind_yield _ _ c fun _ c =>
          fst_bind_yield _ _ c fun _ c => fst_bind_yield _ _ c fun _ c => fst_pure_yield c))
      fun _ => obs_bind (obs_observeCommit pf.mainCommit) fun _ =>
        obs_bind (obs_forIn_list s.publicValues _ _ (fun v _ => obs_yield (obs_observeList v))
          (fun v u c => fst_bind_yield _ _ c fun _ c => fst_pure_yield c)) fun _ =>
        obs_bind (obs_forIn_list s.zkAirs _ _ (fun a _ => obs_yield (obs_observeUsize a.preWidth))
          (fun a u c => fst_bind_yield _ _ c fun _ c => fst_pure_yield c)) fun _ =>
          obs_observeDigest d
    unfold zkObserveBinding encBindingZk
    simpa only [List.append_assoc, List.append_nil, encCommit] using h

theorem obsD_zkObserveBinding (s : ZkShardSpec) (pf : ZkBatchProof) (r : Option Digest) :
    ObsD π (zkObserveBinding s pf r) (pf.mainCommit.toList ++ r.toList) := by
  have hpre : ObsD π (forIn [:s.zkAirs.length] PUnit.unit fun i _ => do
        observeUsize pf.degreeBits[i]!
        observeUsize (pf.degreeBits[i]! - 1)
        observeUsize (s.zkAirs.getD i default).mainWidth
        observeUsize zkNumChunks
        pure (ForInStep.yield PUnit.unit)) [] :=
    obsD_spec (chSpec_forIn_range _ _ _ fun _ _ =>
      chSpec_bind (chSpec_observeUsize _) fun _ => chSpec_bind (chSpec_observeUsize _) fun _ =>
        chSpec_bind (chSpec_observeUsize _) fun _ => chSpec_bind (chSpec_observeUsize _) fun _ =>
          chSpec_pure _)
  have hpv : ObsD π (forIn s.publicValues PUnit.unit fun v _ => do
        observeList v
        pure (ForInStep.yield PUnit.unit)) [] :=
    obsD_spec (chSpec_forIn_list _ _ _ fun _ _ => chSpec_bind (chSpec_observeList _) fun _ =>
      chSpec_pure _)
  have hpw : ObsD π (forIn s.zkAirs PUnit.unit fun a _ => do
        observeUsize a.preWidth
        pure (ForInStep.yield PUnit.unit)) [] :=
    obsD_spec (chSpec_forIn_list _ _ _ fun _ _ => chSpec_bind (chSpec_observeUsize _) fun _ =>
      chSpec_pure _)
  cases r with
  | none =>
    unfold zkObserveBinding
    rw [show pf.mainCommit.toList ++ (none : Option Digest).toList =
      [] ++ ([] ++ (pf.mainCommit.toList ++ ([] ++ ([] ++ [])))) by simp]
    exact obsD_bind (obsD_spec (chSpec_observeUsize _))
      (obsD_bind hpre (obsD_bind (obsD_observeCommit pf.mainCommit) (obsD_bind hpv
        (obsD_bind hpw (obsD_spec (chSpec_pure PUnit.unit))))))
  | some d =>
    unfold zkObserveBinding
    rw [show pf.mainCommit.toList ++ (some d).toList =
      [] ++ ([] ++ (pf.mainCommit.toList ++ ([] ++ ([] ++ [d])))) by simp]
    exact obsD_bind (obsD_spec (chSpec_observeUsize _))
      (obsD_bind hpre (obsD_bind (obsD_observeCommit pf.mainCommit) (obsD_bind hpv
        (obsD_bind hpw (obsD_observeDigest d)))))

theorem obs_zkPreAlpha (sh : ZkShard) (p : ZkShared) :
    Obs π (zkPreAlpha sh p) (encPreAlphaZk sh p) := by
  have h := obs_bind (obs_zkObserveBinding (π := π) sh.spec sh.proof sh.preRoot) fun _ =>
    obs_bind (obs_observeEF p.alphaL) fun _ => obs_bind (obs_observeEF p.betaL) fun _ =>
      obs_bind (obs_observeEF p.gamma) fun _ =>
        obs_bind (obs_observeCommit (sh.proof.permutationCommit.getD #[])) fun _ =>
          obs_termsLoop sh.proof.lookupTerminals
  have e : encPreAlphaZk sh p = encBindingZk sh.spec sh.proof sh.preRoot ++ (encEF p.alphaL ++
      (encEF p.betaL ++ (encEF p.gamma ++ (encCommit (sh.proof.permutationCommit.getD #[]) ++
        sh.proof.lookupTerminals.toList.flatMap encTerm)))) := by
    simp only [encPreAlphaZk, List.append_assoc]
  rw [e]
  exact h

theorem obsD_zkPreAlpha (sh : ZkShard) (p : ZkShared) :
    ObsD π (zkPreAlpha sh p) ((sh.proof.mainCommit.toList ++ sh.preRoot.toList) ++
      (sh.proof.permutationCommit.getD #[]).toList) := by
  have h := obsD_bind (obsD_zkObserveBinding (π := π) sh.spec sh.proof sh.preRoot)
    (g := fun _ => observeEF p.alphaL >>= fun _ => observeEF p.betaL >>= fun _ =>
      observeEF p.gamma >>= fun _ =>
      observeCommit (sh.proof.permutationCommit.getD #[]) >>= fun _ =>
        termsLoop sh.proof.lookupTerminals)
    (obsD_bind (obsD_spec (chSpec_observeEF _)) (obsD_bind (obsD_spec (chSpec_observeEF _))
      (obsD_bind (obsD_spec (chSpec_observeEF _))
      (obsD_bind (obsD_observeCommit _) (obsD_spec (chSpec_forIn_array _ _ _ fun t _ => by
        cases t with
        | some x => exact chSpec_bind (chSpec_observeEF x) fun _ => chSpec_pure _
        | none => exact chSpec_pure _))))))
  simp only [List.nil_append, List.append_nil] at h
  exact h

theorem obs_zkMid (sh : ZkShard) :
    Obs π (zkMid sh) (encCommit sh.proof.quotientCommit ++
      encCommit (sh.proof.randomCommit.getD #[])) :=
  obs_bind (obs_observeCommit _) fun _ => obs_observeCommit _

theorem obsD_zkMid (sh : ZkShard) :
    ObsD π (zkMid sh) (sh.proof.quotientCommit.toList ++
      (sh.proof.randomCommit.getD #[]).toList) :=
  obsD_bind (obsD_observeCommit _) (obsD_observeCommit _)

theorem encPreAlphaZk_ne (sh : ZkShard) (p : ZkShared) : encPreAlphaZk sh p ≠ [] := by
  simp [encPreAlphaZk, encBindingZk, encUsize]

/-! ## The calls -/

section Gen

variable {t : Hist 6}

/-- **A ZK shard's transcript, call by call** (generic in the trace): the `α` and `ζ` calls,
where the roots are absorbed, and the ghost state the transcript ends in. -/
theorem batch_calls_zk_gen (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t) (sh : ZkShard)
    (p : ZkShared) (hq : encCommit sh.proof.quotientCommit ≠ [])
    (hlog : ∀ e ∈ ((zkBatchTranscript sh p).run Challenger.init).log (liftPerm12 π),
      logEntry12 e ∈ t) :
    ∃ (alpha : Call π t (encPreAlphaZk sh p))
      (zeta : Call π t (encPreAlphaZk sh p ++ encCommit sh.proof.quotientCommit ++
        encCommit (sh.proof.randomCommit.getD #[]))),
      alpha.Before zeta ∧
      (((zkBatchTranscript sh p).run Challenger.init).eval (liftPerm12 π)).1.alpha.toK3 =
        ofCoeffs3 (fun i => sampleAt π alpha.x (0 + i)) ∧
      (((zkBatchTranscript sh p).run Challenger.init).eval (liftPerm12 π)).1.zeta.toK3 =
        ofCoeffs3 (fun i => sampleAt π zeta.x (0 + i)) ∧
      (∀ d ∈ (sh.proof.mainCommit.toList ++ sh.preRoot.toList) ++
        (sh.proof.permutationCommit.getD #[]).toList, Absorbs π (digestBlk d) alpha) ∧
      (∀ d ∈ sh.proof.quotientCommit.toList ++ (sh.proof.randomCommit.getD #[]).toList,
        Absorbs π (digestBlk d) zeta) ∧
      ∃ bsT, ChInv π (((zkBatchTranscript sh p).run Challenger.init).eval (liftPerm12 π)).2
          (zeta.xs ++ [zeta.x]) bsT ∧
        absorbedTotal (((zkBatchTranscript sh p).run Challenger.init).eval (liftPerm12 π)).2
          bsT = encPreAlphaZk sh p ++ encCommit sh.proof.quotientCommit ++
            encCommit (sh.proof.randomCommit.getD #[]) := by
  have hin : ∀ y ∈ (((zkBatchTranscript sh p).run Challenger.init).log (liftPerm12 π)).map
      (·.1.toSt), y ∈ t.map inp := fun y hy => mem_inputs_of_log hlog hy
  clear hlog
  have hmid : encCommit sh.proof.quotientCommit ++ encCommit (sh.proof.randomCommit.getD #[]) ≠ [] :=
    fun h => hq (List.append_eq_nil_iff.1 h).1
  rw [zkBatchTranscript_eq] at hin ⊢
  simp only [T.eval_bind, T.log_bind, T.eval_pure, T.log_pure, List.append_nil,
    List.map_append] at hin ⊢
  set c0 := Challenger.init
  obtain ⟨xs1, bs1, h1, hl1, ha1, -, hn1⟩ := obs_zkPreAlpha (π := π) sh p c0 [] [] (chInv_init π)
  have hr1 := hn1 (encPreAlphaZk_ne sh p)
  simp only [List.nil_append] at h1 ha1
  set c1 := (((zkPreAlpha sh p).run c0).eval (liftPerm12 π)).2 with hc1
  have h0abs : absorbedTotal c0 [] = [] := by simp [absorbedTotal, c0, Challenger.init]
  rw [h0abs, List.nil_append] at ha1
  obtain ⟨xa, xsa, bsa, hda, hfa, hla, hpa, hva, bsa', hsa, hfa'⟩ := sampleEF_first h1 hr1
  set c2 := ((sampleEF.run c1).eval (liftPerm12 π)).2 with hc2
  set LA := xs1 ++ ((sampleEF.run c1).log (liftPerm12 π)).map (·.1.toSt) with hLA
  obtain ⟨xs3, bs3, h3, hl3, ha3, -, hn3⟩ := obs_zkMid (π := π) sh c2 _ _ hsa.1
  set c3 := (((zkMid sh).run c2).eval (liftPerm12 π)).2 with hc3
  obtain ⟨xz, xsz, bsz, hdz, hfz, hlz, hpz, hvz, bsz', hsz, hfz'⟩ := sampleEF_first h3 (hn3 hmid)
  set LZ := ((sampleEF.run c3).log (liftPerm12 π)).map (·.1.toSt) with hLZ
  rw [hl1, hl3] at hin
  have hinZ : ∀ y ∈ LA ++ xs3 ++ LZ, y ∈ t.map inp := by
    intro y hy
    apply hin
    rw [hLA, List.append_assoc, List.append_assoc] at hy
    exact hy
  have hinA : ∀ y ∈ LA, y ∈ t.map inp := fun y hy =>
    hinZ y (List.mem_append_left _ (List.mem_append_left _ hy))
  -- the chains end exactly at the rounds' calls
  have eA : xsa ++ [xa] = LA := by
    obtain ⟨xs0, bs0, hd0, he0⟩ := chain_of_stream hsa (by norm_num)
    rw [he0] at hpa hinA
    rw [chain_prefix_eq ht hnc hd0 hinA hpa, he0]
  have eZ : xsz ++ [xz] = LA ++ xs3 ++ LZ := by
    obtain ⟨xs0, bs0, hd0, he0⟩ := chain_of_stream hsz (by norm_num)
    rw [he0] at hpz hinZ
    rw [chain_prefix_eq ht hnc hd0 hinZ hpz, he0]
  have habs2 : absorbedTotal c2 (bs1 ++ bsa') = encPreAlphaZk sh p := by
    have : c2.input.toList.map FE.toF = [] := by simp [Array.size_eq_zero_iff.1 hsa.2.1]
    simp only [absorbedTotal, this, List.append_nil]
    rw [hfa', ha1]
  rw [habs2] at ha3
  -- `ζ`'s call is a new call
  have hne : xs3 ++ LZ ≠ [] := by
    intro he
    have l1 := hsa.1.length_eq
    have l2 := hsz.1.length_eq
    rw [List.append_assoc, he, List.append_nil] at l2
    simp only [List.length_append] at l1 l2
    have hb : bs3 ++ bsz' = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_append]; omega)
    have e1 := hfz'
    rw [ha3] at e1
    have e2 : (bs1 ++ bsa' ++ bs3 ++ bsz').flatten = (bs1 ++ bsa').flatten := by
      rw [List.append_assoc (bs1 ++ bsa'), hb, List.append_nil]
    rw [e2, hfa', ha1] at e1
    exact hmid (List.append_cancel_left (e1.symm.trans (List.append_nil _).symm))
  refine ⟨⟨xa, xsa, bsa, hda, by rw [eA]; exact hinA, by rw [hfa, ha1], hla⟩,
    ⟨xz, xsz, bsz, hdz, by rw [eZ]; exact hinZ, by rw [hfz, ha3, List.append_assoc], hlz⟩, ?_,
    hva, hvz, fun d hd => ?_, fun d hd => ?_, bs1 ++ bsa' ++ bs3 ++ bsz', ?_, ?_⟩
  · show xsa ++ [xa] <+: xsz
    rw [eA]
    exact prefix_of_append_eq (eZ.trans (List.append_assoc LA xs3 LZ)).symm hne
  · obtain ⟨x', ys, bs', k1, k2, k3⟩ := (obsD_zkPreAlpha (π := π) sh p).2 c0 [] [] (chInv_init π)
      sampleEF chSpec_sampleEF chCall_sampleEF d hd
    refine ⟨x', ys, bs', k1, k2, ?_⟩
    rw [StateT.run_bind, Prog.log_bind, List.map_append, hl1, List.nil_append] at k3
    show _ <+: xsa ++ [xa]
    rw [eA]; exact k3
  · obtain ⟨x', ys, bs', k1, k2, k3⟩ := (obsD_zkMid (π := π) sh).2
      c2 _ _ hsa.1 sampleEF chSpec_sampleEF chCall_sampleEF d hd
    refine ⟨x', ys, bs', k1, k2, ?_⟩
    rw [StateT.run_bind, Prog.log_bind, List.map_append, hl3] at k3
    show _ <+: xsz ++ [xz]
    rw [eZ, List.append_assoc]; exact k3
  · show ChInv π _ (xsz ++ [xz]) _
    rw [eZ]
    exact hsz.1
  · have hin4 := hsz.2.1
    have : (((sampleEF.run c3).eval (liftPerm12 π)).2.input.toList.map FE.toF) = [] := by
      simp [Array.size_eq_zero_iff.1 hin4]
    simp only [absorbedTotal, this, List.append_nil]
    rw [hfz', ha3, List.append_assoc]

end Gen

end Calls

end Verifier.V4.Zk
