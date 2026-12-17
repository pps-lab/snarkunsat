import Verifier.V4.Proof.Ipm.DetBatchCalls

/-!
# Det step: the call of the shared LogUp pair (`shared_call`)

The cross-shard transcript (`sharedTranscript X.R.run.shards`
from `Challenger.init`, whose calls are in the trace: `Ctx.sharedLog_inT`) samples `(α_L, β_L)`
from a call that absorbed exactly `encShared shards` (`shared_round`, `Transcripts.lean`); every
shard's main and preprocessed roots are absorbed on that call's chain (`obsD_sharedPre`,
`chain_of_stream`, `ObsD.lean`).  `X.R.run.shared = (sharedChallenges shards).eval f`
(`sharedChallenges_eval`).  The nonempty last block: as in `sample_first`.

Note `(X.OC k).getD 0 default).commit = (X.sh k).proof.mainCommit` (size `1` by `commitsOK`) and
`((X.OC k).getD 2 default).commit = #[(X.sh k).preRoot]` (by `rfl` from `openingClaims`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Verifier.V4.Challenger

/-- **The cross-shard transcript's call** (generic in the trace): the shared pair is read from
the call that absorbed `encShared shards`, on whose chain every shard's main and preprocessed
roots are absorbed. -/
theorem shared_call_gen {π : Equiv.Perm St12} {t : Hist 6} (ht : ∀ e ∈ t, π (inp e) = out e)
    (hnc : NoColl t) (shards : List Shard)
    (hlog : ∀ e ∈ ((sharedTranscript shards).run Challenger.init).log (liftPerm12 π),
      logEntry12 e ∈ t) :
    ∃ call : Call π t (encShared shards),
      (((sharedTranscript shards).run Challenger.init).eval (liftPerm12 π)).1.1.toK3 =
        ofCoeffs3 (fun i => sampleAt π call.x (0 + i)) ∧
      (((sharedTranscript shards).run Challenger.init).eval (liftPerm12 π)).1.2.toK3 =
        ofCoeffs3 (fun i => sampleAt π call.x (3 + i)) ∧
      ∀ d ∈ shards.flatMap (fun sh => sh.proof.mainCommit.toList ++ [sh.preRoot]),
        Absorbs π (digestBlk d) call := by
  have hin : ∀ y ∈ (((sharedTranscript shards).run Challenger.init).log (liftPerm12 π)).map
      (·.1.toSt), y ∈ t.map inp := fun y hy => mem_inputs_of_log hlog hy
  clear hlog
  have e : sharedTranscript shards = (do
      sharedPre shards
      let a ← sampleEF
      let b ← sampleEF
      pure (a, b)) := by
    simp only [sharedTranscript, sharedPre, bind_assoc]
  rw [e] at hin ⊢
  simp only [T.eval_bind, T.log_bind, T.eval_pure, T.log_pure, List.append_nil,
    List.map_append] at hin ⊢
  set c0 := Challenger.init
  obtain ⟨xs1, bs1, h1, hl1, ha1, -, hn1⟩ := obs_sharedPre (π := π) shards c0 [] [] (chInv_init π)
  have hr1 := hn1 (by simp [encShared, encUsize])
  have h0abs : absorbedTotal c0 [] = [] := by simp [absorbedTotal, c0, Challenger.init]
  rw [h0abs, List.nil_append] at ha1
  simp only [List.nil_append] at h1 ha1
  set c1 := (((sharedPre shards).run c0).eval (liftPerm12 π)).2 with hc1
  obtain ⟨x, xs0, bs0, hd, hf, hlast, hp, hva, bs', hs, -⟩ := sampleEF_first h1 hr1
  obtain ⟨hvb, -⟩ := sampleEF_stream hs
  set LA := xs1 ++ ((sampleEF.run c1).log (liftPerm12 π)).map (·.1.toSt) with hLA
  rw [hl1] at hin
  have hinA : ∀ y ∈ LA, y ∈ t.map inp := by
    intro y hy
    apply hin
    rw [hLA] at hy
    rw [← List.append_assoc]
    exact List.mem_append_left _ hy
  have eA : xs0 ++ [x] = LA := by
    obtain ⟨ys0, cs0, hd0, he0⟩ := chain_of_stream hs (by norm_num)
    rw [he0] at hp hinA
    rw [chain_prefix_eq ht hnc hd0 hinA hp, he0]
  refine ⟨⟨x, xs0, bs0, hd, by rw [eA]; exact hinA, by rw [hf, ha1], hlast⟩, hva, hvb,
    fun d hd => ?_⟩
  obtain ⟨x', ys, bs'', k1, k2, k3⟩ := (obsD_sharedPre (π := π) shards).2 c0 [] [] (chInv_init π)
    sampleEF chSpec_sampleEF chCall_sampleEF d hd
  refine ⟨x', ys, bs'', k1, k2, ?_⟩
  rw [StateT.run_bind, Prog.log_bind, List.map_append, hl1, List.nil_append] at k3
  show _ <+: xs0 ++ [x]
  rw [eA]; exact k3

/-- **The shared call.** -/
theorem shared_call (X : Ctx) : Nonempty (SharedCall X) := by
  obtain ⟨call, h1, h2, habs⟩ := shared_call_gen X.ht X.hnc X.R.run.shards X.sharedLog_inT
  have e : X.R.run.shared =
      (((sharedTranscript X.R.run.shards).run Challenger.init).eval (liftPerm12 X.π)).1 := by
    simp only [AcceptRun.run]
    unfold AcceptRun.shared
    exact sharedChallenges_eval _ _
  refine ⟨⟨call, by rw [e]; exact h1, by rw [e]; exact h2, fun k hk a ha => ?_⟩⟩
  have hco := X.commits hk
  have hmem : ∀ d ∈ (X.sh k).proof.mainCommit.toList ++ [(X.sh k).preRoot],
      Absorbs X.π (digestBlk d) call :=
    fun d hd => habs d (List.mem_flatMap.2 ⟨X.sh k, X.sh_mem hk, hd⟩)
  rcases ha with rfl | rfl
  · show Absorbs X.π (rootOf (X.sh k).proof.mainCommit) call
    exact absorbs_rootOf (main_size hco) fun d hd => hmem d (List.mem_append_left _ hd)
  · show Absorbs X.π (rootOf #[(X.sh k).preRoot]) call
    exact absorbs_rootOf rfl fun d hd => hmem d (by simp_all)

end Verifier.V4.Ipm
