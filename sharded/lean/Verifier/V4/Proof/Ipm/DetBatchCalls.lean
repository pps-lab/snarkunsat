import Verifier.V4.Proof.Ipm.DetBatch

/-!
# Det step: the calls of a shard's transcript (`batch_calls`)

For shard `k` of the accepting run: the `α` call and the `ζ`
call of its transcript (`batchTranscript sh (some shared)` from `Challenger.init`), where `α`
and `ζ` are read, where the main, preprocessed, permutation and quotient roots are absorbed,
and the challenger's ghost state after `ζ` — the state `X.c k` in which the PCS check starts:
its chain is exactly the `ζ` call's chain, and it has absorbed exactly `X.encZ k`.

Ingredients: `batch_rounds` (`Transcripts.lean`),
`obsD_preAlpha`, `obsD_observeCommit`, `chain_of_stream` (`ObsD.lean`), `Ctx.batchLog_inT`
(the transcript's calls are in the trace; `mem_inputs_of_log`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Verifier.V4.Challenger

/-- **The calls of shard `k`'s transcript**, and the ghost state of the challenger after it. -/
structure BatchCalls (X : Ctx) (k : ℕ) where
  alpha : Call X.π X.t (X.encA k)
  zeta : Call X.π X.t (X.encZ k)
  zeta_after : alpha.Before zeta
  alpha_eq : (X.ch k).alpha.toK3 = ofCoeffs3 fun i => sampleAt X.π alpha.x (0 + i)
  zeta_eq : (X.ch k).zeta.toK3 = ofCoeffs3 fun i => sampleAt X.π zeta.x (0 + i)
  absIn : ∀ a < 4, a ≠ 1 → Absorbs X.π (rootOf ((X.OC k).getD a default).commit) alpha
  absQuot : Absorbs X.π (rootOf ((X.OC k).getD 1 default).commit) zeta
  bsT : List (List Fp)
  inv : ChInv X.π (X.c k) (zeta.xs ++ [zeta.x]) bsT
  total : absorbedTotal (X.c k) bsT = X.encZ k

section Gen

variable {π : Equiv.Perm St12} {t : Hist 6}

/-- A chain's last call does not occur earlier in the chain (its calls being in the trace), so a
chain to the same call that is a prefix of it is it. -/
theorem chain_prefix_eq (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t) {xs ys : List St12}
    {x : St12} {bs : List (List Fp)} (hc : DChain π xs x bs) (hin : ∀ y ∈ xs ++ [x], y ∈ t.map inp)
    (hp : ys ++ [x] <+: xs ++ [x]) : ys = xs := by
  have hlt := (duplex_timing ht hnc hc hin).2.2.2.1
  rcases List.prefix_concat_iff.1 hp with h | h
  · exact (List.append_inj' h rfl).1
  · exact absurd (hlt x (h.subset (by simp))) (lt_irrefl _)

theorem prefix_of_append_eq {A B C : List St12} {z : St12} (h : A ++ B = C ++ [z]) (hB : B ≠ []) :
    A <+: C := by
  rcases List.eq_nil_or_concat B with hb | ⟨B', b, rfl⟩
  · exact absurd hb hB
  rw [List.concat_eq_append, ← List.append_assoc] at h
  exact ⟨B', (List.append_inj' h rfl).1⟩

/-- **A shard's transcript, call by call** (generic in the trace): the `α` and `ζ` calls, where
the roots are absorbed, and the ghost state the transcript ends in. -/
theorem batch_calls_gen (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t) (sh : Shard)
    (p : EF3 × EF3) (hq : encCommit sh.proof.quotientCommit ≠ [])
    (hlog : ∀ e ∈ ((batchTranscript sh (some p)).run Challenger.init).log (liftPerm12 π),
      logEntry12 e ∈ t) :
    ∃ (alpha : Call π t (encPreAlpha sh p))
      (zeta : Call π t (encPreAlpha sh p ++ encCommit sh.proof.quotientCommit)),
      alpha.Before zeta ∧
      (((batchTranscript sh (some p)).run Challenger.init).eval (liftPerm12 π)).1.alpha.toK3 =
        ofCoeffs3 (fun i => sampleAt π alpha.x (0 + i)) ∧
      (((batchTranscript sh (some p)).run Challenger.init).eval (liftPerm12 π)).1.zeta.toK3 =
        ofCoeffs3 (fun i => sampleAt π zeta.x (0 + i)) ∧
      (∀ d ∈ (sh.proof.mainCommit.toList ++ [sh.preRoot]) ++
        (sh.proof.permutationCommit.getD #[]).toList, Absorbs π (digestBlk d) alpha) ∧
      (∀ d ∈ sh.proof.quotientCommit.toList, Absorbs π (digestBlk d) zeta) ∧
      ∃ bsT, ChInv π (((batchTranscript sh (some p)).run Challenger.init).eval (liftPerm12 π)).2
          (zeta.xs ++ [zeta.x]) bsT ∧
        absorbedTotal (((batchTranscript sh (some p)).run Challenger.init).eval (liftPerm12 π)).2
          bsT = encPreAlpha sh p ++ encCommit sh.proof.quotientCommit := by
  have hin : ∀ y ∈ (((batchTranscript sh (some p)).run Challenger.init).log (liftPerm12 π)).map
      (·.1.toSt), y ∈ t.map inp := fun y hy => mem_inputs_of_log hlog hy
  clear hlog
  rw [batchTranscript_eq] at hin ⊢
  simp only [T.eval_bind, T.log_bind, T.eval_pure, T.log_pure, List.append_nil,
    List.map_append] at hin ⊢
  set c0 := Challenger.init
  obtain ⟨xs1, bs1, h1, hl1, ha1, -, hn1⟩ := obs_preAlpha (π := π) sh p c0 [] [] (chInv_init π)
  have hr1 := hn1 (by simp [encPreAlpha, encBinding_ne])
  simp only [List.nil_append] at h1 ha1
  set c1 := (((preAlpha sh p).run c0).eval (liftPerm12 π)).2 with hc1
  have h0abs : absorbedTotal c0 [] = [] := by simp [absorbedTotal, c0, Challenger.init]
  rw [h0abs, List.nil_append] at ha1
  obtain ⟨xa, xsa, bsa, hda, hfa, hla, hpa, hva, bsa', hsa, hfa'⟩ := sampleEF_first h1 hr1
  set c2 := ((sampleEF.run c1).eval (liftPerm12 π)).2 with hc2
  set LA := xs1 ++ ((sampleEF.run c1).log (liftPerm12 π)).map (·.1.toSt) with hLA
  obtain ⟨xs3, bs3, h3, hl3, ha3, -, hn3⟩ := obs_observeCommit (π := π)
    sh.proof.quotientCommit c2 _ _ hsa.1
  set c3 := (((observeCommit sh.proof.quotientCommit).run c2).eval (liftPerm12 π)).2 with hc3
  obtain ⟨xz, xsz, bsz, hdz, hfz, hlz, hpz, hvz, bsz', hsz, hfz'⟩ := sampleEF_first h3 (hn3 hq)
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
  have habs2 : absorbedTotal c2 (bs1 ++ bsa') = encPreAlpha sh p := by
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
    exact hq (List.append_cancel_left (e1.symm.trans (List.append_nil _).symm))
  refine ⟨⟨xa, xsa, bsa, hda, by rw [eA]; exact hinA, by rw [hfa, ha1], hla⟩,
    ⟨xz, xsz, bsz, hdz, by rw [eZ]; exact hinZ, by rw [hfz, ha3]; rfl, hlz⟩, ?_, hva, hvz,
    fun d hd => ?_, fun d hd => ?_, bs1 ++ bsa' ++ bs3 ++ bsz', ?_, ?_⟩
  · show xsa ++ [xa] <+: xsz
    rw [eA]
    exact prefix_of_append_eq (eZ.trans (List.append_assoc LA xs3 LZ)).symm hne
  · obtain ⟨x', ys, bs', k1, k2, k3⟩ := (obsD_preAlpha (π := π) sh p).2 c0 [] [] (chInv_init π)
      sampleEF chSpec_sampleEF chCall_sampleEF d hd
    refine ⟨x', ys, bs', k1, k2, ?_⟩
    rw [StateT.run_bind, Prog.log_bind, List.map_append, hl1, List.nil_append] at k3
    show _ <+: xsa ++ [xa]
    rw [eA]; exact k3
  · obtain ⟨x', ys, bs', k1, k2, k3⟩ := (obsD_observeCommit (π := π) sh.proof.quotientCommit).2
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
    rw [hfz', ha3]; rfl

end Gen

theorem absorbs_rootOf {π : Equiv.Perm St12} {t : Hist 6} {A : List Fp} {c : Call π t A}
    {cm : Array Digest} (hs : cm.size = 1) (h : ∀ d ∈ cm.toList, Absorbs π (digestBlk d) c) :
    Absorbs π (rootOf cm) c := by
  rw [rootOf_one hs]
  exact h _ (Array.getElem_mem_toList _)

/-- **Shard `k`'s transcript calls.** -/
theorem batch_calls (X : Ctx) {k : ℕ} (hk : k < X.n) : Nonempty (BatchCalls X k) := by
  have hco := X.commits hk
  have hq : encCommit (X.sh k).proof.quotientCommit ≠ [] := by
    rw [encCommit_one (quot_size hco)]
    simp [Digest.toList]
  obtain ⟨alpha, zeta, hbef, hva, hvz, habs, habq, bsT, hinv, htot⟩ :=
    batch_calls_gen X.ht X.hnc (X.sh k) X.R.shared hq (X.batchLog_inT hk)
  refine ⟨⟨alpha, zeta, hbef, ?_, ?_, ?_, ?_, bsT, hinv, htot⟩⟩
  · rw [X.ch_eq]; exact hva
  · rw [X.ch_eq]; exact hvz
  · intro a ha h1
    rcases a with _ | _ | _ | _ | a
    · show Absorbs X.π (rootOf (X.sh k).proof.mainCommit) alpha
      exact absorbs_rootOf (main_size hco) fun d hd => habs d (by simp [hd])
    · exact absurd rfl h1
    · show Absorbs X.π (rootOf #[(X.sh k).preRoot]) alpha
      exact absorbs_rootOf rfl fun d hd => habs d (by simp_all)
    · show Absorbs X.π (rootOf ((X.sh k).proof.permutationCommit.getD #[])) alpha
      exact absorbs_rootOf (perm_size hco) fun d hd => habs d (by simp [hd])
    · omega
  · show Absorbs X.π (rootOf (X.sh k).proof.quotientCommit) zeta
    exact absorbs_rootOf (quot_size hco) habq

end Verifier.V4.Ipm
