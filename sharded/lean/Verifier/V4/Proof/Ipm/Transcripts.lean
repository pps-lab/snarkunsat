import Verifier.V4.Proof.Ipm.Obs

/-!
# The verifier's transcripts, challenge by challenge

* `sampleEF_first`: a challenge sampled from a `Ready` state is `ofCoeffs3` of the first three
  samples of the round started by a call `x` ending a duplex chain that absorbed exactly what
  was absorbed so far;
* `batch_rounds`: a shard's transcript (`batchTranscript sh (some p)`, restated by
  `batchTranscript_eq`): its `α` call absorbed `encPreAlpha sh p` (binding, shared pair,
  permutation root, terminals), its `ζ` call that and the quotient root; the state it ends in.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash OracleComp Verifier.V4.Challenger Verifier.V4.Pcs

variable {π : Equiv.Perm St12}

/-- **A challenge round** from a `Ready` state: the first three samples. -/
theorem sampleEF_first {c : Challenger} {xs : List St12} {bs : List (List Fp)}
    (hc : ChInv π c xs bs) (hr : Ready c bs) :
    ∃ x xs0 bs0, DChain π xs0 x bs0 ∧ bs0.flatten = absorbedTotal c bs ∧
      (∃ B0 b, bs0 = B0 ++ [b] ∧ b ≠ []) ∧
      xs0 ++ [x] <+: xs ++ ((sampleEF.run c).log (liftPerm12 π)).map (·.1.toSt) ∧
      ((sampleEF.run c).eval (liftPerm12 π)).1.toK3 = ofCoeffs3 (fun i => sampleAt π x (0 + i)) ∧
      ∃ bs', Stream π x 3 ((sampleEF.run c).eval (liftPerm12 π)).2
        (xs ++ ((sampleEF.run c).log (liftPerm12 π)).map (·.1.toSt)) (bs ++ bs') ∧
        (bs ++ bs').flatten = absorbedTotal c bs := by
  obtain ⟨x, xs0, bs0, hdc, hflat, hlast, hpre, v1, b1, h1, f1⟩ := sample_first hc hr
  obtain ⟨v2, b2, h2, f2⟩ := sample_stream h1
  obtain ⟨v3, b3, h3, f3⟩ := sample_stream h2
  refine ⟨x, xs0, bs0, hdc, hflat, hlast, ?_, ?_, ?_⟩
  · unfold sampleEF
    simp only [T.log_bind, T.log_pure, List.append_nil, List.map_append]
    refine hpre.trans ?_
    exact (List.prefix_append_right_inj xs).2 (List.prefix_append _ _)
  · unfold sampleEF
    simp only [T.eval_bind, T.eval_pure]
    exact toK3_of_samples _ _ _ (fun j => sampleAt π x (0 + j)) v1 v2 v3
  · unfold sampleEF
    simp only [T.eval_bind, T.log_bind, T.eval_pure, T.log_pure, List.append_nil, List.map_append,
      List.append_assoc] at h3 ⊢
    refine ⟨b1 ++ b2 ++ b3, by simpa [List.append_assoc] using h3, ?_⟩
    rw [← f1]
    simp [f2, f3]

/-- The terminals loop of a batch transcript. -/
def termsLoop (ts : Array (Option EF3)) : T PUnit :=
  forIn ts PUnit.unit fun t _ => match t with
    | some x => do observeEF x; pure (ForInStep.yield PUnit.unit)
    | none => pure (ForInStep.yield PUnit.unit)

/-- The observations of a shard's transcript before `α` (given the shared pair). -/
def preAlpha (sh : Shard) (p : EF3 × EF3) : T PUnit := do
  observeBinding sh.spec sh.proof sh.preRoot
  observeEF p.1
  observeEF p.2
  observeCommit (sh.proof.permutationCommit.getD #[])
  termsLoop sh.proof.lookupTerminals

/-- A shard's transcript, restated. -/
theorem batchTranscript_eq (sh : Shard) (p : EF3 × EF3) :
    batchTranscript sh (some p) = (do
      preAlpha sh p
      let alpha ← sampleEF
      observeCommit sh.proof.quotientCommit
      let zeta ← sampleEF
      pure ⟨p.1, p.2, alpha, zeta⟩) := by
  obtain ⟨a, b⟩ := p
  simp only [batchTranscript, preAlpha, termsLoop, bind_assoc, pure_bind]
  rfl

/-- What an extension element's observation absorbs. -/
def encEF (x : EF3) : List Fp := x.toList.map FE.toF

/-- What a commitment's observation absorbs. -/
def encCommit (cm : Array Digest) : List Fp := cm.toList.flatMap fun d => d.toList.map FE.toF

/-- What a terminal's observation absorbs. -/
def encTerm : Option EF3 → List Fp
  | some x => encEF x
  | none => []

theorem obs_termsLoop (ts : Array (Option EF3)) :
    Obs π (termsLoop ts) (ts.toList.flatMap encTerm) := by
  unfold termsLoop
  rw [← Array.forIn_toList]
  refine obs_forIn_list _ _ _ (fun t _ => ?_) (fun t _ c => ?_)
  · cases t with
    | some x => exact obs_yield (obs_observeEF x)
    | none => exact obs_pure _
  · cases t with
    | some x => exact fst_bind_yield _ _ c fun _ c => fst_pure_yield c
    | none => exact fst_pure_yield c

/-- What a shard's transcript absorbs before `α`. -/
def encPreAlpha (sh : Shard) (p : EF3 × EF3) : List Fp :=
  encBinding sh.spec sh.proof sh.preRoot ++ (encEF p.1 ++ (encEF p.2 ++
    (encCommit (sh.proof.permutationCommit.getD #[]) ++
      sh.proof.lookupTerminals.toList.flatMap encTerm)))

theorem obs_preAlpha (sh : Shard) (p : EF3 × EF3) : Obs π (preAlpha sh p) (encPreAlpha sh p) :=
  obs_bind (obs_observeBinding _ _ _) fun _ => obs_bind (obs_observeEF _) fun _ =>
    obs_bind (obs_observeEF _) fun _ => obs_bind (obs_observeCommit _) fun _ => obs_termsLoop _

theorem encBinding_ne (s : ShardSpec) (pf : BatchProof) (r : Digest) : encBinding s pf r ≠ [] := by
  simp [encBinding, encUsize]

/-- **A shard's transcript**: its `α` and `ζ` calls, and the state it ends in. -/
theorem batch_rounds (sh : Shard) (p : EF3 × EF3)
    (hq : encCommit sh.proof.quotientCommit ≠ []) :
    (∃ x xs0 bs0, DChain π xs0 x bs0 ∧ bs0.flatten = encPreAlpha sh p ∧
      (∃ B0 b, bs0 = B0 ++ [b] ∧ b ≠ []) ∧
      (∀ y ∈ xs0 ++ [x], y ∈ (((batchTranscript sh (some p)).run Challenger.init).log
        (liftPerm12 π)).map (·.1.toSt)) ∧
      (((batchTranscript sh (some p)).run Challenger.init).eval (liftPerm12 π)).1.alpha.toK3 =
        ofCoeffs3 (fun i => sampleAt π x (0 + i))) ∧
    (∃ x xs0 bs0, DChain π xs0 x bs0 ∧
      bs0.flatten = encPreAlpha sh p ++ encCommit sh.proof.quotientCommit ∧
      (∃ B0 b, bs0 = B0 ++ [b] ∧ b ≠ []) ∧
      (∀ y ∈ xs0 ++ [x], y ∈ (((batchTranscript sh (some p)).run Challenger.init).log
        (liftPerm12 π)).map (·.1.toSt)) ∧
      (((batchTranscript sh (some p)).run Challenger.init).eval (liftPerm12 π)).1.zeta.toK3 =
        ofCoeffs3 (fun i => sampleAt π x (0 + i))) ∧
    ∃ bs, ChInv π (((batchTranscript sh (some p)).run Challenger.init).eval (liftPerm12 π)).2
      ((((batchTranscript sh (some p)).run Challenger.init).log (liftPerm12 π)).map (·.1.toSt)) bs ∧
      absorbedTotal (((batchTranscript sh (some p)).run Challenger.init).eval (liftPerm12 π)).2 bs =
        encPreAlpha sh p ++ encCommit sh.proof.quotientCommit := by
  rw [batchTranscript_eq]
  simp only [T.eval_bind, T.log_bind, T.eval_pure, T.log_pure, List.append_nil, List.map_append]
  set c0 := Challenger.init
  obtain ⟨xs1, bs1, h1, hl1, ha1, -, hn1⟩ := obs_preAlpha (π := π) sh p c0 [] [] (chInv_init π)
  have hr1 := hn1 (by simp [encPreAlpha, encBinding_ne])
  simp only [List.nil_append] at h1 ha1
  set c1 := (((preAlpha sh p).run c0).eval (liftPerm12 π)).2
  have h0abs : absorbedTotal c0 [] = [] := by simp [absorbedTotal, c0, Challenger.init]
  rw [h0abs, List.nil_append] at ha1
  obtain ⟨xa, xsa, bsa, hda, hfa, hla, hpa, hva, bsa', hsa, hfa'⟩ := sampleEF_first h1 hr1
  set c2 := ((sampleEF.run c1).eval (liftPerm12 π)).2
  obtain ⟨xs3, bs3, h3, hl3, ha3, -, hn3⟩ := obs_observeCommit (π := π)
    sh.proof.quotientCommit c2 _ _ hsa.1
  set c3 := (((observeCommit sh.proof.quotientCommit).run c2).eval (liftPerm12 π)).2
  obtain ⟨xz, xsz, bsz, hdz, hfz, hlz, hpz, hvz, bsz', hsz, hfz'⟩ := sampleEF_first h3 (hn3 hq)
  have hin2 : c2.input.size = 0 := hsa.2.1
  have habs2 : absorbedTotal c2 (bs1 ++ bsa') = encPreAlpha sh p := by
    have : c2.input.toList.map FE.toF = [] := by simp [Array.size_eq_zero_iff.1 hin2]
    simp only [absorbedTotal, this, List.append_nil]
    rw [hfa', ha1]
  rw [← hl1] at hpa
  rw [habs2] at ha3
  have hmem : ∀ {L : List St12} {xs0 : List St12} {x : St12}, xs0 ++ [x] <+: L →
      ∀ y ∈ xs0 ++ [x], y ∈ L := fun hp y hy => hp.subset hy
  refine ⟨⟨xa, xsa, bsa, hda, by rw [hfa, ha1], hla, fun y hy => ?_, hva⟩,
    ⟨xz, xsz, bsz, hdz, by rw [hfz, ha3]; rfl, hlz, fun y hy => ?_, hvz⟩,
    bs1 ++ bsa' ++ bs3 ++ bsz', ?_, ?_⟩
  · have := hmem hpa y hy
    simp only [List.mem_append] at this ⊢
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have := hmem hpz y hy
    rw [← hl3, ← hl1] at this
    simp only [List.mem_append, or_assoc] at this ⊢
    exact this
  · have e : List.map (fun x => x.1.toSt) (Prog.log (liftPerm12 π) (StateT.run (preAlpha sh p) c0)) ++
        (List.map (fun x => x.1.toSt) (Prog.log (liftPerm12 π) (StateT.run sampleEF c1)) ++
          (List.map (fun x => x.1.toSt) (Prog.log (liftPerm12 π)
            (StateT.run (observeCommit sh.proof.quotientCommit) c2)) ++
            List.map (fun x => x.1.toSt) (Prog.log (liftPerm12 π) (StateT.run sampleEF c3)))) =
        xs1 ++ List.map (fun x => x.1.toSt) (Prog.log (liftPerm12 π) (StateT.run sampleEF c1)) ++
          xs3 ++ List.map (fun x => x.1.toSt) (Prog.log (liftPerm12 π) (StateT.run sampleEF c3)) := by
      rw [hl1, hl3]; simp only [List.append_assoc]
    rw [e]
    exact hsz.1
  · have hin4 := hsz.2.1
    have : (((sampleEF.run c3).eval (liftPerm12 π)).2.input.toList.map FE.toF) = [] := by
      simp [Array.size_eq_zero_iff.1 hin4]
    simp only [absorbedTotal, this, List.append_nil]
    rw [hfz', ha3]; rfl

/-- What the cross-shard transcript absorbs. -/
def encShared (shards : List Shard) : List Fp :=
  encUsize shardTag ++ (encUsize shards.length ++
    shards.flatMap fun sh => encBinding sh.spec sh.proof sh.preRoot)

/-- The observations of the cross-shard transcript. -/
def sharedPre (shards : List Shard) : T PUnit := do
  observeUsize shardTag
  observeUsize shards.length
  forIn shards PUnit.unit fun sh _ => do
    observeBinding sh.spec sh.proof sh.preRoot
    pure (ForInStep.yield PUnit.unit)

theorem obs_sharedPre (shards : List Shard) : Obs π (sharedPre shards) (encShared shards) :=
  obs_bind (obs_observeUsize _) fun _ => obs_bind (obs_observeUsize _) fun _ =>
    obs_forIn_list _ _ _ (fun _ _ => obs_yield (obs_observeBinding _ _ _))
      (fun _ _ c => fst_bind_yield _ _ c fun _ c => fst_pure_yield c)

/-- **The cross-shard transcript**: the shared pair is the first six samples of the round
started by a call that absorbed exactly `encShared shards`. -/
theorem shared_round (shards : List Shard) :
    ∃ x xs0 bs0, DChain π xs0 x bs0 ∧ bs0.flatten = encShared shards ∧
      (∀ y ∈ xs0 ++ [x], y ∈ (((sharedTranscript shards).run Challenger.init).log
        (liftPerm12 π)).map (·.1.toSt)) ∧
      (((sharedTranscript shards).run Challenger.init).eval (liftPerm12 π)).1.1.toK3 =
        ofCoeffs3 (fun i => sampleAt π x (0 + i)) ∧
      (((sharedTranscript shards).run Challenger.init).eval (liftPerm12 π)).1.2.toK3 =
        ofCoeffs3 (fun i => sampleAt π x (3 + i)) := by
  have e : sharedTranscript shards = (do
      sharedPre shards
      let a ← sampleEF
      let b ← sampleEF
      pure (a, b)) := by
    simp only [sharedTranscript, sharedPre, bind_assoc]
  rw [e]
  simp only [T.eval_bind, T.log_bind, T.eval_pure, T.log_pure, List.append_nil, List.map_append]
  set c0 := Challenger.init
  obtain ⟨xs1, bs1, h1, hl1, ha1, -, hn1⟩ := obs_sharedPre (π := π) shards c0 [] [] (chInv_init π)
  have hr1 := hn1 (by simp [encShared, encUsize])
  have h0abs : absorbedTotal c0 [] = [] := by simp [absorbedTotal, c0, Challenger.init]
  rw [h0abs, List.nil_append] at ha1
  simp only [List.nil_append] at h1 ha1
  obtain ⟨x, xs0, bs0, hd, hf, -, hp, hva, bs', hs, -⟩ := sampleEF_first h1 hr1
  obtain ⟨hvb, -⟩ := sampleEF_stream hs
  refine ⟨x, xs0, bs0, hd, by rw [hf, ha1], fun y hy => ?_, hva, hvb⟩
  have := hp.subset hy
  rw [← hl1] at this
  simp only [List.mem_append] at this ⊢
  rcases this with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end Verifier.V4.Ipm