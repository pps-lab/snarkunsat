import Verifier.V4.Proof.Ipm.Transcripts
import Verifier.V4.Proof.Ipm.PcsLogs

/-!
# The challenges of a PCS check

From any challenger ghost state: FRI's batching challenge (`obs_sampleEF` with `obs_obsClaims`),
each folding challenge (`betaLoop_rounds`), the proof-of-work call (`pow_round`) and the query
indices (`sampleIdxs_stream`): each read from the samples of a call ending a duplex chain that
absorbed exactly everything before it.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash OracleComp Verifier.V4.Challenger Verifier.V4.Pcs

variable {π : Equiv.Perm St12}

/-- What observing the claimed evaluations absorbs. -/
def encClaims (rounds : List RoundClaim) : List Fp :=
  rounds.flatMap fun rnd => rnd.mats.flatMap fun mat => mat.points.flatMap fun pt =>
    pt.2.toList.flatMap encEF

theorem obs_obsClaims (rounds : List RoundClaim) : Obs π (obsClaims rounds) (encClaims rounds) := by
  unfold obsClaims
  rw [show encClaims rounds = encClaims rounds ++ [] by simp]
  refine obs_bind (obs_forIn_list _ _ (fun rnd : RoundClaim => rnd.mats.flatMap fun mat =>
    mat.points.flatMap fun pt => pt.2.toList.flatMap encEF) (fun rnd _ => ?_) (fun rnd _ c => ?_))
    fun _ => obs_pure ()
  · refine obs_yield (obs_forIn_list _ _ (fun mat : MatClaim => mat.points.flatMap fun pt =>
      pt.2.toList.flatMap encEF) (fun mat _ => ?_) (fun mat _ c => ?_))
    · refine obs_yield (obs_forIn_list _ _ (fun pt : EF3 × Array EF3 => pt.2.toList.flatMap encEF)
        (fun pt _ => ?_) (fun pt _ c => ?_))
      · rcases pt with ⟨z, vals⟩
        exact obs_yield (obs_observeEFs vals)
      · rcases pt with ⟨z, vals⟩
        exact fst_bind_yield _ _ c fun _ c => fst_pure_yield c
    · exact fst_bind_yield _ _ c fun _ c => fst_pure_yield c
  · exact fst_bind_yield _ _ c fun _ c => fst_pure_yield c

/-- **An observation, then a challenge**: the challenge is read from a call that absorbed
everything up to it. -/
theorem obs_sampleEF {P : T PUnit} {l : List Fp} (hP : Obs π P l) (hl : l ≠ []) {c : Challenger}
    {xs : List St12} {bs : List (List Fp)} (hc : ChInv π c xs bs) :
    ∃ x xs0 bs0, DChain π xs0 x bs0 ∧ bs0.flatten = absorbedTotal c bs ++ l ∧
      (∃ B0 b, bs0 = B0 ++ [b] ∧ b ≠ []) ∧
      (∀ y ∈ xs0 ++ [x], y ∈ xs ++ (((P >>= fun _ => sampleEF).run c).log (liftPerm12 π)).map
        (·.1.toSt)) ∧
      (((P >>= fun _ => sampleEF).run c).eval (liftPerm12 π)).1.toK3 =
        ofCoeffs3 (fun i => sampleAt π x (0 + i)) ∧
      ∃ bs', ChInv π (((P >>= fun _ => sampleEF).run c).eval (liftPerm12 π)).2
        (xs ++ (((P >>= fun _ => sampleEF).run c).log (liftPerm12 π)).map (·.1.toSt))
        (bs ++ bs') ∧
        absorbedTotal (((P >>= fun _ => sampleEF).run c).eval (liftPerm12 π)).2 (bs ++ bs') =
          absorbedTotal c bs ++ l := by
  obtain ⟨xs1, bs1, h1, hl1, ha1, -, hn1⟩ := hP c xs bs hc
  obtain ⟨x, xs0, bs0, hd, hf, hlb, hp, hv, bs', hs, hf'⟩ := sampleEF_first h1 (hn1 hl)
  rw [T.eval_bind, T.log_bind, List.map_append]
  refine ⟨x, xs0, bs0, hd, by rw [hf, ha1], hlb, fun y hy => ?_, hv, bs1 ++ bs', ?_, ?_⟩
  · have := hp.subset hy
    rw [← hl1] at this
    simpa [List.append_assoc] using this
  · rw [← hl1] at hs
    simpa [List.append_assoc] using hs.1
  · have hin := hs.2.1
    have : ((((sampleEF.run ((P.run c).eval (liftPerm12 π)).2).eval (liftPerm12 π)).2.input.toList.map
        FE.toF)) = [] := by simp [Array.size_eq_zero_iff.1 hin]
    have e1 : absorbedTotal (((sampleEF.run ((P.run c).eval (liftPerm12 π)).2).eval
        (liftPerm12 π)).2) (bs ++ (bs1 ++ bs')) = (bs ++ bs1 ++ bs').flatten := by
      simp only [absorbedTotal, this, List.append_nil, List.append_assoc]
    rw [e1, hf', ha1]

theorem betaBody_eq (proof : FriProof) (k : ℕ) (betas : Array EF3) :
    betaBody proof k betas = ((observeCommit proof.commitPhaseCommits[k]! >>= fun _ => sampleEF) >>=
      fun b => pure (ForInStep.yield (betas.push b))) := by
  simp only [betaBody, bind_assoc]

/-- **The commit phase**: each `β_r` is read from a call that absorbed everything up to the
`r`-th commit-phase root. -/
theorem betaLoop_rounds (proof : FriProof) : ∀ (l : List ℕ),
    (∀ k ∈ l, encCommit proof.commitPhaseCommits[k]! ≠ []) →
    ∀ (betas : Array EF3) (c : Challenger) (xs : List St12) (bs : List (List Fp)),
    ChInv π c xs bs →
    (((forIn l betas (betaBody proof)).run c).eval (liftPerm12 π)).1.size =
        betas.size + l.length ∧
      (∀ j < betas.size, (((forIn l betas (betaBody proof)).run c).eval (liftPerm12 π)).1[j]? =
        betas[j]?) ∧
      (∀ j < l.length, ∃ x xs0 bs0, DChain π xs0 x bs0 ∧
        bs0.flatten = absorbedTotal c bs ++ (l.take (j + 1)).flatMap
          (fun k => encCommit proof.commitPhaseCommits[k]!) ∧
        (∃ B0 b, bs0 = B0 ++ [b] ∧ b ≠ []) ∧
        (∀ y ∈ xs0 ++ [x], y ∈ xs ++ (((forIn l betas (betaBody proof)).run c).log
          (liftPerm12 π)).map (·.1.toSt)) ∧
        ((((forIn l betas (betaBody proof)).run c).eval (liftPerm12 π)).1.getD (betas.size + j)
          EF3.zero).toK3 = ofCoeffs3 (fun i => sampleAt π x (0 + i))) ∧
      ∃ bs', ChInv π (((forIn l betas (betaBody proof)).run c).eval (liftPerm12 π)).2
          (xs ++ (((forIn l betas (betaBody proof)).run c).log (liftPerm12 π)).map (·.1.toSt))
          (bs ++ bs') ∧
        absorbedTotal (((forIn l betas (betaBody proof)).run c).eval (liftPerm12 π)).2 (bs ++ bs') =
          absorbedTotal c bs ++ l.flatMap (fun k => encCommit proof.commitPhaseCommits[k]!)
  | [], _, betas, c, xs, bs, hc => by
    refine ⟨rfl, fun j _ => rfl, fun j hj => absurd hj (by simp), [], ?_, ?_⟩
    · show ChInv π c (xs ++ []) (bs ++ [])
      simpa using hc
    · show absorbedTotal c (bs ++ []) = absorbedTotal c bs ++ []
      simp
  | k :: l, hne, betas, c, xs, bs, hc => by
    obtain ⟨x, xs0, bs0, hd, hf, hlb, hmem, hv, bs1, hc1, ha1⟩ :=
      obs_sampleEF (obs_observeCommit (π := π) proof.commitPhaseCommits[k]!)
        (hne k (List.mem_cons_self ..)) hc
    set Q := (observeCommit proof.commitPhaseCommits[k]! >>= fun _ => sampleEF : T EF3)
    set v := ((Q.run c).eval (liftPerm12 π)).1
    set c1 := ((Q.run c).eval (liftPerm12 π)).2
    have hbe : ((betaBody proof k betas).run c).eval (liftPerm12 π) =
        (ForInStep.yield (betas.push v), c1) := by
      rw [betaBody_eq, T.eval_bind]; rfl
    have hbl : ((betaBody proof k betas).run c).log (liftPerm12 π) =
        (Q.run c).log (liftPerm12 π) := by
      rw [betaBody_eq, T.log_bind, T.log_pure, List.append_nil]
    obtain ⟨i1, i2, i3, bs2, i4, i5⟩ := betaLoop_rounds proof l
      (fun k' hk' => hne k' (List.mem_cons_of_mem _ hk')) (betas.push v) c1 _ _ hc1
    have eE : ((forIn (k :: l) betas (betaBody proof)).run c).eval (liftPerm12 π) =
        ((forIn l (betas.push v) (betaBody proof)).run c1).eval (liftPerm12 π) := by
      rw [T.forIn_cons_eval, hbe]
    have eL : ((forIn (k :: l) betas (betaBody proof)).run c).log (liftPerm12 π) =
        (Q.run c).log (liftPerm12 π) ++
          ((forIn l (betas.push v) (betaBody proof)).run c1).log (liftPerm12 π) := by
      rw [T.forIn_cons_log, hbe, hbl]
    rw [eE, eL]
    have hsz : (betas.push v).size = betas.size + 1 := Array.size_push _
    refine ⟨by rw [i1, hsz]; simp; omega, fun j hj => ?_, fun j hj => ?_, bs1 ++ bs2, ?_, ?_⟩
    · rw [i2 j (by omega), Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]
    · rcases j with _ | j
      · refine ⟨x, xs0, bs0, hd, by rw [hf]; simp [encCommit], hlb, fun y hy => ?_, ?_⟩
        · have := hmem y hy
          simp only [List.map_append, List.mem_append] at this ⊢
          tauto
        · have h0 := i2 betas.size (by omega)
          rw [Array.getElem?_push_size] at h0
          rw [Array.getD_eq_getD_getElem?, Nat.add_zero, h0]
          exact hv
      · obtain ⟨x', xs0', bs0', hd', hf', hlb', hmem', hv'⟩ := i3 j (by simp at hj; omega)
        refine ⟨x', xs0', bs0', hd', ?_, hlb', fun y hy => ?_, ?_⟩
        · rw [hf', ha1]; simp [List.take_succ_cons, List.append_assoc, encCommit]
        · have := hmem' y hy
          simp only [List.map_append, List.mem_append] at this ⊢
          tauto
        · rw [hsz] at hv'
          rw [show betas.size + (j + 1) = betas.size + 1 + j by omega]
          exact hv'
    · simpa [List.append_assoc] using i4
    · rw [← List.append_assoc, i5, ha1]; simp [List.append_assoc, encCommit]

/-- The observations before the proof-of-work sample: the final polynomial, the arities, the
witness. -/
def qsObs (proof : FriProof) : T PUnit := do
  observeEFs proof.finalPoly
  forIn (logAritiesOf proof) PUnit.unit fun a _ => do
    observe (FE.ofNat a)
    pure (ForInStep.yield PUnit.unit)
  observe proof.queryPowWitness

theorem queryStart_eq (proof : FriProof) :
    queryStart proof = (qsObs proof >>= fun _ => sampleBits queryPowBits >>= fun b =>
      pure (b == 0)) := by
  simp only [queryStart, qsObs, checkWitness, bind_assoc]
  rfl

/-- What `qsObs` absorbs. -/
def encQs (proof : FriProof) : List Fp :=
  (proof.finalPoly.toList.flatMap fun x => x.toList.map FE.toF) ++
    ((logAritiesOf proof).toList.flatMap fun a => [(FE.ofNat a).toF]) ++
    [proof.queryPowWitness.toF]

theorem obs_qsObs (proof : FriProof) : Obs π (qsObs proof) (encQs proof) := by
  unfold qsObs encQs
  rw [← Array.forIn_toList]
  have := obs_bind (obs_observeEFs (π := π) proof.finalPoly) fun _ =>
    obs_bind (obs_forIn_list (logAritiesOf proof).toList _ (fun a => [(FE.ofNat a).toF])
      (fun a _ => obs_yield (obs_observe _)) (fun a _ c => fst_bind_yield _ _ c fun _ c =>
        fst_pure_yield c)) fun _ => obs_observe proof.queryPowWitness
  simpa [List.append_assoc] using this

theorem sampleBits_eval (f : S12 → S12) (L : ℕ) (c : Challenger) :
    ((sampleBits L).run c).eval f =
      ((((sample.run c).eval f).1.canon.toNat % 2 ^ L), ((sample.run c).eval f).2) := by
  simp only [sampleBits, T.eval_bind]; rfl

theorem sampleBits_log (f : S12 → S12) (L : ℕ) (c : Challenger) :
    ((sampleBits L).run c).log f = (sample.run c).log f := by
  simp only [sampleBits, T.log_bind, T.log_pure, List.append_nil]

theorem sampleBits_stream {x : St12} {n : ℕ} {c : Challenger} {xs : List St12}
    {bs : List (List Fp)} (h : Stream π x n c xs bs) (L : ℕ) :
    (((sampleBits L).run c).eval (liftPerm12 π)).1 = (sampleAt π x n).val % 2 ^ L ∧
      ∃ xs' bs', Stream π x (n + 1) (((sampleBits L).run c).eval (liftPerm12 π)).2 xs' bs' := by
  obtain ⟨hv, bs', hs, -⟩ := sample_stream h
  rw [sampleBits_eval]
  exact ⟨by show (Prog.eval (liftPerm12 π) (StateT.run sample c)).1.canon.toNat % 2 ^ L = _; rw [FE.canon_toNat, hv], _, _, hs⟩

/-- **The query indices** are the samples after the proof of work. -/
theorem idx_stream {x : St12} (L : ℕ) : ∀ (j : ℕ) {c : Challenger} {xs : List St12}
    {bs : List (List Fp)}, Stream π x 1 c xs bs →
    ∃ xs' bs', Stream π x (j + 1) (idxState (liftPerm12 π) L j c) xs' bs'
  | 0, c, xs, bs, h => ⟨xs, bs, h⟩
  | j + 1, c, xs, bs, h => by
    obtain ⟨xs', bs', h'⟩ := idx_stream L j h
    rw [idxState_succ']
    exact (sampleBits_stream h' L).2

theorem sampleIdxs_stream {x : St12} {c : Challenger} {xs : List St12} {bs : List (List Fp)}
    (h : Stream π x 1 c xs bs) (L : ℕ) {n j : ℕ} (hj : j < n) :
    (sampleIdxs (liftPerm12 π) L n c).getD j 0 = (sampleAt π x (j + 1)).val % 2 ^ L := by
  rw [sampleIdxs_getD _ _ hj]
  obtain ⟨xs', bs', h'⟩ := idx_stream (π := π) L j h
  exact (sampleBits_stream h' L).1

/-- **The proof-of-work call**: it absorbed everything up to the witness; its first sample
passes the proof of work; the query indices follow. -/
theorem pow_round (proof : FriProof) {c : Challenger} {xs : List St12} {bs : List (List Fp)}
    (hc : ChInv π c xs bs) :
    ∃ x xs0 bs0, DChain π xs0 x bs0 ∧ bs0.flatten = absorbedTotal c bs ++ encQs proof ∧
      (∀ y ∈ xs0 ++ [x], y ∈ xs ++ (((queryStart proof).run c).log (liftPerm12 π)).map
        (·.1.toSt)) ∧
      ((((queryStart proof).run c).eval (liftPerm12 π)).1 = true →
        (sampleAt π x 0).val % 2 ^ queryPowBits = 0) ∧
      ∃ xs' bs', Stream π x 1 (((queryStart proof).run c).eval (liftPerm12 π)).2 xs' bs' := by
  obtain ⟨xs1, bs1, h1, hl1, ha1, -, hn1⟩ := obs_qsObs (π := π) proof c xs bs hc
  obtain ⟨x, xs0, bs0, hd, hf, -, hp, hv, bs', hs, -⟩ := sample_first h1 (hn1 (by simp [encQs]))
  rw [queryStart_eq]
  simp only [T.eval_bind, T.log_bind, T.eval_pure, T.log_pure, List.append_nil, List.map_append,
    sampleBits_eval, sampleBits_log]
  refine ⟨x, xs0, bs0, hd, by rw [hf, ha1], fun y hy => ?_, fun h => ?_, _, _, hs⟩
  · have := hp.subset hy
    rw [← hl1] at this
    simpa [List.append_assoc] using this
  · rw [FE.canon_toNat, hv] at h
    simpa using h

end Verifier.V4.Ipm
