import Verifier.V4.Proof.Pcs.Exec

/-!
# The transcript calls of an accepting PCS check

`pcsVerify_logs`: the calls of the transcript parts of an accepting `pcsVerify` — FRI's
batching challenge (`obsClaims`, `sampleEF`), the commit phase (`betaLoop`), the proof of work
(`queryStart`), and each query index (`sampleBits` from `idxState`) — are calls of the run
(`pcsLog`).  (The walk of `pcsVerify_spec`, keeping the log of every stage.)
-/

namespace Verifier.V4.Pcs

open Verifier.Fri Verifier.V4.Fri Finset Soundness.Model _root_.Verifier.V4.Challenger

/-- The transcript calls of a PCS check are calls of the run. -/
structure PcsLogs (f : S12 → S12) (c : Challenger) (rounds : List RoundClaim)
    (proof : FriProof) : Prop where
  alpha1 : ∀ e ∈ ((obsClaims rounds).run c).log f, e ∈ pcsLog f c rounds proof
  alpha2 : ∀ e ∈ (sampleEF.run (((obsClaims rounds).run c).eval f).2).log f,
    e ∈ pcsLog f c rounds proof
  beta : ∀ e ∈ ((betaLoop proof).run (alphaRun f c rounds).2).log f, e ∈ pcsLog f c rounds proof
  qstart : ∀ e ∈ ((queryStart proof).run (betaRun f (alphaRun f c rounds).2 proof).2).log f,
    e ∈ pcsLog f c rounds proof
  idx : ∀ j < numQueries, ∀ e ∈ ((sampleBits (logMaxOf proof)).run (idxState f (logMaxOf proof) j
    (((queryStart proof).run (betaRun f (alphaRun f c rounds).2 proof).2).eval f).2)).log f,
    e ∈ pcsLog f c rounds proof

theorem pcsVerify_logs {f : S12 → S12} {c : Challenger} {rounds : List RoundClaim}
    {proof : FriProof} (hacc : (((pcsVerify rounds proof).run c).eval f).1 = true) :
    PcsLogs f c rounds proof := by
  have hW : ∀ e ∈ ((pcsVerify rounds proof).run c).log f, e ∈ pcsLog f c rounds proof :=
    fun e he => he
  rw [pcsVerify_eq] at hacc hW
  unfold pcsVerifyL at hacc hW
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
  rw [logMaxOf_eq] at hacc hW
  by_cases c1 : (!proof.queryProofs.all fun x => x.commitPhaseOpenings.size == proof.commitPhaseCommits.size) = true
  · rw [ite_eq_left c1] at hacc; cases hacc
  rw [ite_eq_right c1] at hacc hW
  by_cases c2 : (!(logAritiesOf proof).all fun a => decide (1 ≤ a) && decide (a ≤ maxLogArity)) = true
  · rw [ite_eq_left c2] at hacc; cases hacc
  rw [ite_eq_right c2] at hacc hW
  by_cases c3 : (!proof.queryProofs.all fun q =>
      Array.map (fun x => x.logArity) q.commitPhaseOpenings == logAritiesOf proof) = true
  · rw [ite_eq_left c3] at hacc; cases hacc
  rw [ite_eq_right c3] at hacc hW
  by_cases c4 : logMaxOf proof > 32
  · rw [ite_eq_left c4] at hacc; cases hacc
  rw [ite_eq_right c4] at hacc hW
  by_cases c5 : ((!rounds.all fun x => x.mats.isEmpty) && logMaxOf proof != List.foldl max 0
      (List.flatMap (fun r => List.map (fun x => x.logSize + logBlowup) r.mats) rounds)) = true
  · rw [ite_eq_left c5] at hacc; cases hacc
  rw [ite_eq_right c5] at hacc hW
  by_cases c6 : (proof.commitPowWitnesses.size != proof.commitPhaseCommits.size) = true
  · rw [ite_eq_left c6] at hacc; cases hacc
  rw [ite_eq_right c6] at hacc hW
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
  have L3 := fun e he => hW e (List.mem_append_left _ he)
  rw [commitLoop_log' f proof _ ?hb0 pa.2] at L3
  rotate_left
  · intro k s; rfl
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  rw [commitLoop_eval' f proof _ ?hb1 pa.2] at hacc
  rotate_left
  · intro k s; rfl
  rw [commitLoop_eval' f proof _ ?hb2 pa.2] at hW
  rotate_left
  · intro k s; rfl
  generalize hpb : betaRun f pa.2 proof = pb at hacc hW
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
  generalize hpar : ((forIn (logAritiesOf proof) PUnit.unit _ : T PUnit).run pf.2).eval f = par
    at hacc hW
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
  have L6 := fun e he => hW e (List.mem_append_left _ he)
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  generalize hpw : ((checkWitness queryPowBits proof.queryPowWitness).run par.2).eval f = pw
    at hacc hW
  by_cases c9 : (!pw.1) = true
  · rw [ite_eq_left c9] at hacc; cases hacc
  rw [ite_eq_right c9] at hacc hW
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
  replace hW := fun e he => hW e (List.mem_append_left _ he)
  rw [← Array.forIn_toList] at hacc hW
  -- the challenges
  have hA : alphaRun f c rounds = pa := by
    rw [← hpa, ← hc0]; unfold alphaRun obsClaims; simp only [T.eval_bind]; rfl
  have hB : betaRun f pa.2 proof = pb := hpb
  have hQ : ((queryStart proof).run pb.2).eval f = pw := by
    rw [← hpw, ← hpar, ← hpf]; unfold queryStart
    simp only [T.eval_bind]
  -- the query loop
  have key := T.forIn_inv f proof.queryProofs.toList (none, ()) _ pw.2 (pcsLog f c rounds proof) hW
    (fun j (b : Option Bool × Unit) c' => b.1 = none ∧ c' = idxState f (logMaxOf proof) j pw.2 ∧
      ∀ j' < j, ∀ e ∈ ((sampleBits (logMaxOf proof)).run (idxState f (logMaxOf proof) j' pw.2)).log f,
        e ∈ pcsLog f c rounds proof)
    (fun b _ => b.1 = some false) ⟨rfl, rfl, fun j' h => absurd h (Nat.not_lt_zero _)⟩ ?_
  rotate_left
  · intro j hj b c' ⟨hb, hc', hprev⟩ hbW
    obtain ⟨b1, u⟩ := b
    simp only at hb
    subst hb hc'
    rw [T.eval_bind]
    rw [T.log_bind] at hbW
    have hWs := fun e he => hbW e (List.mem_append_left _ he)
    generalize hsb : ((sampleBits (logMaxOf proof)).run
      (idxState f (logMaxOf proof) j pw.2)).eval f = sb at hbW ⊢
    replace hbW := fun e he => hbW e (List.mem_append_right _ he)
    rw [T.eval_bind, T.eval_lift]
    rw [T.log_bind, T.log_lift] at hbW
    replace hbW := fun e he => hbW e (List.mem_append_right _ he)
    rw [T.eval_lift] at hbW
    generalize hoi : (openInput (logMaxOf proof) sb.1 pa.1 proof.queryProofs.toList[j].inputProof
      rounds).eval f = oi at hbW ⊢
    rcases oi with _ | ro
    · right; exact ⟨_, _, rfl, rfl⟩
    dsimp only at hbW ⊢
    rw [T.eval_bind, T.eval_lift]
    generalize hvq : (verifyQuery (logMaxOf proof) pb.1 proof.commitPhaseCommits
      proof.queryProofs.toList[j].commitPhaseOpenings sb.1 ro).eval f = vq
    rcases vq with _ | folded
    · right; exact ⟨_, _, rfl, rfl⟩
    dsimp only
    by_cases hfin : (!folded == proof.finalPoly[0]!) = true
    · right; rw [ite_eq_left hfin]; exact ⟨_, _, rfl, rfl⟩
    left
    rw [ite_eq_right hfin]
    refine ⟨_, _, rfl, rfl, by rw [idxState_succ', hsb], fun j' hj' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
    · exact hprev j' hj'
    · exact hWs
  -- after the loop
  generalize hres : ((forIn proof.queryProofs.toList (none, ()) _ : T (Option Bool × Unit)).run
    pw.2).eval f = res at key hacc
  rcases key with ⟨hr1, -, hall⟩ | hr1
  swap
  · rw [hr1] at hacc; cases hacc
  have hlen : proof.queryProofs.toList.length = numQueries := by simpa using c8
  rw [hlen] at hall
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    unfold obsClaims at he
    rw [T.log_bind, T.log_pure, List.append_nil] at he
    exact L1 e he
  · have : ((obsClaims rounds).run c).eval f = p0 := by
      rw [← hc0]; unfold obsClaims; rw [T.eval_bind]; rfl
    rw [this]; exact L2
  · rw [hA]; exact L3
  · rw [hA, hB]
    intro e he
    unfold queryStart at he
    rw [T.log_bind, T.log_bind] at he
    rcases List.mem_append.1 he with he | he
    · exact L4 e he
    rcases List.mem_append.1 he with he | he
    · rw [hpf] at he; exact L5 e he
    · rw [hpf, hpar] at he; exact L6 e he
  · rw [hA, hB, hQ]
    exact hall

end Verifier.V4.Pcs
