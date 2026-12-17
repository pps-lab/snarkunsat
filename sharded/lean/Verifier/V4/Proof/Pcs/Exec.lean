import Verifier.V4.Proof.Pcs.Query

/-!
# What an accepting `pcsVerify` establishes, operationally

`pcsVerify_spec`: if `(pcsVerify rounds proof).run c` returns `true` against `f`, then every
structural check of `pcsVerify` held, the challenges are those of `pcsChallenges` (`α` after
observing the claims, the `β`s of the commit phase, the query indices after the proof of
work), and for each of the `numQueries` queries `openInput` and `verifyQuery` accepted with
the final value equal to the final constant — with all their permutation calls among the
calls of the run (`pcsLog`).
-/

namespace Verifier.V4.Pcs


open Verifier.Fri Verifier.V4.Fri Finset Soundness.Model _root_.Verifier.V4.Challenger

/-- The permutation calls of the PCS check. -/
def pcsLog (f : S12 → S12) (c : Challenger) (rounds : List RoundClaim) (proof : FriProof) :
    List (S12 × S12) :=
  ((pcsVerify rounds proof).run c).log f

theorem idxState_succ' (f : S12 → S12) (L : ℕ) (n : ℕ) (c : Challenger) :
    idxState f L (n + 1) c = (((sampleBits L).run (idxState f L n c)).eval f).2 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [idxState, ih]; rfl

theorem sampleIdxs_getD (f : S12 → S12) (L : ℕ) {n j : ℕ} (hj : j < n) (c : Challenger) :
    (sampleIdxs f L n c).getD j 0 = (((sampleBits L).run (idxState f L j c)).eval f).1 := by
  induction n generalizing j c with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [sampleIdxs, List.getD_cons_succ, ih (by omega)]
      rfl

theorem sampleBits_lt (f : S12 → S12) (L : ℕ) (c : Challenger) :
    (((sampleBits L).run c).eval f).1 < 2 ^ L := by
  simp only [sampleBits, T.eval_bind]
  exact Nat.mod_lt _ (by positivity)

theorem sampleIdxs_lt (f : S12 → S12) (L : ℕ) {n j : ℕ} (hj : j < n) (c : Challenger) :
    (sampleIdxs f L n c).getD j 0 < 2 ^ L := by
  rw [sampleIdxs_getD f L hj]; exact sampleBits_lt f L _

theorem logMaxOf_eq (proof : FriProof) :
    Array.foldl (fun x1 x2 => x1 + x2) 0 (logAritiesOf proof) + logBlowup = logMaxOf proof := rfl

/-! ## `pcsVerify`, with its pieces named

`pcsVerifyL` is the source text of `pcsVerify` with the log-arities read through
`logAritiesOf`; the two are equal by definition (`pcsVerify_eq`), so no auto-generated matcher
of `V4/Exec/Fri.lean` is named.  The commit-phase round (an anonymous loop body there) is
`commitBody`, matched by unification (`commitLoop_eval'`, `commitLoop_log'`). -/

/-- One commit-phase round of `pcsVerify`, as written: observe the commitment, check the
(zero-bit) proof of work, sample `β_r`. -/
def commitBody (proof : FriProof) (k : Nat) (s : Option Bool × Array EF3) :
    T (ForInStep (Option Bool × Array EF3)) := do
  observeCommit proof.commitPhaseCommits[k]!
  if !(← checkWitness commitPowBits proof.commitPowWitnesses[k]!) then
    return .done (some false, s.2)
  let b ← sampleEF
  pure (.yield (none, s.2.push b))

/-- `pcsVerify`, with `logAritiesOf` named. -/
def pcsVerifyL (rounds : List RoundClaim) (proof : FriProof) : T Bool := do
  for rnd in rounds do
    for mat in rnd.mats do
      for (_, vals) in mat.points do
        observeEFs vals
  let alpha ← sampleEF
  let nRounds := proof.commitPhaseCommits.size
  if !proof.queryProofs.all (·.commitPhaseOpenings.size == nRounds) then return false
  let logArities : Array Nat := logAritiesOf proof
  if !logArities.all (fun a => 1 ≤ a && a ≤ maxLogArity) then return false
  if !proof.queryProofs.all (fun q => q.commitPhaseOpenings.map (·.logArity) == logArities) then
    return false
  let logMax := logArities.foldl (· + ·) 0 + logBlowup
  if logMax > 32 then return false
  let expected := (rounds.flatMap fun r => r.mats.map (·.logSize + logBlowup)).foldl max 0
  if !rounds.all (·.mats.isEmpty) && logMax != expected then return false
  if proof.commitPowWitnesses.size != nRounds then return false
  let mut betas : Array EF3 := #[]
  for k in [0:nRounds] do
    observeCommit proof.commitPhaseCommits[k]!
    if !(← checkWitness commitPowBits proof.commitPowWitnesses[k]!) then return false
    betas := betas.push (← sampleEF)
  if proof.finalPoly.size != finalPolyLen then return false
  observeEFs proof.finalPoly
  if proof.queryProofs.size != numQueries then return false
  for a in logArities do
    observe (FE.ofNat a)
  if !(← checkWitness queryPowBits proof.queryPowWitness) then return false
  for q in proof.queryProofs do
    let index ← sampleBits logMax
    let some ro ← openInput logMax index alpha q.inputProof rounds | return false
    let some folded ← verifyQuery logMax betas proof.commitPhaseCommits
        q.commitPhaseOpenings index ro | return false
    if !(folded == proof.finalPoly[0]!) then return false
  return true

theorem pcsVerify_eq (rounds : List RoundClaim) (proof : FriProof) :
    pcsVerify rounds proof = pcsVerifyL rounds proof := rfl

/-! ## The commit phase -/

/-- The proof of work of the commit phase is vacuous (`commitPowBits = 0`). -/
theorem checkWitness_commitPow (w : FE) : checkWitness commitPowBits w = pure true := rfl

/-- `betaLoop`'s round. -/
def betaBody (proof : FriProof) (k : Nat) (betas : Array EF3) : T (ForInStep (Array EF3)) := do
  observeCommit proof.commitPhaseCommits[k]!
  let b ← sampleEF
  pure (ForInStep.yield (betas.push b))

theorem betaLoop_eq (proof : FriProof) :
    betaLoop proof = forIn [:proof.commitPhaseCommits.size] (#[] : Array EF3) (betaBody proof) :=
  rfl

theorem commitBody_eq (proof : FriProof) (k : ℕ) (s : Option Bool × Array EF3) :
    commitBody proof k s =
      (fun st => match st with
        | ForInStep.yield b => ForInStep.yield (none, b)
        | ForInStep.done b => ForInStep.done (none, b)) <$> betaBody proof k s.2 := by
  simp only [commitBody, betaBody, checkWitness_commitPow, pure_bind, Bool.not_true,
    Bool.false_eq_true, ite_false, map_bind, map_pure]

/-- **The commit loop of `pcsVerify` is `betaLoop`**: it never stops early, and it computes
the same `β`s with the same calls. -/
theorem commitLoop_run (proof : FriProof) (l : List ℕ) (b : Array EF3) (c : Challenger) :
    (forIn l ((none : Option Bool), b) (commitBody proof)).run c =
      (fun p : Array EF3 × Challenger => ((none, p.1), p.2)) <$>
        (forIn l b (betaBody proof)).run c := by
  induction l generalizing b c with
  | nil => simp
  | cons k l ih =>
    rw [List.forIn_cons, List.forIn_cons, commitBody_eq]
    simp only [betaBody, bind_assoc, pure_bind, StateT.run_bind, map_eq_pure_bind]
    congr 1; funext p1; congr 1; funext p2
    rw [ih, map_eq_pure_bind]

theorem commitLoop_range (proof : FriProof) (c : Challenger) :
    (forIn [:proof.commitPhaseCommits.size] ((none : Option Bool), (#[] : Array EF3))
        (commitBody proof)).run c =
      (fun p : Array EF3 × Challenger => ((none, p.1), p.2)) <$> (betaLoop proof).run c := by
  rw [betaLoop_eq, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  exact commitLoop_run proof _ _ c

theorem commitLoop_eval (f : S12 → S12) (proof : FriProof) (c : Challenger) :
    ((forIn [:proof.commitPhaseCommits.size] ((none : Option Bool), (#[] : Array EF3))
        (commitBody proof)).run c).eval f =
      ((none, (betaRun f c proof).1), (betaRun f c proof).2) := by
  rw [commitLoop_range, map_eq_pure_bind, Prog.eval_bind]
  rfl

theorem commitLoop_log (f : S12 → S12) (proof : FriProof) (c : Challenger) :
    ((forIn [:proof.commitPhaseCommits.size] ((none : Option Bool), (#[] : Array EF3))
        (commitBody proof)).run c).log f = ((betaLoop proof).run c).log f := by
  rw [commitLoop_range, map_eq_pure_bind, Prog.log_bind]
  simp

/-- `commitLoop_eval` for any loop body that is `commitBody` pointwise (the anonymous body of
`pcsVerify`, matched by unification). -/
theorem commitLoop_eval' (f : S12 → S12) (proof : FriProof)
    (body : ℕ → Option Bool × Array EF3 → T (ForInStep (Option Bool × Array EF3)))
    (hbody : ∀ k s, body k s = commitBody proof k s) (c : Challenger) :
    ((forIn [:proof.commitPhaseCommits.size] ((none : Option Bool), (#[] : Array EF3))
        body).run c).eval f =
      ((none, (betaRun f c proof).1), (betaRun f c proof).2) := by
  have : body = commitBody proof := funext fun k => funext fun s => hbody k s
  subst this
  exact commitLoop_eval f proof c

theorem commitLoop_log' (f : S12 → S12) (proof : FriProof)
    (body : ℕ → Option Bool × Array EF3 → T (ForInStep (Option Bool × Array EF3)))
    (hbody : ∀ k s, body k s = commitBody proof k s) (c : Challenger) :
    ((forIn [:proof.commitPhaseCommits.size] ((none : Option Bool), (#[] : Array EF3))
        body).run c).log f = ((betaLoop proof).run c).log f := by
  have : body = commitBody proof := funext fun k => funext fun s => hbody k s
  subst this
  exact commitLoop_log f proof c

/-- One query accepted: `openInput` and `verifyQuery` returned values (with all their calls in
`W`), and the final folded value is the final constant. -/
def QueryOK (f : S12 → S12) (W : List (S12 × S12)) (rounds : List RoundClaim) (proof : FriProof)
    (L : ℕ) (alpha : EF3) (betas : Array EF3) (q : QueryProof) (i : ℕ) : Prop :=
  ∃ ro folded, (openInput L i alpha q.inputProof rounds).eval f = some ro ∧
    (∀ e ∈ (openInput L i alpha q.inputProof rounds).log f, e ∈ W) ∧
    (verifyQuery L betas proof.commitPhaseCommits q.commitPhaseOpenings i ro).eval f = some folded ∧
    (∀ e ∈ (verifyQuery L betas proof.commitPhaseCommits q.commitPhaseOpenings i ro).log f, e ∈ W) ∧
    folded.toK3 = (proof.finalPoly.getD 0 EF3.zero).toK3

/-- **What an accepting `pcsVerify` establishes**, operationally. -/
structure PcsAccepts (f : S12 → S12) (c : Challenger) (rounds : List RoundClaim)
    (proof : FriProof) : Prop where
  rounds_size : ∀ q ∈ proof.queryProofs, q.commitPhaseOpenings.size = proof.commitPhaseCommits.size
  arities : ∀ q ∈ proof.queryProofs, q.commitPhaseOpenings.map (·.logArity) = logAritiesOf proof
  arity_range : ∀ a ∈ logAritiesOf proof, 1 ≤ a ∧ a ≤ maxLogArity
  logMax_le : logMaxOf proof ≤ 32
  logMax_eq : (!rounds.all (·.mats.isEmpty)) = true →
    logMaxOf proof = List.foldl max 0 (rounds.flatMap fun r => r.mats.map (·.logSize + logBlowup))
  pow_size : proof.commitPowWitnesses.size = proof.commitPhaseCommits.size
  final_size : proof.finalPoly.size = finalPolyLen
  num_queries : proof.queryProofs.size = numQueries
  pow : (((queryStart proof).run (betaRun f (alphaRun f c rounds).2 proof).2).eval f).1 = true
  query : ∀ j < numQueries, QueryOK f (pcsLog f c rounds proof) rounds proof (logMaxOf proof)
    (pcsChallenges f c rounds proof).alpha (pcsChallenges f c rounds proof).betas
    (proof.queryProofs.getD j default) ((pcsChallenges f c rounds proof).idxs.getD j 0)

/-- **`pcsVerify` accepted.** -/
theorem pcsVerify_spec {f : S12 → S12} {c : Challenger} {rounds : List RoundClaim}
    {proof : FriProof} (hacc : (((pcsVerify rounds proof).run c).eval f).1 = true) :
    PcsAccepts f c rounds proof := by
  have hW : ∀ e ∈ ((pcsVerify rounds proof).run c).log f, e ∈ pcsLog f c rounds proof :=
    fun e he => he
  rw [pcsVerify_eq] at hacc hW
  unfold pcsVerifyL at hacc hW
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
  generalize hc0 : ((forIn rounds PUnit.unit _ : T PUnit).run c).eval f = p0 at hacc hW
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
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
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  generalize hpf : ((observeEFs proof.finalPoly).run pb.2).eval f = pf at hacc hW
  by_cases c8 : (proof.queryProofs.size != numQueries) = true
  · rw [ite_eq_left c8] at hacc; cases hacc
  rw [ite_eq_right c8] at hacc hW
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  generalize hpar : ((forIn (logAritiesOf proof) PUnit.unit _ : T PUnit).run pf.2).eval f = par
    at hacc hW
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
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
  have hch : pcsChallenges f c rounds proof = ⟨pa.1, pb.1, sampleIdxs f (logMaxOf proof) numQueries pw.2⟩ := by
    simp only [pcsChallenges, hA, hB, hQ]
  -- the query loop
  have key := T.forIn_inv f proof.queryProofs.toList (none, ()) _ pw.2 (pcsLog f c rounds proof) hW
    (fun j (b : Option Bool × Unit) c' => b.1 = none ∧ c' = idxState f (logMaxOf proof) j pw.2 ∧
      ∀ j' < j, QueryOK f (pcsLog f c rounds proof) rounds proof (logMaxOf proof) pa.1 pb.1
        (proof.queryProofs.getD j' default)
        (((sampleBits (logMaxOf proof)).run (idxState f (logMaxOf proof) j' pw.2)).eval f).1)
    (fun b _ => b.1 = some false) ⟨rfl, rfl, fun j' h => absurd h (Nat.not_lt_zero _)⟩ ?_
  rotate_left
  · intro j hj b c' ⟨hb, hc', hprev⟩ hbW
    obtain ⟨b1, u⟩ := b
    simp only at hb
    subst hb hc'
    rw [T.eval_bind]
    rw [T.log_bind] at hbW
    generalize hsb : ((sampleBits (logMaxOf proof)).run
      (idxState f (logMaxOf proof) j pw.2)).eval f = sb at hbW ⊢
    replace hbW := fun e he => hbW e (List.mem_append_right _ he)
    rw [T.eval_bind, T.eval_lift]
    rw [T.log_bind, T.log_lift] at hbW
    have hWo := fun e he => hbW e (List.mem_append_left _ he)
    replace hbW := fun e he => hbW e (List.mem_append_right _ he)
    rw [T.eval_lift] at hbW
    generalize hoi : (openInput (logMaxOf proof) sb.1 pa.1 proof.queryProofs.toList[j].inputProof
      rounds).eval f = oi at hbW hWo ⊢
    rcases oi with _ | ro
    · right; exact ⟨_, _, rfl, rfl⟩
    dsimp only at hbW ⊢
    rw [T.eval_bind, T.eval_lift]
    rw [T.log_bind, T.log_lift] at hbW
    have hWv := fun e he => hbW e (List.mem_append_left _ he)
    generalize hvq : (verifyQuery (logMaxOf proof) pb.1 proof.commitPhaseCommits
      proof.queryProofs.toList[j].commitPhaseOpenings sb.1 ro).eval f = vq at hWv ⊢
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
    · have hjq : j' < proof.queryProofs.size := by simpa using hj
      have hq : proof.queryProofs.getD j' default = proof.queryProofs.toList[j'] := by
        rw [Array.getD_eq_getD_getElem?]; simp [hjq]
      rw [hq, hsb]
      refine ⟨ro, folded, hoi, hWo, hvq, hWv, ?_⟩
      have h1 : (folded == proof.finalPoly[0]!) = true := by simpa using hfin
      rw [EF3.beq_iff] at h1
      rw [h1]
      congr 1
  -- after the loop
  generalize hres : ((forIn proof.queryProofs.toList (none, ()) _ : T (Option Bool × Unit)).run
    pw.2).eval f = res at key hacc
  rcases key with ⟨hr1, -, hall⟩ | hr1
  swap
  · rw [hr1] at hacc; cases hacc
  have hlen : proof.queryProofs.toList.length = numQueries := by simpa using c8
  rw [hlen] at hall
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [Bool.not_eq_true', Bool.not_eq_false] at c1
    simpa using Array.all_eq_true'.1 c1 q hq
  · intro q hq
    simp only [Bool.not_eq_true', Bool.not_eq_false] at c3
    simpa using Array.all_eq_true'.1 c3 q hq
  · intro a ha
    simp only [Bool.not_eq_true', Bool.not_eq_false] at c2
    simpa using Array.all_eq_true'.1 c2 a ha
  · simpa using c4
  · intro hne; simpa [hne] using c5
  · simpa using c6
  · simpa using c7
  · simpa using c8
  · rw [hA, hB, hQ]; simpa using c9
  · intro j hj
    rw [hch]
    dsimp only
    rw [sampleIdxs_getD f _ hj]
    exact hall j hj

end Verifier.V4.Pcs
