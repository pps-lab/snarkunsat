import Verifier.V4.Proof.Zk.Pcs.QueryW
import Verifier.V4.Proof.Zk.Ipm.DetDefs

/-!
# What an accepting hiding PCS check establishes, operationally

`zkPcsVerify` (`V4/Exec/ZkFri.lean`) is `pcsVerifyWith` at the ZK opening types and the hiding
Merkle checks.  `pcsVerifyZ chkI chkS` is the same at any two checks; `pcsVerifyZ_spec` is
`pcsVerify_spec` (`Pcs/Exec.lean`) for it.

The FRI-layer objects of `Pcs/Objects.lean` (`pcsChallenges`, `runOf`, `pcsOf`, `logMaxOf`, `laOf`,
`heightOf`) read a FRI proof only through its commitments, arities, final polynomial and
proofs of work, so they are used verbatim at `toFriR proof`, the non-ZK proof with the salts
forgotten.  `pcsVerifyZL` restates `pcsVerifyWith`'s body with the arities named
(`zkLogArities`; `pcsVerifyZ_eq` by `rfl`), and `logAritiesOf_toFri` identifies them with
`logAritiesOf (toFriR proof)`.
-/

set_option autoImplicit false

namespace Verifier.V4.ZkPcs

open Verifier.V4.Pcs Verifier.Fri Verifier.V4.Fri Finset Soundness.Model
  _root_.Verifier.V4.Challenger

/-! ## The salts forgotten -/

/-- A reducible copy of the salt-free projection `ZkFriProof.toFri` (`Zk/Ipm/DetDefs.lean`),
the same term (`toFriR_eq`), used inside the proofs so that its fields rewrite to the proof's;
the statements use `ZkFriProof.toFri`. -/
abbrev toFriR (p : ZkFriProof) : FriProof :=
  { commitPhaseCommits := p.commitPhaseCommits, commitPowWitnesses := p.commitPowWitnesses,
    queryProofs := p.queryProofs.map fun q =>
      ⟨q.inputProof.map (·.toPlain), q.commitPhaseOpenings.map (·.toPlain)⟩,
    finalPoly := p.finalPoly, queryPowWitness := p.queryPowWitness }

theorem toFriR_eq (p : ZkFriProof) : toFriR p = p.toFri := rfl

/-- The arities `pcsVerifyWith` reads (those of the first query). -/
def zkLogArities (p : ZkFriProof) : Array Nat :=
  match p.queryProofs[0]? with
  | some q => q.commitPhaseOpenings.map (·.logArity)
  | none => #[]

theorem logAritiesOf_toFri (p : ZkFriProof) : logAritiesOf (toFriR p) = zkLogArities p := by
  unfold logAritiesOf zkLogArities toFriR
  rw [Array.getElem?_map]
  cases p.queryProofs[0]? with
  | none => rfl
  | some q => simp [ZkCommitPhaseStep.toPlain, Function.comp_def]

/-- The hiding PCS check at any input and commit-phase checks. -/
def pcsVerifyZ (chkI : Commitment → List (Nat × Nat) → Nat → ZkBatchOpening → Prog Bool)
    (chkS : Commitment → List (Nat × Nat) → Nat → Array (Array FE) → ZkCommitPhaseStep → Prog Bool)
    (rounds : List RoundClaim) (proof : ZkFriProof) : T Bool :=
  pcsVerifyWith (·.openedValues) chkI (·.logArity) (·.siblingValues) chkS
    (·.inputProof) (·.commitPhaseOpenings) rounds proof.commitPhaseCommits
    proof.commitPowWitnesses proof.queryProofs proof.finalPoly proof.queryPowWitness

/-- The hiding input check. -/
def hidI : Commitment → List (Nat × Nat) → Nat → ZkBatchOpening → Prog Bool :=
  fun c d i bo => hidingMerkleVerify c d i bo.openedValues bo.salts bo.openingProof

/-- The hiding commit-phase check. -/
def hidS : Commitment → List (Nat × Nat) → Nat → Array (Array FE) → ZkCommitPhaseStep → Prog Bool :=
  fun c d i rows st => hidingMerkleVerify c d i rows st.salts st.openingProof

theorem zkPcsVerify_eq (rounds : List RoundClaim) (proof : ZkFriProof) :
    zkPcsVerify rounds proof = pcsVerifyZ hidI hidS rounds proof := rfl

section
variable (chkI : Commitment → List (Nat × Nat) → Nat → ZkBatchOpening → Prog Bool)
    (chkS : Commitment → List (Nat × Nat) → Nat → Array (Array FE) → ZkCommitPhaseStep → Prog Bool)

/-- `pcsVerifyWith`'s body at the ZK types, with the arities named. -/
def pcsVerifyZL (rounds : List RoundClaim) (proof : ZkFriProof) : T Bool := do
  for rnd in rounds do
    for mat in rnd.mats do
      for (_, vals) in mat.points do
        observeEFs vals
  let alpha ← sampleEF
  let nRounds := proof.commitPhaseCommits.size
  if !proof.queryProofs.all (fun q => q.commitPhaseOpenings.size == nRounds) then return false
  let logArities : Array Nat := zkLogArities proof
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
    let some ro ← openInputWith (·.openedValues) chkI logMax index alpha q.inputProof rounds |
      return false
    let some folded ← verifyQueryWith (·.logArity) (·.siblingValues) chkS logMax betas
        proof.commitPhaseCommits q.commitPhaseOpenings index ro | return false
    if !(folded == proof.finalPoly[0]!) then return false
  return true

theorem pcsVerifyZ_eq (rounds : List RoundClaim) (proof : ZkFriProof) :
    pcsVerifyZ chkI chkS rounds proof = pcsVerifyZL chkI chkS rounds proof := by
  unfold pcsVerifyZ pcsVerifyWith pcsVerifyZL zkLogArities
  cases proof.queryProofs[0]? <;> rfl


/-! ## The spec -/

/-- The permutation calls of the hiding PCS check. -/
def pcsLogZ (f : S12 → S12) (c : Challenger) (rounds : List RoundClaim) (proof : ZkFriProof) :
    List (S12 × S12) :=
  ((pcsVerifyZ chkI chkS rounds proof).run c).log f

theorem zkLogMax_eq (proof : ZkFriProof) :
    Array.foldl (fun x1 x2 => x1 + x2) 0 (logAritiesOf (toFriR proof)) + logBlowup =
      logMaxOf (toFriR proof) := rfl

/-- One query accepted: `openInput` and `verifyQuery` returned values (with all their calls in
`W`), and the final folded value is the final constant. -/
def QueryOKZ (f : S12 → S12) (W : List (S12 × S12)) (rounds : List RoundClaim) (proof : ZkFriProof)
    (L : ℕ) (alpha : EF3) (betas : Array EF3) (q : ZkQueryProof) (i : ℕ) : Prop :=
  ∃ ro folded, (openInputWith (·.openedValues) chkI L i alpha q.inputProof rounds).eval f = some ro ∧
    (∀ e ∈ (openInputWith (·.openedValues) chkI L i alpha q.inputProof rounds).log f, e ∈ W) ∧
    (verifyQueryWith (·.logArity) (·.siblingValues) chkS L betas proof.commitPhaseCommits
      q.commitPhaseOpenings i ro).eval f = some folded ∧
    (∀ e ∈ (verifyQueryWith (·.logArity) (·.siblingValues) chkS L betas proof.commitPhaseCommits
      q.commitPhaseOpenings i ro).log f, e ∈ W) ∧
    folded.toK3 = (proof.finalPoly.getD 0 EF3.zero).toK3

/-- **What an accepting `pcsVerify` establishes**, operationally. -/
structure PcsAcceptsZ (f : S12 → S12) (c : Challenger) (rounds : List RoundClaim)
    (proof : ZkFriProof) : Prop where
  rounds_size : ∀ q ∈ proof.queryProofs, q.commitPhaseOpenings.size = proof.commitPhaseCommits.size
  arities : ∀ q ∈ proof.queryProofs, q.commitPhaseOpenings.map (·.logArity) = logAritiesOf (toFriR proof)
  arity_range : ∀ a ∈ logAritiesOf (toFriR proof), 1 ≤ a ∧ a ≤ maxLogArity
  logMax_le : logMaxOf (toFriR proof) ≤ 32
  logMax_eq : (!rounds.all (·.mats.isEmpty)) = true →
    logMaxOf (toFriR proof) = List.foldl max 0 (rounds.flatMap fun r => r.mats.map (·.logSize + logBlowup))
  pow_size : proof.commitPowWitnesses.size = proof.commitPhaseCommits.size
  final_size : proof.finalPoly.size = finalPolyLen
  num_queries : proof.queryProofs.size = numQueries
  pow : (((queryStart (toFriR proof)).run (betaRun f (alphaRun f c rounds).2 (toFriR proof)).2).eval f).1 = true
  query : ∀ j < numQueries, QueryOKZ chkI chkS f (pcsLogZ chkI chkS f c rounds proof) rounds proof (logMaxOf (toFriR proof))
    (pcsChallenges f c rounds (toFriR proof)).alpha (pcsChallenges f c rounds (toFriR proof)).betas
    (proof.queryProofs.getD j default) ((pcsChallenges f c rounds (toFriR proof)).idxs.getD j 0)

/-- **`pcsVerify` accepted.** -/
theorem pcsVerifyZ_spec {f : S12 → S12} {c : Challenger} {rounds : List RoundClaim}
    {proof : ZkFriProof} (hacc : (((pcsVerifyZ chkI chkS rounds proof).run c).eval f).1 = true) :
    PcsAcceptsZ chkI chkS f c rounds proof := by
  have hW : ∀ e ∈ ((pcsVerifyZ chkI chkS rounds proof).run c).log f,
      e ∈ pcsLogZ chkI chkS f c rounds proof := fun e he => he
  rw [pcsVerifyZ_eq] at hacc hW
  unfold pcsVerifyZL at hacc hW
  rw [← logAritiesOf_toFri] at hacc hW
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
  generalize hc0 : ((forIn rounds PUnit.unit _ : T PUnit).run c).eval f = p0 at hacc hW
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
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
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  generalize hpf : ((observeEFs proof.finalPoly).run pb.2).eval f = pf at hacc hW
  by_cases c8 : (proof.queryProofs.size != numQueries) = true
  · rw [ite_eq_left c8] at hacc; cases hacc
  rw [ite_eq_right c8] at hacc hW
  rw [T.eval_bind] at hacc
  rw [T.log_bind] at hW
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  generalize hpar : ((forIn (logAritiesOf (toFriR proof)) PUnit.unit _ : T PUnit).run pf.2).eval f = par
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
  have hB : betaRun f pa.2 (toFriR proof) = pb := hpb
  have hQ : ((queryStart (toFriR proof)).run pb.2).eval f = pw := by
    rw [← hpw, ← hpar, ← hpf]; unfold queryStart
    simp only [T.eval_bind]
  have hch : pcsChallenges f c rounds (toFriR proof) = ⟨pa.1, pb.1, sampleIdxs f (logMaxOf (toFriR proof)) numQueries pw.2⟩ := by
    simp only [pcsChallenges, hA, hB, hQ]
  -- the query loop
  have key := T.forIn_inv f proof.queryProofs.toList (none, ()) _ pw.2 (pcsLogZ chkI chkS f c rounds proof) hW
    (fun j (b : Option Bool × Unit) c' => b.1 = none ∧ c' = idxState f (logMaxOf (toFriR proof)) j pw.2 ∧
      ∀ j' < j, QueryOKZ chkI chkS f (pcsLogZ chkI chkS f c rounds proof) rounds proof (logMaxOf (toFriR proof)) pa.1 pb.1
        (proof.queryProofs.getD j' default)
        (((sampleBits (logMaxOf (toFriR proof))).run (idxState f (logMaxOf (toFriR proof)) j' pw.2)).eval f).1)
    (fun b _ => b.1 = some false) ⟨rfl, rfl, fun j' h => absurd h (Nat.not_lt_zero _)⟩ ?_
  rotate_left
  · intro j hj b c' ⟨hb, hc', hprev⟩ hbW
    obtain ⟨b1, u⟩ := b
    simp only at hb
    subst hb hc'
    rw [T.eval_bind]
    rw [T.log_bind] at hbW
    generalize hsb : ((sampleBits (logMaxOf (toFriR proof))).run
      (idxState f (logMaxOf (toFriR proof)) j pw.2)).eval f = sb at hbW ⊢
    replace hbW := fun e he => hbW e (List.mem_append_right _ he)
    rw [T.eval_bind, T.eval_lift]
    rw [T.log_bind, T.log_lift] at hbW
    have hWo := fun e he => hbW e (List.mem_append_left _ he)
    replace hbW := fun e he => hbW e (List.mem_append_right _ he)
    rw [T.eval_lift] at hbW
    generalize hoi : (openInputWith (·.openedValues) chkI (logMaxOf (toFriR proof)) sb.1 pa.1
      proof.queryProofs.toList[j].inputProof rounds).eval f = oi at hbW hWo ⊢
    rcases oi with _ | ro
    · right; exact ⟨_, _, rfl, rfl⟩
    dsimp only at hbW ⊢
    rw [T.eval_bind, T.eval_lift]
    rw [T.log_bind, T.log_lift] at hbW
    have hWv := fun e he => hbW e (List.mem_append_left _ he)
    generalize hvq : (verifyQueryWith (·.logArity) (·.siblingValues) chkS (logMaxOf (toFriR proof)) pb.1
      proof.commitPhaseCommits proof.queryProofs.toList[j].commitPhaseOpenings sb.1 ro).eval f = vq
      at hWv ⊢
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


end

/-! ## The non-ZK check is the parametric one

`pcsVerifyWith`'s arities are read by a `match` on `queries[0]?` at a generic query type, whose
auxiliary matcher is a different constant from `pcsVerify`'s (a matcher is shared only between
matches of the same type); the elaborator's defeq check (`Meta.isDefEq`) does not unfold a matcher whose
discriminant is not a constructor, which is why `rfl` fails.  Splitting on the discriminant
first closes it. -/

/-- `pcsVerify` is `pcsVerifyWith` at the non-ZK opening types and `merkleVerify`. -/
theorem pcsVerify_eq_with (rounds : List RoundClaim) (proof : FriProof) :
    pcsVerify rounds proof = pcsVerifyWith (·.openedValues)
      (fun c d i bo => merkleVerify c d i bo.openedValues bo.openingProof)
      (·.logArity) (·.siblingValues)
      (fun c d i rows st => merkleVerify c d i rows st.openingProof)
      (·.inputProof) (·.commitPhaseOpenings) rounds proof.commitPhaseCommits
      proof.commitPowWitnesses proof.queryProofs proof.finalPoly proof.queryPowWitness := by
  unfold pcsVerify pcsVerifyWith
  cases proof.queryProofs[0]? <;> rfl

end Verifier.V4.ZkPcs
