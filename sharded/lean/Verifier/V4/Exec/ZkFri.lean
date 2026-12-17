import Verifier.V4.Exec.Fri
import Verifier.V4.Exec.ZkCert
import Verifier.V4.Exec.ZkCommit

/-!
# The PCS check, parametric in the Merkle check; the hiding instantiation

`TwoAdicFriPcs::verify` / `verify_fri` (`V4/Exec/Fri.lean`) does not depend on how a batch
opening is authenticated beyond one call per opened batch and one per commit-phase step.
`openInputWith`, `verifyQueryWith` and `pcsVerifyWith` are `openInput`, `verifyQuery` and
`pcsVerify` with that call (and the field accessors of the opening types) abstracted:
the bodies are those of `V4/Exec/Fri.lean` verbatim otherwise.  For `openInput` and
`verifyQuery` the non-ZK instantiation is definitionally the existing definition (closed by
`rfl` below); the existing definitions themselves are untouched, since the proofs unfold them.

The ZK instantiation is the hiding MMCS (`MerkleTreeHidingMmcs::verify_batch`,
`p3-merkle-tree 0.6.3 hiding_mmcs.rs`): one salt row of `SALT_ELEMS = 4` elements per opened
row, every row extended by its salt, every matrix width by 4, then the **existing**
`merkleVerify` (`hidingMerkleVerify`).  (Rust checks the unsalted widths, zips the salts
with the rows (`WrongBatchSize`) and lets the inner check reject a salt of another length;
checking `salt.size = 4` up front gives the same verdicts.)  For the FRI commit-phase trees
(`ExtensionMmcs` over the hiding MMCS) the one opened row is the flattened coset of the
folded codeword, `3·arity` base elements, plus its salt.

`HidingFriPcs::verify` itself (merging the random-codeword openings into the claims before the
inner check) is in `V4/Exec/ZkVerify.lean` (`mergeHidden`).
-/

namespace Verifier.V4

open _root_.Verifier.V4.Challenger

/-- `open_input` with the batch-opening check abstracted: `opened bo` are the opened rows,
`check commit dims index bo` authenticates them. -/
def openInputWith {B : Type} (opened : B → Array (Array FE))
    (check : Commitment → List (Nat × Nat) → Nat → B → Prog Bool)
    (logMax index : Nat) (alpha : EF3) (input : Array B)
    (rounds : List RoundClaim) : Prog (Option (List (Nat × EF3))) := do
  if input.size != rounds.length then return none
  -- reduced openings: per log-height, (α-power, accumulator)
  let mut ro : Array (Nat × EF3 × EF3) := #[]
  for (rnd, bo) in rounds.zip input.toList do
    if (opened bo).size != rnd.mats.length then return none
    let mut dims : List (Nat × Nat) := []
    for mat in rnd.mats do
      match mat.points with
      | [] => return none
      | (_, vals) :: _ => dims := dims ++ [(vals.size, 2 ^ (mat.logSize + logBlowup))]
    let maxLh := (rnd.mats.map (·.logSize + logBlowup)).foldl max 0
    let reducedIndex := index >>> (logMax - maxLh)
    if !(← check rnd.commit dims reducedIndex bo) then
      return none
    for (mat, row) in rnd.mats.zip (opened bo).toList do
      let lh := mat.logSize + logBlowup
      let x := queryPoint logMax lh index
      let (k, entry) := match ro.findIdx? (·.1 == lh) with
        | some k => (k, ro[k]!)
        | none => (ro.size, (lh, EF3.one, EF3.zero))
      let mut (_, apow, acc) := entry
      for (z, ps) in mat.points do
        if row.size != ps.size then return none
        let d := z - EF3.ofBase x
        if d.isZero then return none
        let q := d.inv
        for (px, pz) in row.toList.zip ps.toList do
          acc := acc + apow * (pz - EF3.ofBase px) * q
          apow := apow * alpha
      ro := if k < ro.size then ro.set! k (lh, apow, acc) else ro.push (lh, apow, acc)
  -- a reduced opening at the final height must vanish
  for (lh, _, acc) in ro do
    if lh == logBlowup && !acc.isZero then return none
  let sorted := ro.toList.mergeSort (fun a b => a.1 ≥ b.1)
  return some (sorted.map fun (lh, _, acc) => (lh, acc))

/-- `verify_query` with the commit-phase step check abstracted: `check commit dims index rows
st` authenticates the opened (flattened) coset `rows` of step `st`. -/
def verifyQueryWith {S : Type} [Inhabited S] (logArityOf : S → Nat) (siblingsOf : S → Array EF3)
    (check : Commitment → List (Nat × Nat) → Nat → Array (Array FE) → S → Prog Bool)
    (logMax : Nat) (betas : Array EF3) (commits : Array Commitment)
    (steps : Array S) (index : Nat) (ro : List (Nat × EF3)) :
    Prog (Option EF3) := do
  let (first, rest) ← match ro with
    | [] => return none
    | r :: rs => pure (r, rs)
  if first.1 != logMax then return none
  let mut folded := first.2
  let mut rest := rest
  let mut logCur := logMax
  let mut idx := index
  for r in [0:steps.size] do
    let st := steps[r]!
    let maxLa := min maxLogArity logCur
    let la := logArityOf st
    if !(1 ≤ la && la ≤ maxLa) then return none
    let arity := 2 ^ la
    if (siblingsOf st).size != arity - 1 then return none
    let pos := idx % arity
    let evals := (Array.range arity).map fun j =>
      if j == pos then folded
      else if j < pos then (siblingsOf st).getD j EF3.zero
      else (siblingsOf st).getD (j - 1) EF3.zero
    let logFolded := logCur - la
    idx := idx >>> la
    let row := evals.foldl (fun acc e => acc ++ e.toList.toArray) #[]
    if !(← check (commits.getD r #[]) [(3 * arity, 2 ^ logFolded)] idx #[row] st) then
      return none
    folded := foldRow idx logFolded la (betas.getD r EF3.zero) evals
    logCur := logFolded
    match rest with
    | (lh, v) :: rs =>
      if lh == logFolded then
        folded := folded + EF3.powTwo la (betas.getD r EF3.zero) * v
        rest := rs
    | [] => pure ()
  if logCur != logBlowup then return none
  if !rest.isEmpty then return none
  return some folded

/-- `TwoAdicFriPcs::verify` with the opening types abstracted: the FRI proof by its fields
(`commits`, `powWitnesses`, `queries`, `finalPoly`, `queryPow`), a query by its input
openings and commit-phase steps, and the two Merkle checks. -/
def pcsVerifyWith {B S Q : Type} [Inhabited S] (opened : B → Array (Array FE))
    (checkInput : Commitment → List (Nat × Nat) → Nat → B → Prog Bool)
    (logArityOf : S → Nat) (siblingsOf : S → Array EF3)
    (checkStep : Commitment → List (Nat × Nat) → Nat → Array (Array FE) → S → Prog Bool)
    (inputOf : Q → Array B) (stepsOf : Q → Array S)
    (rounds : List RoundClaim) (commits : Array Commitment) (powWitnesses : Array FE)
    (queries : Array Q) (finalPoly : Array EF3) (queryPow : FE) : T Bool := do
  for rnd in rounds do
    for mat in rnd.mats do
      for (_, vals) in mat.points do
        observeEFs vals
  let alpha ← sampleEF
  let nRounds := commits.size
  if !queries.all (fun q => (stepsOf q).size == nRounds) then return false
  let logArities : Array Nat := match queries[0]? with
    | some q => (stepsOf q).map logArityOf
    | none => #[]
  if !logArities.all (fun a => 1 ≤ a && a ≤ maxLogArity) then return false
  if !queries.all (fun q => (stepsOf q).map logArityOf == logArities) then
    return false
  let logMax := logArities.foldl (· + ·) 0 + logBlowup
  if logMax > 32 then return false
  let expected := (rounds.flatMap fun r => r.mats.map (·.logSize + logBlowup)).foldl max 0
  if !rounds.all (·.mats.isEmpty) && logMax != expected then return false
  if powWitnesses.size != nRounds then return false
  let mut betas : Array EF3 := #[]
  for k in [0:nRounds] do
    observeCommit commits[k]!
    if !(← checkWitness commitPowBits powWitnesses[k]!) then return false
    betas := betas.push (← sampleEF)
  if finalPoly.size != finalPolyLen then return false
  observeEFs finalPoly
  if queries.size != numQueries then return false
  for a in logArities do
    observe (FE.ofNat a)
  if !(← checkWitness queryPowBits queryPow) then return false
  for q in queries do
    let index ← sampleBits logMax
    let some ro ← openInputWith opened checkInput logMax index alpha (inputOf q) rounds |
      return false
    let some folded ← verifyQueryWith logArityOf siblingsOf checkStep logMax betas commits
        (stepsOf q) index ro | return false
    -- the final polynomial is a constant: its evaluation anywhere is its coefficient
    if !(folded == finalPoly[0]!) then return false
  return true

/-! ## The non-ZK instantiation is the existing check -/

private theorem openInput_eq_with : openInput = openInputWith (·.openedValues)
    (fun c d i bo => merkleVerify c d i bo.openedValues bo.openingProof) := rfl

private theorem verifyQuery_eq_with : verifyQuery = verifyQueryWith (·.logArity) (·.siblingValues)
    (fun c d i rows st => merkleVerify c d i rows st.openingProof) := rfl

-- `pcsVerify` is `pcsVerifyWith` at the same arguments (with `openInput`, `verifyQuery`
-- replaced as above): after `simp only [pcsVerify, pcsVerifyWith, openInput_eq_with,
-- verifyQuery_eq_with]` the two sides print identically, but `rfl` does not close the goal
-- (an elaboration-level difference not pinned down); it is not asserted here.

/-! ## The hiding instantiation -/

/-- `MerkleTreeHidingMmcs::verify_batch`: one salt row of `SALT_ELEMS` elements per opened
row; then the existing `merkleVerify` on the salted rows against the salted widths. -/
def hidingMerkleVerify (commit : Commitment) (dims : List (Nat × Nat)) (index : Nat)
    (rows salts : Array (Array FE)) (path : Array Digest) : Prog Bool :=
  if salts.size != rows.size || !salts.all (·.size == saltElems) then pure false
  else merkleVerify commit (dims.map fun (w, h) => (w + saltElems, h)) index
    (rows.zipWith (· ++ ·) salts) path

/-- `TwoAdicFriPcs::verify` under the hiding MMCS (the inner check of `HidingFriPcs::verify`). -/
def zkPcsVerify (rounds : List RoundClaim) (proof : ZkFriProof) : T Bool :=
  pcsVerifyWith (·.openedValues)
    (fun c d i bo => hidingMerkleVerify c d i bo.openedValues bo.salts bo.openingProof)
    (·.logArity) (·.siblingValues)
    (fun c d i rows st => hidingMerkleVerify c d i rows st.salts st.openingProof)
    (·.inputProof) (·.commitPhaseOpenings) rounds proof.commitPhaseCommits
    proof.commitPowWitnesses proof.queryProofs proof.finalPoly proof.queryPowWitness

end Verifier.V4
