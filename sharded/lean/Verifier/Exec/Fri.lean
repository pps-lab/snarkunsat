import Verifier.Exec.Cert
import Verifier.Exec.Challenger
import Verifier.Exec.Merkle
import Verifier.Exec.Dft

/-!
# The PCS opening check: FRI over the batched DEEP quotients

`TwoAdicFriPcs::verify` and `p3-fri verifier.rs::verify_fri` with the parameters of
`config.rs`: `log_blowup = 1`, `log_final_poly_len = 0`, `max_log_arity = 3`,
`num_queries = 256`, `commit_proof_of_work_bits = 0`, `query_proof_of_work_bits = 16`.

For each query the verifier opens every committed matrix at the queried row, forms the
reduced opening `Σ α^k (f_k(z) − f_k(x)) / (z − x)` per height, folds through the
commit-phase rounds, rolls in each height's reduced opening when the folding reaches it,
and compares with the final (constant) polynomial.

The soundness theorem does not reason about this file: that an accepting FRI transcript
binds the prover to low-degree polynomials whose values at the opening points are the
claimed ones is the proximity-soundness theorem for FRI, which is proved
separately (`Verifier/Proof/Fri/`, `Verifier/V4/Proof/`).
-/

namespace Verifier

open Challenger

def logBlowup : Nat := 1
def maxLogArity : Nat := 3
def numQueries : Nat := 256
def queryPowBits : Nat := 16
def finalPolyLen : Nat := 1

/-- A matrix to be opened: `log2` of its trace-domain size, and its claimed evaluations
`(z, values)` at each opening point. -/
structure MatClaim where
  logSize : Nat
  points : List (EF × Array EF)
  deriving Inhabited

/-- One commitment and the matrices it holds, in commit order. -/
structure RoundClaim where
  commit : Commitment
  mats : List MatClaim
  deriving Inhabited

/-- `x = 7 · ω_{lh}^{bitrev(index >> (logMax − lh), lh)}`, the queried point of a matrix of
LDE height `2^lh`. -/
def queryPoint (logMax lh index : Nat) : FE :=
  GEN * (twoAdicGen lh).pow (reverseBits (index >>> (logMax - lh)) lh).toUInt64

/-- `open_input`: check every batch opening against its commitment and return the reduced
openings keyed by log-height, tallest first. -/
def openInput (logMax index : Nat) (alpha : EF) (input : Array BatchOpening)
    (rounds : List RoundClaim) : Prog (Option (List (Nat × EF))) := do
  if input.size != rounds.length then return none
  -- reduced openings: per log-height, (α-power, accumulator)
  let mut ro : Array (Nat × EF × EF) := #[]
  for (rnd, bo) in rounds.zip input.toList do
    if bo.openedValues.size != rnd.mats.length then return none
    let mut dims : List (Nat × Nat) := []
    for mat in rnd.mats do
      match mat.points with
      | [] => return none
      | (_, vals) :: _ => dims := dims ++ [(vals.size, 2 ^ (mat.logSize + logBlowup))]
    let maxLh := (rnd.mats.map (·.logSize + logBlowup)).foldl max 0
    let reducedIndex := index >>> (logMax - maxLh)
    if !(← merkleVerify rnd.commit dims reducedIndex bo.openedValues bo.openingProof) then
      return none
    for (mat, row) in rnd.mats.zip bo.openedValues.toList do
      let lh := mat.logSize + logBlowup
      let x := queryPoint logMax lh index
      let (k, entry) := match ro.findIdx? (·.1 == lh) with
        | some k => (k, ro[k]!)
        | none => (ro.size, (lh, EF.one, EF.zero))
      let mut (_, apow, acc) := entry
      for (z, ps) in mat.points do
        if row.size != ps.size then return none
        let d := z - EF.ofBase x
        if d.isZero then return none
        let q := d.inv
        for (px, pz) in row.toList.zip ps.toList do
          acc := acc + apow * (pz - EF.ofBase px) * q
          apow := apow * alpha
      ro := if k < ro.size then ro.set! k (lh, apow, acc) else ro.push (lh, apow, acc)
  -- a reduced opening at the final height must vanish
  for (lh, _, acc) in ro do
    if lh == logBlowup && !acc.isZero then return none
  let sorted := ro.toList.mergeSort (fun a b => a.1 ≥ b.1)
  return some (sorted.map fun (lh, _, acc) => (lh, acc))

/-- Lagrange interpolation at `z` through `(xs, ys)`, `xs` a coset of the `2^logN`-th roots
of unity (`lagrange_interpolate_at`, barycentric form). -/
def lagrangeAt (xs : Array FE) (ys : Array EF) (z : EF) (logN : Nat) : EF := Id.run do
  for (x, y) in xs.toList.zip ys.toList do
    if (z - EF.ofBase x).isZero then return y
  let n := xs.size
  let cosetPower := FE.powTwo logN (xs.getD 0 FE.zero)
  let weightScale := (FE.ofNat n * cosetPower).inv
  let mut result := EF.zero
  let mut lz := EF.one
  for (x, y) in xs.toList.zip ys.toList do
    let diff := z - EF.ofBase x
    lz := lz * diff
    result := result + y * EF.ofBase (x * weightScale) * diff.inv
  return result * lz

/-- `TwoAdicFriFolding::fold_row`. -/
def foldRow (index logHeight logArity : Nat) (beta : EF) (evals : Array EF) : EF :=
  let arity := 2 ^ logArity
  let start := (twoAdicGen (logHeight + logArity)).pow (reverseBits index logHeight).toUInt64
  let g := twoAdicGen logArity
  let xs0 := (Array.range arity).map fun k => start * g.pow k.toUInt64
  let xs := (Array.range arity).map fun i => xs0.getD (reverseBits i logArity) FE.zero
  lagrangeAt xs evals beta logArity

/-- `verify_query`: walk the commit-phase rounds for one query. -/
def verifyQuery (logMax : Nat) (betas : Array EF) (commits : Array Commitment)
    (steps : Array CommitPhaseStep) (index : Nat) (ro : List (Nat × EF)) : Prog (Option EF) :=
  do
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
    let la := st.logArity
    if !(1 ≤ la && la ≤ maxLa) then return none
    let arity := 2 ^ la
    if st.siblingValues.size != arity - 1 then return none
    let pos := idx % arity
    let evals := (Array.range arity).map fun j =>
      if j == pos then folded
      else if j < pos then st.siblingValues.getD j EF.zero
      else st.siblingValues.getD (j - 1) EF.zero
    let logFolded := logCur - la
    idx := idx >>> la
    let row := evals.foldl (fun acc e => (acc.push e.c0).push e.c1) #[]
    if !(← merkleVerify (commits.getD r #[]) [(2 * arity, 2 ^ logFolded)] idx #[row]
        st.openingProof) then
      return none
    folded := foldRow idx logFolded la (betas.getD r EF.zero) evals
    logCur := logFolded
    match rest with
    | (lh, v) :: rs =>
      if lh == logFolded then
        folded := folded + EF.powTwo la (betas.getD r EF.zero) * v
        rest := rs
    | [] => pure ()
  if logCur != logBlowup then return none
  if !rest.isEmpty then return none
  return some folded

/-- `TwoAdicFriPcs::verify`: observe all claimed evaluations, then `verify_fri`. -/
def pcsVerify (rounds : List RoundClaim) (proof : FriProof) : T Bool := do
  for rnd in rounds do
    for mat in rnd.mats do
      for (_, vals) in mat.points do
        observeEFs vals
  let alpha ← sampleEF
  let nRounds := proof.commitPhaseCommits.size
  if !proof.queryProofs.all (·.commitPhaseOpenings.size == nRounds) then return false
  let logArities : Array Nat := match proof.queryProofs[0]? with
    | some q => q.commitPhaseOpenings.map (·.logArity)
    | none => #[]
  if !logArities.all (fun a => 1 ≤ a && a ≤ maxLogArity) then return false
  if !proof.queryProofs.all (fun q => q.commitPhaseOpenings.map (·.logArity) == logArities) then
    return false
  let logMax := logArities.foldl (· + ·) 0 + logBlowup
  if logMax > 32 then return false
  let expected := (rounds.flatMap fun r => r.mats.map (·.logSize + logBlowup)).foldl max 0
  if !rounds.all (·.mats.isEmpty) && logMax != expected then return false
  if proof.commitPowWitnesses.size != nRounds then return false
  let mut betas : Array EF := #[]
  for k in [0:nRounds] do
    observeCommit proof.commitPhaseCommits[k]!
    let _ ← checkWitness 0 proof.commitPowWitnesses[k]!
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
    -- the final polynomial is a constant: its evaluation anywhere is its coefficient
    if !(folded == proof.finalPoly[0]!) then return false
  return true

end Verifier
