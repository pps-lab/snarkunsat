import Verifier.V4.Proof.Pcs.Loops
import Verifier.V4.Proof.Fri.Bridge
import Verifier.V4.Proof.Fri.Budget
import Verifier.Proof.Fri.Index

/-!
# The FRI objects of a PCS check, built from the verifier's data

Everything `Fri.Pcs` (`Proof/Fri/Soundness.lean`) needs, as functions of the opening claims (`List RoundClaim`), the
FRI proof (`FriProof`), the challenges read from the transcript, and the committed contents
(`Committed`, supplied by Merkle extraction):

* `Committed`: the rows of every committed matrix — `input a b j` is row `j` (at the
  matrix's own LDE log-height) of matrix `b` of input commitment `a` (in `openingClaims`
  order: `0` main, `1` quotient chunks, `2` preprocessed, `3` permutation), and `fri r j` is
  leaf `j` of commit-phase commitment `r`.  `Committed.Agrees` says that every Merkle check
  against these commitments that passes and whose calls all lie in `W` (the run's log)
  opens exactly these rows.
* `colFun`, `readG`: the functions on the domains: a column on the coset `7·H_h` (point
  `7·ω_h^{rev(j,h)}` ↦ entry of row `j`), and a commit-phase layer on `H_n` (point
  `ω_n^{rev(idx,n)}` ↦ extension entry `idx % 2^la` of leaf `idx >>> la`).
* `termList`: the (column, point) terms of the claims, in `openInput` order; `openingsOf`:
  `Fri.Openings` (terms grouped by height); `heightsOf`: the opened heights.
* `alphaRun`, `betaLoop`, `queryStart`, `sampleIdxs`: the transcript part of `pcsVerify`,
  hence the challenges `α`, `β_r` and the query indices as functions of the run.
* `runOf`, `pcsOf`: `Fri.Run` and `Fri.Pcs`.
-/

namespace Verifier.V4.Pcs

open Verifier.Fri Verifier.V4.Fri Polynomial Finset Soundness.Model _root_.Verifier.V4.Challenger

/-! ## Points and functions on the domains -/

/-- A function on `H_n`, given by its values in bit-reversed order: `ω_n^{rev(idx,n)} ↦ val idx`
(and `0` off `H_n`). -/
noncomputable def onDom (n : ℕ) (val : ℕ → K3) (y : K3) : K3 :=
  open Classical in
  if h : ∃ idx < 2 ^ n, omegaK3 n ^ reverseBits idx n = y then val (Classical.choose h) else 0

theorem onDom_pt {n : ℕ} (hn : n ≤ 32) (val : ℕ → K3) {idx : ℕ} (hidx : idx < 2 ^ n) :
    onDom n val (omegaK3 n ^ reverseBits idx n) = val idx := by
  have hex : ∃ j < 2 ^ n, omegaK3 n ^ reverseBits j n = omegaK3 n ^ reverseBits idx n :=
    ⟨idx, hidx, rfl⟩
  rw [onDom, dite_eq_left hex]
  obtain ⟨hlt, heq⟩ := Classical.choose_spec hex
  congr 1
  exact revBits_injOn hlt hidx
    ((omegaK3_isPrimitiveRoot hn).pow_inj (revBits_lt _ _) (revBits_lt _ _) heq)

/-- Every point of `H_n` is `ω_n^{rev(idx,n)}` for some `idx < 2^n`. -/
theorem exists_idx_of_mem_dom {n : ℕ} (hn : n ≤ 32) {y : K3} (hy : y ∈ (dom n : Finset K3)) :
    ∃ idx < 2 ^ n, omegaK3 n ^ reverseBits idx n = y := by
  rw [mem_dom] at hy
  obtain ⟨m, hm, rfl⟩ := (omegaK3_isPrimitiveRoot hn).eq_pow_of_pow_eq_one hy
  refine ⟨reverseBits m n, revBits_lt _ _, ?_⟩
  rw [revBits_revBits, Nat.mod_eq_of_lt hm]

/-- A row of words, read in the base field. -/
def rowF (row : Array FE) : List Fp := row.toList.map FE.toF

theorem rowF_getD (r : Array FE) (c : ℕ) : (rowF r).getD c 0 = (r.getD c FE.zero).toF := by
  by_cases hc : c < r.size
  · rw [rowF, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem hc, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc]; rfl
  · rw [rowF, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_none (by omega), Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by omega)]
    simp [FE.toF_zero]

/-- The value of entry `c` of a row of field elements, in `K3`. -/
noncomputable def entryK (row : List Fp) (c : ℕ) : K3 := ι3 (row.getD c 0)

/-- Column `c` of a committed matrix of LDE log-height `h`, as a function on the coset `7·H_h`:
`7·ω_h^{rev(j,h)} ↦ entry c of row j`. -/
noncomputable def colFun (row : ℕ → List Fp) (h c : ℕ) (x : K3) : K3 :=
  onDom h (fun j => entryK (row j) c) ((ι3 7)⁻¹ * x)

theorem colFun_pt {h : ℕ} (hh : h ≤ 32) (row : ℕ → List Fp) (c : ℕ) {j : ℕ} (hj : j < 2 ^ h) :
    colFun row h c (ι3 7 * omegaK3 h ^ reverseBits j h) = entryK (row j) c := by
  rw [colFun, inv_mul_cancel_left₀ seven_ne_zero_K3, onDom_pt hh _ hj]

/-- The extension element stored at position `j` of a base-flattened row, in `K3`: the three
coordinates `row[3j], row[3j+1], row[3j+2]` (`c0` first, `ExtensionMmcs`). -/
noncomputable def efK (row : List Fp) (j : ℕ) : K3 := ofCoeffs3 fun i => row.getD (3 * j + i) 0

/-- A commit-phase layer of log-size `n` folded with log-arity `la`, read from the leaves
`row` of its commitment: the value at `ω_n^{rev(idx,n)}` is extension entry `idx % 2^la` of
leaf `idx >>> la`. -/
noncomputable def readG (row : ℕ → List Fp) (n la : ℕ) : K3 → K3 :=
  onDom n fun idx => efK (row (idx >>> la)) (idx % 2 ^ la)

/-! ## The committed contents -/

/-- The rows of every committed matrix (from Merkle extraction). -/
structure Committed where
  /-- `input a b j`: row `j`, at the matrix's own LDE log-height, of matrix `b` of input
  commitment `a` (`openingClaims` order: main, quotient chunks, preprocessed, permutation). -/
  input : ℕ → ℕ → ℕ → List Fp
  /-- `fri r j`: leaf `j` of commit-phase commitment `r` (a base-flattened row of `2^la_r`
  extension elements). -/
  fri : ℕ → ℕ → List Fp

/-! ## The claims -/

/-- The LDE log-height of a matrix. -/
def lhOf (mat : MatClaim) : ℕ := mat.logSize + logBlowup

/-- The tallest LDE log-height of a commitment. -/
def maxLhOf (rnd : RoundClaim) : ℕ := (rnd.mats.map (·.logSize + logBlowup)).foldl max 0

/-- The Merkle dimensions `openInput` checks a commitment with: width of the first opened
point, LDE height. -/
def dimsOf (rnd : RoundClaim) : List (ℕ × ℕ) :=
  rnd.mats.map fun mat => ((mat.points.headD default).2.size, 2 ^ (mat.logSize + logBlowup))

/-- One (column, point) term of the opening claims. -/
structure Term where
  /-- Commitment. -/
  a : ℕ
  /-- Matrix within the commitment. -/
  b : ℕ
  /-- Column. -/
  c : ℕ
  /-- LDE log-height. -/
  lh : ℕ
  /-- Opening point. -/
  z : EF3
  /-- Claimed value. -/
  v : EF3
  deriving Inhabited

/-- The terms of matrix `b` of commitment `a`: per opening point, per column. -/
def matTerms (a b : ℕ) (mat : MatClaim) : List Term :=
  mat.points.flatMap fun p =>
    (List.range p.2.size).map fun c => ⟨a, b, c, mat.logSize + logBlowup, p.1, p.2.getD c EF3.zero⟩

/-- The terms of commitment `a`. -/
def roundTerms (a : ℕ) (rnd : RoundClaim) : List Term :=
  (List.range rnd.mats.length).flatMap fun b => matTerms a b (rnd.mats.getD b default)

/-- All terms, in `openInput` order (commitment, matrix, point, column). -/
def termList (rounds : List RoundClaim) : List Term :=
  (List.range rounds.length).flatMap fun a => roundTerms a (rounds.getD a default)

/-- The terms of LDE log-height `h`, in order. -/
def termsAt (rounds : List RoundClaim) (h : ℕ) : List Term :=
  (termList rounds).filter (·.lh == h)

/-- The opened LDE log-heights. -/
def heightsOf (rounds : List RoundClaim) : Finset ℕ :=
  ((rounds.flatMap (·.mats)).map (·.logSize + logBlowup)).toFinset

/-- **The openings** (`Fri.Openings`): term `k` of height `h` is the `k`-th term of that
height; its column is read from the committed rows. -/
noncomputable def openingsOf (rounds : List RoundClaim) (C : Committed) : Openings K3 where
  m h := (termsAt rounds h).length
  col h k := colFun (C.input ((termsAt rounds h).getD k default).a
    ((termsAt rounds h).getD k default).b) h ((termsAt rounds h).getD k default).c
  z h k := ((termsAt rounds h).getD k default).z.toK3
  v h k := ((termsAt rounds h).getD k default).v.toK3

/-! ## The FRI proof -/

/-- The log-arities (those of the first query; all queries must agree). -/
def logAritiesOf (proof : FriProof) : Array ℕ :=
  match proof.queryProofs[0]? with
  | some q => q.commitPhaseOpenings.map (·.logArity)
  | none => #[]

/-- `logMax`. -/
def logMaxOf (proof : FriProof) : ℕ := (logAritiesOf proof).foldl (· + ·) 0 + logBlowup

/-- The log-arity of round `r`. -/
def laOf (proof : FriProof) (r : ℕ) : ℕ := (logAritiesOf proof).getD r 0

/-- The log-size of round `r`'s domain. -/
def heightOf (proof : FriProof) (r : ℕ) : ℕ := logMaxOf proof - ∑ t ∈ range r, laOf proof t

/-! ## The transcript -/

/-- Observing the claimed evaluations (the first loop of `pcsVerify`). -/
def obsClaims (rounds : List RoundClaim) : T PUnit := do
  for rnd in rounds do
    for mat in rnd.mats do
      for (_, vals) in mat.points do
        observeEFs vals

/-- The batching challenge `α` and the challenger state after it. -/
def alphaRun (f : S12 → S12) (c : Challenger) (rounds : List RoundClaim) : EF3 × Challenger :=
  ((do obsClaims rounds; sampleEF : T EF3).run c).eval f

/-- The commit phase: per round, observe the commitment and sample `β_r`.  (`pcsVerify` also
runs `checkWitness commitPowBits` between the two, which at `commitPowBits = 0` accepts without
a permutation call or a change of state: `betaLoop_eq` in `Pcs/Exec.lean`.) -/
def betaLoop (proof : FriProof) : T (Array EF3) :=
  forIn [:proof.commitPhaseCommits.size] (#[] : Array EF3) fun k betas => do
    observeCommit proof.commitPhaseCommits[k]!
    let b ← sampleEF
    pure (ForInStep.yield (betas.push b))

/-- The folding challenges and the challenger state after them. -/
def betaRun (f : S12 → S12) (c : Challenger) (proof : FriProof) : Array EF3 × Challenger :=
  ((betaLoop proof).run c).eval f

/-- Before the queries: observe the final polynomial and the arities, check the
proof of work. -/
def queryStart (proof : FriProof) : T Bool := do
  observeEFs proof.finalPoly
  for a in logAritiesOf proof do
    observe (FE.ofNat a)
  checkWitness queryPowBits proof.queryPowWitness

/-- The query indices: `n` successive `sampleBits L` from state `c`. -/
def sampleIdxs (f : S12 → S12) (L : ℕ) : ℕ → Challenger → List ℕ
  | 0, _ => []
  | n + 1, c => (((sampleBits L).run c).eval f).1 :: sampleIdxs f L n (((sampleBits L).run c).eval f).2

/-- The challenger state after `n` query indices. -/
def idxState (f : S12 → S12) (L : ℕ) : ℕ → Challenger → Challenger
  | 0, c => c
  | n + 1, c => idxState f L n (((sampleBits L).run c).eval f).2

/-- The challenges of one PCS check, as functions of the run: `α`, the `β`s, and the query
indices. -/
structure PcsChallenges where
  alpha : EF3
  betas : Array EF3
  idxs : List ℕ

/-- The challenges of `pcsVerify rounds proof` run from state `c` against `f`. -/
def pcsChallenges (f : S12 → S12) (c : Challenger) (rounds : List RoundClaim) (proof : FriProof) :
    PcsChallenges :=
  let a := alphaRun f c rounds
  let b := betaRun f a.2 proof
  let q := ((queryStart proof).run b.2).eval f
  ⟨a.1, b.1, sampleIdxs f (logMaxOf proof) numQueries q.2⟩

/-! ## The FRI objects -/

/-- **The commit phase** (`Fri.Run`): `logMax`, the rounds and arities, the committed layers
read from the leaves, the folding challenges, the final constant, and the batched reduced
openings. -/
noncomputable def runOf (proof : FriProof) (C : Committed) (op : Openings K3) (alpha : K3)
    (betas : Array EF3) : Fri.Run K3 where
  L := logMaxOf proof
  R := proof.commitPhaseCommits.size
  la := laOf proof
  g r := readG (C.fri r) (heightOf proof r) (laOf proof r)
  beta r := (betas.getD r EF3.zero).toK3
  final := (proof.finalPoly.getD 0 EF3.zero).toK3
  input h := op.batched (ι3 7) alpha h

/-- **The PCS check** (`Fri.Pcs`) of `pcsVerify rounds proof` run from `c` against `f`. -/
noncomputable def pcsOf (f : S12 → S12) (c : Challenger) (rounds : List RoundClaim)
    (proof : FriProof) (C : Committed) : Pcs K3 :=
  let ch := pcsChallenges f c rounds proof
  { run := runOf proof C (openingsOf rounds C) ch.alpha.toK3 ch.betas
    op := openingsOf rounds C
    shift := ι3 7
    H := heightsOf rounds
    alpha := ch.alpha.toK3 }

/-! ## Agreement with the Merkle checks -/

/-- **The committed rows are what the Merkle checks open.**  Every Merkle check against an
input commitment (with the dimensions `openInput` uses) or a commit-phase commitment (with
the width `3·2^{la_r}` and height `2^{height (r+1)}` `verifyQuery` uses) that passes against
`f` and whose calls all lie in `W` opens the rows of `C` at its index. -/
structure Committed.Agrees (C : Committed) (f : S12 → S12) (W : List (S12 × S12))
    (rounds : List RoundClaim) (proof : FriProof) : Prop where
  input : ∀ a < rounds.length, ∀ idx (rows : Array (Array FE)) path,
    (merkleVerify (rounds.getD a default).commit (dimsOf (rounds.getD a default)) idx rows
      path).eval f = true →
    (∀ e ∈ (merkleVerify (rounds.getD a default).commit (dimsOf (rounds.getD a default)) idx
      rows path).log f, e ∈ W) →
    ∀ b < rows.size, rowF (rows.getD b #[]) = C.input a b
      (idx >>> (maxLhOf (rounds.getD a default) - lhOf ((rounds.getD a default).mats.getD b default)))
  fri : ∀ r < proof.commitPhaseCommits.size, ∀ idx (row : Array FE) path,
    (merkleVerify (proof.commitPhaseCommits.getD r #[])
      [(3 * 2 ^ laOf proof r, 2 ^ heightOf proof (r + 1))] idx #[row] path).eval f = true →
    (∀ e ∈ (merkleVerify (proof.commitPhaseCommits.getD r #[])
      [(3 * 2 ^ laOf proof r, 2 ^ heightOf proof (r + 1))] idx #[row] path).log f, e ∈ W) →
    rowF row = C.fri r idx

/-- The second outcome of `Pcs.sound`: every opened height's columns are, on more than `3/4`
of the domain, evaluations of polynomials of degree `≤ 2^h/2` with the claimed values. -/
def Close (c : Pcs K3) : Prop :=
  ∀ h ∈ c.H, ∃ T ⊆ (dom h : Finset K3), 3 * 2 ^ h < 4 * T.card ∧
    (∀ y ∈ T, ∀ k < c.op.m h, c.op.z h k ≠ c.shift * y) ∧
    ∃ G : ℕ → Polynomial K3, (∀ k < c.op.m h, (G k).degree ≤ (2 ^ h / 2 : ℕ) ∧
      (G k).eval (c.op.z h k) = c.op.v h k ∧
      ∀ y ∈ T, c.op.col h k (c.shift * y) = (G k).eval (c.shift * y)) ∧
    ∀ k₁ < c.op.m h, ∀ k₂ < c.op.m h, c.op.col h k₁ = c.op.col h k₂ → G k₁ = G k₂

end Verifier.V4.Pcs
