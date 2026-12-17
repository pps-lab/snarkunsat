import Verifier.V4.Proof.Ipm.DetDefs
import Verifier.V4.Proof.Zk.Ipm.Run
import Verifier.V4.Proof.Zk.Ipm.Bad

/-!
# The deterministic core of the ZK theorem: the setting and its objects (definitions only)

The ZK analogue of `V4/Proof/Ipm/DetDefs.lean`, everything the sub-lemmas of `determZk`
(`Zk/Ipm/Determ.lean`) talk about.  Reused unchanged: `Call`, `Call.Before`, `Absorbs`,
`rootIdx`, `rootOf`, the PCS object `pcsOf` and `Committed`.

* `CtxZk`: an accepting run `R` of `zkVerifyShardedProg o` against `liftPerm12 π` whose calls
  `W` are in the trace `t` (the opening's root calls among them, `R.hlogRoot`), with no
  collision and no fresh call starting a `chainBadZk` chain;
* per shard `k`: `sh`, `ch`, the challenger after `ζ` (`c`), the claims with the hidden
  openings merged (`OC`: random `0`, main `1`, quotient `2`, preprocessed `3` in shard `0`,
  permutation last), the FRI proof (`pf`, with its salt-free projection `toFri` for the
  transcript and the PCS object: the FRI transcript does not read salts), the extracted
  committed contents (`C`), the canonical decodings (`O`, `oraclesOfZk`) and the PCS object
  (`P`);
* `ShardCallsZk`, `SharedCallZk`, `RootsBeforeZk`, `SharedRootsBeforeZk`: as in the non-ZK
  core with the ZK rounds (the random and quotient roots before `ζ`, `com_F` and the main
  roots before the shared triple `(α_L, β_L, γ)`, read from samples `0`, `3`, `6`).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm OracleComp Polynomial
open Verifier.Fri Verifier.V4.Fri Soundness.Model Verifier Verifier.V4

noncomputable section

/-! ## The salt-free projection of a hiding FRI proof -/

/-- A hiding batch opening without its salts. -/
def _root_.Verifier.V4.ZkBatchOpening.toPlain (b : ZkBatchOpening) : BatchOpening :=
  ⟨b.openedValues, b.openingProof⟩

/-- A hiding commit-phase step without its salts. -/
def _root_.Verifier.V4.ZkCommitPhaseStep.toPlain (s : ZkCommitPhaseStep) : CommitPhaseStep :=
  ⟨s.logArity, s.siblingValues, s.openingProof⟩

/-- **A hiding FRI proof without its salts**: what the FRI transcript and the FRI layer's PCS object read
(`pcsVerifyWith` observes no salt). -/
def _root_.Verifier.V4.ZkFriProof.toFri (p : ZkFriProof) : FriProof :=
  { commitPhaseCommits := p.commitPhaseCommits, commitPowWitnesses := p.commitPowWitnesses,
    queryProofs := p.queryProofs.map fun q =>
      ⟨q.inputProof.map (·.toPlain), q.commitPhaseOpenings.map (·.toPlain)⟩,
    finalPoly := p.finalPoly, queryPowWitness := p.queryPowWitness }

/-! ## What the ZK transcripts absorb -/

/-- What `zkObserveBinding` absorbs. -/
def encBindingZk (s : ZkShardSpec) (pf : ZkBatchProof) (preRoot : Option Digest) : List Fp :=
  encUsize s.zkAirs.length ++
    ((List.range s.zkAirs.length).flatMap fun i =>
      encUsize pf.degreeBits[i]! ++ (encUsize (pf.degreeBits[i]! - 1) ++
        (encUsize (s.zkAirs.getD i default).mainWidth ++ encUsize zkNumChunks))) ++
    encCommit pf.mainCommit ++
    (s.publicValues.flatMap fun v => v.map FE.toF) ++
    (s.zkAirs.flatMap fun a => encUsize a.preWidth) ++
    (match preRoot with | some r => r.toList.map FE.toF | none => [])

/-- What a ZK shard's transcript absorbs before `α`. -/
def encPreAlphaZk (sh : ZkShard) (p : ZkShared) : List Fp :=
  encBindingZk sh.spec sh.proof sh.preRoot ++ encEF p.alphaL ++ encEF p.betaL ++ encEF p.gamma ++
    encCommit (sh.proof.permutationCommit.getD #[]) ++
    sh.proof.lookupTerminals.toList.flatMap encTerm

/-- What the ZK cross-shard transcript absorbs before `(α_L, β_L, γ)`. -/
def encSharedZk (shards : List ZkShard) : List Fp :=
  encUsize shardTag ++ encUsize shards.length ++
    shards.flatMap fun sh => encBindingZk sh.spec sh.proof sh.preRoot

/-! ## The setting -/

/-- **The setting of the ZK deterministic core**: the opening `o`, an accepting run `R` of the
reference ZK verifier against `liftPerm12 π` (all its calls in `W`), `W` read in the trace `t`;
the trace's edges are `π`'s, it has no collision and no fresh call starting a bad chain. -/
structure CtxZk where
  π : Equiv.Perm St12
  t : Hist 6
  o : ZkOpening
  certBytes : ByteArray
  W : List (S12 × S12)
  R : ZkAcceptRun (liftPerm12 π) W o certBytes
  ht : ∀ e ∈ t, π (inp e) = out e
  hnc : NoColl t
  hc : ¬ HitsChainBad 42 chainBadZk π t
  hW : ∀ e ∈ W, logEntry12 e ∈ t

namespace CtxZk

variable (X : CtxZk)

/-- The permutation the verifier sees. -/
def f : S12 → S12 := liftPerm12 X.π

/-- The number of shards. -/
def n : ℕ := X.R.run.shards.length

/-- Shard `k`. -/
def sh (k : ℕ) : ZkShard := X.R.run.shard k

/-- Shard `k`'s transcript challenges. -/
def ch (k : ℕ) : ZkChallenges := X.R.run.ch k

/-- The challenger state after shard `k`'s `ζ`. -/
def c (k : ℕ) : Challenger :=
  (((zkBatchTranscript (X.sh k) X.R.run.shared).run Challenger.init).eval X.f).2

/-- Shard `k`'s claims, hidden openings merged (what `zkPcsVerify` checks). -/
def OC (k : ℕ) : List RoundClaim :=
  (mergeHidden (zkOpeningClaims (X.sh k) (X.ch k).zeta) (X.sh k).proof.hiddenOpenings).getD []

/-- Shard `k`'s hiding FRI proof. -/
def pf (k : ℕ) : ZkFriProof := (X.sh k).proof.openingProof

/-- The number of commit-phase rounds of shard `k`. -/
def nR (k : ℕ) : ℕ := (X.pf k).commitPhaseCommits.size

/-- Shard `k`'s committed contents, extracted from the trace at each root's creation, salts
dropped (`committedAtZk`). -/
def C (k : ℕ) : Committed :=
  committedAtZk X.t (X.OC k) (fun a => rootOf ((X.OC k).getD a default).commit)
    (fun r => rootOf ((X.pf k).commitPhaseCommits.getD r #[]))
    (laOf (X.pf k).toFri) (heightOf (X.pf k).toFri)

/-- Shard `k`'s committed polynomials: the canonical decodings. -/
def O (k : ℕ) : Oracles :=
  oraclesOfZk (X.C k) (X.sh k).spec.withInput (X.sh k).db

/-- Shard `k`'s PCS check as the FRI layer's `Pcs`. -/
def P (k : ℕ) : Pcs K3 := pcsOf X.f (X.c k) (X.OC k) (X.pf k).toFri (X.C k)

/-- The history before the first occurrence of `x`. -/
def hist (x : St12) : Hist 6 := X.t.take (firstIdx X.t x)

/-- … `α`: the binding (with `com_F` in shard `0`), the shared triple, the permutation
root, the terminals. -/
def encA (k : ℕ) : List Fp := encPreAlphaZk (X.sh k) X.R.run.shared

/-- … `ζ`: then the quotient root and the randomization root. -/
def encZ (k : ℕ) : List Fp :=
  X.encA k ++ encCommit (X.sh k).proof.quotientCommit ++
    encCommit ((X.sh k).proof.randomCommit.getD #[])

/-- … FRI's batching challenge: then the claimed values with the hidden openings. -/
def encF (k : ℕ) : List Fp := X.encZ k ++ encClaims (X.OC k)

/-- … `β_r`: then the commit-phase roots `0, …, r`. -/
def encB (k r : ℕ) : List Fp :=
  X.encF k ++ (List.range (r + 1)).flatMap fun j => encCommit (X.pf k).commitPhaseCommits[j]!

/-- … the proof of work. -/
def encP (k : ℕ) : List Fp :=
  X.encF k ++ (List.range (X.nR k)).flatMap (fun j => encCommit (X.pf k).commitPhaseCommits[j]!) ++
    encQs (X.pf k).toFri

end CtxZk

/-- The rounds absorbed before `α`: main (`1`), preprocessed (`3`, shard `0`) and permutation
(last); the random (`0`) and quotient (`2`) roots come after `α`. -/
def BeforeAlpha (a : ℕ) : Prop := a ≠ 0 ∧ a ≠ 2

/-- **The challenge calls of ZK shard `k`.** -/
structure ShardCallsZk (X : CtxZk) (k : ℕ) where
  alpha : Call X.π X.t (X.encA k)
  zeta : Call X.π X.t (X.encZ k)
  fri : Call X.π X.t (X.encF k)
  beta : (r : ℕ) → r < X.nR k → Call X.π X.t (X.encB k r)
  pow : Call X.π X.t (X.encP k)
  zeta_after : alpha.Before zeta
  fri_after : zeta.Before fri
  beta_after : ∀ r (hr : r < X.nR k), fri.Before (beta r hr) ∧
    ∀ s (hs : s < r), (beta s (hs.trans hr)).Before (beta r hr)
  pow_after : fri.Before pow ∧ ∀ r (hr : r < X.nR k), (beta r hr).Before pow
  alpha_eq : (X.ch k).alpha.toK3 = ofCoeffs3 fun i => sampleAt X.π alpha.x (0 + i)
  zeta_eq : (X.ch k).zeta.toK3 = ofCoeffs3 fun i => sampleAt X.π zeta.x (0 + i)
  fri_eq : (pcsChallenges X.f (X.c k) (X.OC k) (X.pf k).toFri).alpha.toK3 =
    ofCoeffs3 fun i => sampleAt X.π fri.x (0 + i)
  beta_eq : ∀ r (hr : r < X.nR k),
    ((pcsChallenges X.f (X.c k) (X.OC k) (X.pf k).toFri).betas.getD r EF3.zero).toK3 =
      ofCoeffs3 fun i => sampleAt X.π (beta r hr).x (0 + i)
  pow_eq : (sampleAt X.π pow.x 0).val % 2 ^ queryPowBits = 0
  idx_eq : ∀ j < numQueries, (pcsChallenges X.f (X.c k) (X.OC k) (X.pf k).toFri).idxs.getD j 0 =
    (sampleAt X.π pow.x (j + 1)).val % 2 ^ logMaxOf (X.pf k).toFri
  absIn : ∀ a < (X.OC k).length, BeforeAlpha a →
    Absorbs X.π (rootOf ((X.OC k).getD a default).commit) alpha
  absZeta : ∀ a, a = 0 ∨ a = 2 → Absorbs X.π (rootOf ((X.OC k).getD a default).commit) zeta
  absFri : ∀ r (hr : r < X.nR k),
    Absorbs X.π (rootOf ((X.pf k).commitPhaseCommits.getD r #[])) (beta r hr)

/-- The rounds the shared triple reads: every shard's main round (`1`) and shard `0`'s
preprocessed round (`3`, root `com_F`). -/
def SharedRound (k a : ℕ) : Prop := a = 1 ∨ (k = 0 ∧ a = 3)

/-- **The call of the shared triple `(α_L, β_L, γ)`** (nine samples). -/
structure SharedCallZk (X : CtxZk) where
  call : Call X.π X.t (encSharedZk X.R.run.shards)
  eq1 : X.R.run.shared.alphaL.toK3 = ofCoeffs3 fun i => sampleAt X.π call.x (0 + i)
  eq2 : X.R.run.shared.betaL.toK3 = ofCoeffs3 fun i => sampleAt X.π call.x (3 + i)
  eq3 : X.R.run.shared.gamma.toK3 = ofCoeffs3 fun i => sampleAt X.π call.x (6 + i)
  abs : ∀ k < X.n, ∀ a, SharedRound k a →
    Absorbs X.π (rootOf ((X.OC k).getD a default).commit) call

/-- **Every root shard `k`'s rounds read is created before the round's call.** -/
structure RootsBeforeZk (X : CtxZk) (k : ℕ) (D : ShardCallsZk X k) : Prop where
  input : ∀ a < (X.OC k).length, BeforeAlpha a →
    ∃ i, rootIdx (X.hist D.alpha.x) (rootOf ((X.OC k).getD a default).commit) = some i
  zeta : ∀ a, a = 0 ∨ a = 2 →
    ∃ i, rootIdx (X.hist D.zeta.x) (rootOf ((X.OC k).getD a default).commit) = some i
  fri : ∀ r (hr : r < X.nR k),
    ∃ i, rootIdx (X.hist (D.beta r hr).x) (rootOf ((X.pf k).commitPhaseCommits.getD r #[])) =
      some i

/-- **The roots the shared triple reads are created before the shared call.** -/
def SharedRootsBeforeZk (X : CtxZk) (S : SharedCallZk X) : Prop :=
  ∀ k < X.n, ∀ a, SharedRound k a →
    ∃ i, rootIdx (X.hist S.call.x) (rootOf ((X.OC k).getD a default).commit) = some i

end

end Verifier.V4.Zk
