import Verifier.V4.Proof.Ipm.RoundData
import Verifier.V4.Proof.Ipm.RootHonest

/-!
# The deterministic core: the setting and its objects (definitions)

Everything the sub-lemmas of `determV4` (`Ipm/Det*.lean`) talk about:

* `Ctx`: an accepting run `R` of `verifyShardedProg` against `liftPerm12 π` whose calls `W` are
  in the trace `t`, with no collision and no bad chain on `t`;
* per shard `k`: the shard `X.sh k`, its transcript challenges `X.ch k`, the challenger state
  after `ζ` (`X.c k`), its claims `X.OC k`, its FRI proof `X.pf k`, the committed contents
  extracted from the trace (`X.C k`, `cStar`), the canonical decodings (`X.O k`) — the
  polynomials the round bad sets are about — and the PCS object (`X.P k`);
* `Call`: a challenge call `x` ending a duplex chain whose calls are in the trace, with the
  elements it absorbed (`A`); `Call.Before`: an earlier call of the same chain;
* `ShardCalls X k`: every challenge call of shard `k` (`α`, `ζ`, FRI's `α`, each `β_r`, the
  proof of work), where each challenge is read, and where every root is absorbed;
  `SharedCall X`: the call of the shared LogUp pair;
* `RootsBefore`, `SharedRootsBefore`: every root a round reads is created (`rootIdx`) in the
  history before the round's call.

Proved here (small): the order of calls (`Call.Before.lt`), prefixes of histories, the
canonical decodings are of low degree (`lowDegree_oraclesOf`), and the per-shard facts of the
accepting run (`Ctx.shape`, `Ctx.commits`, `Ctx.pcs_acc`, `Ctx.pcsLog_inT`, `Ctx.batchLog_inT`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Polynomial
open Verifier.Fri Verifier.V4.Fri Soundness.Model

noncomputable section

/-! ## The setting -/

/-- **The setting of the deterministic core**: an accepting run `R` of the sharded verifier
against `liftPerm12 π` (all its calls in `W`), `W` read in the trace `t`; the trace's edges are
`π`'s, it has no collision and no fresh call starting a bad chain. -/
structure Ctx where
  π : Equiv.Perm St12
  t : Hist 6
  cnfText : String
  certBytes : ByteArray
  W : List (S12 × S12)
  R : AcceptRun (liftPerm12 π) W cnfText certBytes
  ht : ∀ e ∈ t, π (inp e) = out e
  hnc : NoColl t
  hc : ¬ HitsChainBad 42 chainBadV4 π t
  hW : ∀ e ∈ W, logEntry12 e ∈ t

namespace Ctx

variable (X : Ctx)

/-- The permutation the verifier sees. -/
def f : S12 → S12 := liftPerm12 X.π

/-- The number of shards. -/
def n : ℕ := X.R.run.shards.length

/-- Shard `k`. -/
def sh (k : ℕ) : Shard := X.R.run.shard k

/-- Shard `k`'s transcript challenges (`α_L, β_L, α, ζ`). -/
def ch (k : ℕ) : Challenges := X.R.run.ch k

/-- The challenger state after shard `k`'s `ζ` (where its PCS check starts). -/
def c (k : ℕ) : Challenger := (btRun (liftPerm12 X.π) (X.sh k) X.R.shared).2

/-- Shard `k`'s opening claims. -/
def OC (k : ℕ) : List RoundClaim := openingClaims (X.sh k) (X.ch k).zeta

/-- Shard `k`'s FRI proof. -/
def pf (k : ℕ) : FriProof := (X.sh k).proof.openingProof

/-- The number of commit-phase rounds of shard `k`. -/
def nR (k : ℕ) : ℕ := (X.pf k).commitPhaseCommits.size

/-- Shard `k`'s committed contents, extracted from the trace at each root's creation. -/
noncomputable def C (k : ℕ) : Committed := cStar X.t (X.sh k) (X.ch k).zeta

/-- Shard `k`'s committed polynomials: the canonical decodings of its committed columns. -/
noncomputable def O (k : ℕ) : Oracles :=
  oraclesOf (X.C k) (X.sh k).spec.withInput (X.sh k).shape.db

/-- Shard `k`'s PCS check as a `Fri.Pcs`. -/
noncomputable def P (k : ℕ) : Pcs K3 :=
  pcsOf (liftPerm12 X.π) (X.c k) (X.OC k) (X.pf k) (X.C k)

/-- The history before the first occurrence of `x`. -/
def hist (x : St12) : Hist 6 := X.t.take (firstIdx X.t x)

/-! ### What each challenge call of shard `k` has absorbed -/

/-- … `α`: the binding, the shared pair, the permutation root, the terminals. -/
def encA (k : ℕ) : List Fp := encPreAlpha (X.sh k) X.R.shared

/-- … `ζ`: then the quotient root. -/
def encZ (k : ℕ) : List Fp := X.encA k ++ encCommit (X.sh k).proof.quotientCommit

/-- … FRI's batching challenge: then the claimed values. -/
def encF (k : ℕ) : List Fp := X.encZ k ++ encClaims (X.OC k)

/-- … the folding challenge `β_r`: then the commit-phase roots `0, …, r`. -/
def encB (k r : ℕ) : List Fp :=
  X.encF k ++ (List.range (r + 1)).flatMap fun j => encCommit (X.pf k).commitPhaseCommits[j]!

/-- … the proof of work: then every commit-phase root, the final polynomial, the arities, the
witness. -/
def encP (k : ℕ) : List Fp :=
  X.encF k ++ (List.range (X.nR k)).flatMap (fun j => encCommit (X.pf k).commitPhaseCommits[j]!) ++
    encQs (X.pf k)

end Ctx

/-! ## Calls -/

/-- **A challenge call**: `x` ends the duplex chain `xs ++ [x]` (all its calls in `t`), which
absorbed the blocks `bs`, `A` in all; the last block is nonempty. -/
structure Call (π : Equiv.Perm St12) (t : Hist 6) (A : List Fp) where
  x : St12
  xs : List St12
  bs : List (List Fp)
  chain : DChain π xs x bs
  inT : ∀ y ∈ xs ++ [x], y ∈ t.map inp
  flat : bs.flatten = A
  last : ∃ B0 b, bs = B0 ++ [b] ∧ b ≠ []

/-- `c₁` is an earlier call of `c₂`'s chain. -/
def Call.Before {π : Equiv.Perm St12} {t : Hist 6} {A₁ A₂ : List Fp} (c₁ : Call π t A₁)
    (c₂ : Call π t A₂) : Prop :=
  c₁.xs ++ [c₁.x] <+: c₂.xs

/-- The root `root` is absorbed by a call of the chain ending at `c`. -/
def Absorbs {t : Hist 6} {A : List Fp} (π : Equiv.Perm St12) (root : Blk 6) (c : Call π t A) :
    Prop :=
  ∃ x' ys bs', DChain π ys x' bs' ∧ DigestIn root bs' ∧ ys ++ [x'] <+: c.xs ++ [c.x]

/-- **The challenge calls of shard `k`** (with its claims, its FRI proof). -/
structure ShardCalls (X : Ctx) (k : ℕ) where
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
  fri_eq : (pcsChallenges X.f (X.c k) (X.OC k) (X.pf k)).alpha.toK3 =
    ofCoeffs3 fun i => sampleAt X.π fri.x (0 + i)
  beta_eq : ∀ r (hr : r < X.nR k),
    ((pcsChallenges X.f (X.c k) (X.OC k) (X.pf k)).betas.getD r EF3.zero).toK3 =
      ofCoeffs3 fun i => sampleAt X.π (beta r hr).x (0 + i)
  pow_eq : (sampleAt X.π pow.x 0).val % 2 ^ queryPowBits = 0
  idx_eq : ∀ j < numQueries, (pcsChallenges X.f (X.c k) (X.OC k) (X.pf k)).idxs.getD j 0 =
    (sampleAt X.π pow.x (j + 1)).val % 2 ^ logMaxOf (X.pf k)
  absIn : ∀ a < 4, a ≠ 1 → Absorbs X.π (rootOf ((X.OC k).getD a default).commit) alpha
  absQuot : Absorbs X.π (rootOf ((X.OC k).getD 1 default).commit) zeta
  absFri : ∀ r (hr : r < X.nR k),
    Absorbs X.π (rootOf ((X.pf k).commitPhaseCommits.getD r #[])) (beta r hr)

/-- **The call of the shared LogUp pair** (the cross-shard transcript). -/
structure SharedCall (X : Ctx) where
  call : Call X.π X.t (encShared X.R.run.shards)
  eq1 : X.R.run.shared.1.toK3 = ofCoeffs3 fun i => sampleAt X.π call.x (0 + i)
  eq2 : X.R.run.shared.2.toK3 = ofCoeffs3 fun i => sampleAt X.π call.x (3 + i)
  abs : ∀ k < X.n, ∀ a, (a = 0 ∨ a = 2) →
    Absorbs X.π (rootOf ((X.OC k).getD a default).commit) call

/-- **Every root shard `k`'s rounds read is created before the round's call**: the main,
preprocessed and permutation roots before `α`, the quotient root before `ζ`, the commit-phase
root `r` before `β_r`. -/
structure RootsBefore (X : Ctx) (k : ℕ) (D : ShardCalls X k) : Prop where
  input : ∀ a < 4, a ≠ 1 →
    ∃ i, rootIdx (X.hist D.alpha.x) (rootOf ((X.OC k).getD a default).commit) = some i
  quot : ∃ i, rootIdx (X.hist D.zeta.x) (rootOf ((X.OC k).getD 1 default).commit) = some i
  fri : ∀ r (hr : r < X.nR k),
    ∃ i, rootIdx (X.hist (D.beta r hr).x) (rootOf ((X.pf k).commitPhaseCommits.getD r #[])) =
      some i

/-- **Every shard's main and preprocessed roots are created before the shared call.** -/
def SharedRootsBefore (X : Ctx) (S : SharedCall X) : Prop :=
  ∀ k < X.n, ∀ a, (a = 0 ∨ a = 2) →
    ∃ i, rootIdx (X.hist S.call.x) (rootOf ((X.OC k).getD a default).commit) = some i

/-! ## Small facts -/

theorem Call.Before.trans {π : Equiv.Perm St12} {t : Hist 6} {A₁ A₂ A₃ : List Fp}
    {c₁ : Call π t A₁} {c₂ : Call π t A₂} {c₃ : Call π t A₃} (h₁ : c₁.Before c₂)
    (h₂ : c₂.Before c₃) : c₁.Before c₃ :=
  List.IsPrefix.trans (h₁ : c₁.xs ++ [c₁.x] <+: c₂.xs)
    (List.IsPrefix.trans (List.prefix_append c₂.xs [c₂.x]) h₂)

namespace Ctx

variable (X : Ctx)

theorem hist_prefix (x : St12) : X.hist x <+: X.t := List.take_prefix _ _

theorem hist_mono {x y : St12} (h : firstIdx X.t x ≤ firstIdx X.t y) : X.hist x <+: X.hist y :=
  List.take_prefix_take_left h

/-- An earlier call of a chain first occurs earlier. -/
theorem before_lt {A₁ A₂ : List Fp} {c₁ : Call X.π X.t A₁} {c₂ : Call X.π X.t A₂}
    (h : c₁.Before c₂) : firstIdx X.t c₁.x < firstIdx X.t c₂.x := by
  have hmem : c₁.x ∈ c₂.xs := h.subset (List.mem_append_right _ (List.mem_singleton_self _))
  exact (duplex_timing X.ht X.hnc c₂.chain c₂.inT).2.2.2.1 _ hmem

/-- A root created before an earlier call is created before a later one. -/
theorem rootIdx_mono {x y : St12} (h : firstIdx X.t x ≤ firstIdx X.t y) {root : Blk 6}
    (hr : ∃ i, rootIdx (X.hist x) root = some i) : ∃ i, rootIdx (X.hist y) root = some i := by
  obtain ⟨i, hi⟩ := hr
  exact ⟨i, rootIdx_prefix (X.hist_mono h) hi⟩

theorem sh_mem {k : ℕ} (hk : k < X.n) : X.sh k ∈ X.R.shards := getD_mem' hk

theorem shape {k : ℕ} (hk : k < X.n) : shapeOK X.R.run.cnf (X.sh k).spec (X.sh k).proof = true :=
  X.R.checks.shape _ (X.sh_mem hk)

theorem commits {k : ℕ} (hk : k < X.n) : commitsOK (X.sh k).proof = true :=
  X.R.checks.commits _ (X.sh_mem hk)

theorem run_n : X.R.run.shards.length = X.n := rfl

theorem run_shard (k : ℕ) : X.R.run.shard k = X.sh k := rfl

theorem run_ch (k : ℕ) : X.R.run.ch k = X.ch k := rfl

theorem ch_eq (k : ℕ) : X.ch k = (btRun (liftPerm12 X.π) (X.sh k) X.R.shared).1 := rfl

/-- Shard `k`'s PCS check accepts. -/
theorem pcs_acc {k : ℕ} (hk : k < X.n) :
    (((pcsVerify (X.OC k) (X.pf k)).run (X.c k)).eval (liftPerm12 X.π)).1 = true := by
  obtain ⟨t, ht⟩ := X.R.batch_some (X.sh_mem hk)
  exact (verifyBatchProg_some ht).1

end Ctx

/-- The calls of a batch check: its transcript's, then its PCS check's. -/
theorem verifyBatchProg_log (f : S12 → S12) (sh : Shard) (p : EF3 × EF3) :
    (∀ e ∈ ((batchTranscript sh (some p)).run Challenger.init).log f,
      e ∈ (verifyBatchProg sh (some p)).log f) ∧
    ∀ e ∈ pcsLog f (btRun f sh p).2 (openingClaims sh (btRun f sh p).1.zeta) sh.proof.openingProof,
      e ∈ (verifyBatchProg sh (some p)).log f := by
  unfold verifyBatchProg pcsLog
  rw [Prog.log_bind]
  unfold btRun
  rcases hb : ((batchTranscript sh (some p)).run Challenger.init).eval f with ⟨ch, c⟩
  refine ⟨fun e he => List.mem_append_left _ he, fun e he => List.mem_append_right _ ?_⟩
  simp only [Prog.log_bind, StateT.run'_eq]
  refine List.mem_append_left _ ?_
  rw [map_eq_pure_bind, Prog.log_bind]
  exact List.mem_append_left _ he

namespace Ctx

variable (X : Ctx)

/-- Shard `k`'s PCS calls are in the trace. -/
theorem pcsLog_inT {k : ℕ} (hk : k < X.n) :
    ∀ e ∈ pcsLog (liftPerm12 X.π) (X.c k) (X.OC k) (X.pf k), logEntry12 e ∈ X.t :=
  fun e he => X.hW e (X.R.hlogBatch _ (X.sh_mem hk) e ((verifyBatchProg_log _ _ _).2 e he))

/-- Shard `k`'s transcript calls are in the trace. -/
theorem batchLog_inT {k : ℕ} (hk : k < X.n) :
    ∀ e ∈ ((batchTranscript (X.sh k) (some X.R.shared)).run Challenger.init).log (liftPerm12 X.π),
      logEntry12 e ∈ X.t :=
  fun e he => X.hW e (X.R.hlogBatch _ (X.sh_mem hk) e ((verifyBatchProg_log _ _ _).1 e he))

/-- The cross-shard transcript's calls are in the trace. -/
theorem sharedLog_inT :
    ∀ e ∈ ((sharedTranscript X.R.run.shards).run Challenger.init).log (liftPerm12 X.π),
      logEntry12 e ∈ X.t := by
  intro e he
  rw [← sharedChallenges_log] at he
  exact X.hW e (X.R.hlogShared e he)

end Ctx

/-! ## The canonical decodings are of low degree -/

theorem decCol_natDegree (g : K3 → K3) (h : ℕ) : (decCol g h).natDegree ≤ 2 ^ (h - 1) := by
  unfold decCol
  split_ifs with hx
  · exact hx.choose_spec.1
  · simp

theorem lowDegree_oraclesOf (C : Committed) (w : Bool) (db : ℕ → ℕ) (m : ℕ) :
    LowDegree m db (oraclesOf C w db) where
  main i _ c := by
    have := decCol_natDegree (colFun (C.input 0 i) (db i + 1) c) (db i + 1)
    show (decCol _ _).natDegree ≤ _
    simpa using this
  pre i _ c := by
    have := decCol_natDegree (colFun (C.input 2 (prePosW w i)) (db i + 1) c) (db i + 1)
    show (decCol _ _).natDegree ≤ _
    simpa using this
  perm i _ c := by
    have := decCol_natDegree (colFun (C.input 3 i) (db i + 1) c) (db i + 1)
    show (decCol _ _).natDegree ≤ _
    simpa using this
  quot i _ ch c := by
    have := decCol_natDegree (colFun (C.input 1 (qIdx w i ch)) (db i + 1) c) (db i + 1)
    show (decCol _ _).natDegree ≤ _
    simpa using this

end

end Verifier.V4.Ipm
