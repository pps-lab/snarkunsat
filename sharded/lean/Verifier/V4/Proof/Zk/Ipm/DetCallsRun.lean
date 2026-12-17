import Verifier.V4.Proof.Zk.Ipm.DetDefs
import Verifier.V4.Proof.Zk.Pcs.ExecW
import Verifier.V4.Proof.Zk.Pcs.Merge
import Verifier.V4.Proof.Zk.Pcs.Det
import Verifier.V4.Proof.BridgeLayout

/-!
# The accepting ZK run, as the call-accounting lemmas read it

Facts about the setting `CtxZk` read directly off the fields of `ZkAcceptRun`: shard `k` is a checked pair of the run
(`zkCommitsOK`, `zkShapeOK`, its preprocessed root iff T_input), shard `0` has T_input; the
transcript's calls, the cross-shard transcript's calls and the hiding PCS check's calls are in
the trace; the PCS check accepted from `X.c k` on the merged claims `X.OC k`.

(The run facts are `zkVerifyBatchProg_some` and the `CtxZkFacts` lemmas of
`Zk/Pcs/Det.lean` — `sh_mem`, `run_shard_pair`, `preRoot_eq`, `run_shard0_withInput`,
`batch_merge`, `batch_pcs_acc`; `pcs_acc` is their conjunction.)
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm OracleComp Verifier
open Verifier.V4 Verifier.V4.ZkPcs _root_.Verifier.V4.Challenger

namespace Calls

/-! ## One batch check -/

/-- The calls of a ZK batch check: first its transcript's. -/
theorem batch_log_transcript (f : S12 → S12) (sh : ZkShard) (p : ZkShared) :
    ∀ e ∈ ((zkBatchTranscript sh p).run Challenger.init).log f,
      e ∈ (zkVerifyBatchProg sh p).log f := by
  intro e he
  unfold zkVerifyBatchProg
  rw [Prog.log_bind]
  exact List.mem_append_left _ he

/-- The cross-shard challenges are the cross-shard transcript's: same calls. -/
theorem sharedChallenges_log_zk (f : S12 → S12) (shards : List ZkShard) :
    (zkSharedChallenges shards).log f = ((zkSharedTranscript shards).run Challenger.init).log f := by
  unfold zkSharedChallenges
  rw [StateT.run'_eq, map_eq_pure_bind, Prog.log_bind]
  simp

theorem sharedChallenges_eval_zk (f : S12 → S12) (shards : List ZkShard) :
    (zkSharedChallenges shards).eval f =
      (((zkSharedTranscript shards).run Challenger.init).eval f).1 := by
  unfold zkSharedChallenges
  rw [StateT.run'_eq, map_eq_pure_bind, Prog.eval_bind]
  rfl

/-! ## The setting -/

variable (X : CtxZk)

/-- Shard `0`'s preprocessed root is `com_F` (the recomputed root). -/
theorem preRoot0 (h0 : 0 < X.n) : (X.sh 0).preRoot = some X.R.root := by
  rw [CtxZkFacts.preRoot_eq X h0, CtxZkFacts.run_shard0_withInput X h0]; rfl

theorem ch_eq (k : ℕ) :
    X.ch k = (((zkBatchTranscript (X.sh k) X.R.run.shared).run Challenger.init).eval X.f).1 := rfl

theorem c_eq (k : ℕ) :
    X.c k = (((zkBatchTranscript (X.sh k) X.R.run.shared).run Challenger.init).eval X.f).2 := rfl

/-- Shard `k`'s transcript calls are in the trace. -/
theorem batchLog_inT {k : ℕ} (hk : k < X.n) :
    ∀ e ∈ ((zkBatchTranscript (X.sh k) X.R.run.shared).run Challenger.init).log X.f,
      logEntry12 e ∈ X.t :=
  fun e he => X.hW e (X.R.hlogBatch _ (CtxZkFacts.sh_mem X hk) e (batch_log_transcript _ _ _ e he))

/-- The cross-shard transcript's calls are in the trace. -/
theorem sharedLog_inT :
    ∀ e ∈ ((zkSharedTranscript X.R.run.shards).run Challenger.init).log X.f,
      logEntry12 e ∈ X.t := by
  intro e he
  rw [← sharedChallenges_log_zk] at he
  exact X.hW e (X.R.hlogShared e he)

/-- The shared triple is the cross-shard transcript's. -/
theorem shared_eq :
    X.R.run.shared = (((zkSharedTranscript X.R.run.shards).run Challenger.init).eval X.f).1 :=
  sharedChallenges_eval_zk _ _

/-- **Shard `k`'s hiding PCS check accepts from `X.c k` on `X.OC k`**, its calls in the trace;
the claims merged into `X.OC k`. -/
theorem pcs_acc {k : ℕ} (hk : k < X.n) :
    mergeHidden (zkOpeningClaims (X.sh k) (X.ch k).zeta) (X.sh k).proof.hiddenOpenings =
        some (X.OC k) ∧
      (((zkPcsVerify (X.OC k) (X.pf k)).run (X.c k)).eval X.f).1 = true ∧
      ∀ e ∈ ((zkPcsVerify (X.OC k) (X.pf k)).run (X.c k)).log X.f, logEntry12 e ∈ X.t :=
  ⟨CtxZkFacts.batch_merge X hk, (CtxZkFacts.batch_pcs_acc X hk).1,
    (CtxZkFacts.batch_pcs_acc X hk).2⟩

end Calls

end Verifier.V4.Zk
