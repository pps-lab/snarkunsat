import Verifier.V4.Proof.Zk.Pcs.Ideal
import Verifier.V4.Proof.Zk.Ipm.DetDefs

/-!
# The PCS half of the ZK deterministic core, in the setting `CtxZk`

The statements of `Zk/Ipm/DetPcs.lean`, proved here
(`pcs_sound_zkX`, `opens_oraclesOfZkX`, `inputBound_oraclesOfZkX`; `DetPcs.lean` delegates to
them):

* the accepting run's shard `k` (`X.sh k`) is one of `shardsOfZk` of the decoded pairs: its spec
  and proof are a checked pair (`zkShapeOK (lh + 1)`, `zkCommitsOK`), its preprocessed root is
  present iff `withInput` (`run_shard_pair`; it is `com_F` iff T_input, `preRoot_eq`); shard `0`
  has T_input (`run_shard0_withInput`);
* its batch check returned `some` (`R.hbatch`), so its claims merged into `X.OC k`
  (`batch_merge`) and its hiding PCS check accepted from `X.c k` with every call in the
  trace (`batch_pcs_acc`, `batch_pcs_log`; `zkVerifyBatchProg_some`);
* `X.C k` agrees with every accepted hiding Merkle check (`agrees_star_zk`);
* then `pcs_sound_zk`, `pcs_ideal_zk`, `inputBound_of_close` (`Zk/Pcs/`).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.ZkPcs

open Verifier.V4.Pcs Verifier.V4.Ipm Verifier.V4.Zk Verifier.Fri Verifier.V4.Fri
  Verifier.HashW Verifier.V4.Hash OracleComp _root_.Verifier.V4.Challenger

/-! ## One batch check -/

/-- The transcript part of a ZK batch check. -/
noncomputable def zbtRun (f : S12 → S12) (sh : ZkShard) (shared : ZkShared) :
    ZkChallenges × Challenger :=
  ((zkBatchTranscript sh shared).run Challenger.init).eval f

/-- **A ZK batch check that returns `some`**: its claims merged, and its hiding PCS check accepted
from the transcript's state, with every call among the batch check's. -/
theorem zkVerifyBatchProg_some {f : S12 → S12} {sh : ZkShard} {shared : ZkShared} {t : EF3}
    (h : (zkVerifyBatchProg sh shared).eval f = some t) :
    ∃ rounds, mergeHidden (zkOpeningClaims sh (zbtRun f sh shared).1.zeta)
        sh.proof.hiddenOpenings = some rounds ∧
      (((zkPcsVerify rounds sh.proof.openingProof).run (zbtRun f sh shared).2).eval f).1 = true ∧
      ∀ e ∈ ((zkPcsVerify rounds sh.proof.openingProof).run (zbtRun f sh shared).2).log f,
        e ∈ (zkVerifyBatchProg sh shared).log f := by
  unfold zkVerifyBatchProg at h ⊢
  rw [Prog.eval_bind] at h
  rw [Prog.log_bind]
  unfold zbtRun
  rcases hb : ((zkBatchTranscript sh shared).run Challenger.init).eval f with ⟨ch, c⟩
  rw [hb] at h
  simp only at h ⊢
  rcases hmg : mergeHidden (zkOpeningClaims sh ch.zeta) sh.proof.hiddenOpenings with _ | rounds
  · rw [hmg] at h; simp at h
  rw [hmg] at h
  simp only [Prog.eval_bind, Prog.log_bind, StateT.run'_eq] at h ⊢
  have hmap : ∀ (P : Prog (Bool × Challenger)), Prog.eval f ((fun x => x.1) <$> P) = (P.eval f).1 :=
    fun P => by rw [map_eq_pure_bind, Prog.eval_bind]; rfl
  have hmapl : ∀ (P : Prog (Bool × Challenger)), Prog.log f ((fun x => x.1) <$> P) = P.log f :=
    fun P => by rw [map_eq_pure_bind, Prog.log_bind]; simp
  rw [hmap] at h
  refine ⟨rounds, rfl, ?_, fun e he => List.mem_append_right _ (List.mem_append_left _ ?_)⟩
  · split_ifs at h with hc
    · simp only [Bool.and_eq_true] at hc; exact hc.1
    · exact absurd h (by simp)
  · rw [hmapl]; exact he

/-! ## The shards of an accepting run -/

namespace CtxZkFacts

variable (X : CtxZk)

theorem sh_mem {k : ℕ} (hk : k < X.n) : X.sh k ∈ X.R.shards := getD_mem' hk

/-- **Shard `k` is a checked pair, with its preprocessed root iff it has T_input.** -/
theorem run_shard_pair {k : ℕ} (hk : k < X.n) :
    zkShapeOK (X.o.logHeight + 1) (X.sh k).spec (X.sh k).proof = true ∧
      zkCommitsOK (X.sh k).proof = true ∧
      (X.sh k).preRoot.isSome = (X.sh k).spec.withInput := by
  have hm := sh_mem X hk
  simp only [ZkAcceptRun.shards, shardsOfZk, List.mem_map] at hm
  obtain ⟨p, hp, hpe⟩ := hm
  rw [← hpe]
  refine ⟨X.R.hshape p hp, X.R.hcommits p hp, ?_⟩
  simp only
  split_ifs <;> simp_all

/-- Shard `k`'s preprocessed root: `com_F` iff it has T_input. -/
theorem preRoot_eq {k : ℕ} (hk : k < X.n) :
    (X.sh k).preRoot = if (X.sh k).spec.withInput then some X.R.root else none := by
  have hm := sh_mem X hk
  simp only [ZkAcceptRun.shards, shardsOfZk, List.mem_map] at hm
  obtain ⟨p, -, hp⟩ := hm
  rw [← hp]

/-- Shard `0` has T_input. -/
theorem run_shard0_withInput (h0 : 0 < X.n) : (X.sh 0).spec.withInput = true :=
  ((ZkShardedRun.layout X.R.checks.specs).2.1 0 h0).2.2.2 rfl

theorem batch_some {k : ℕ} (hk : k < X.n) :
    ∃ t, (zkVerifyBatchProg (X.sh k) X.R.run.shared).eval X.f = some t :=
  X.R.hbatch _ (sh_mem X hk)

/-- Shard `k`'s claims merge into `X.OC k`. -/
theorem batch_merge {k : ℕ} (hk : k < X.n) :
    mergeHidden (zkOpeningClaims (X.sh k) (X.ch k).zeta) (X.sh k).proof.hiddenOpenings =
      some (X.OC k) := by
  obtain ⟨t, ht⟩ := batch_some X hk
  obtain ⟨rounds, hm, -⟩ := zkVerifyBatchProg_some ht
  change mergeHidden (zkOpeningClaims (X.sh k) (X.ch k).zeta) _ = some rounds at hm
  unfold CtxZk.OC; rw [hm]; rfl

/-- Shard `k`'s hiding PCS check accepts from `X.c k`. -/
theorem batch_pcs_acc {k : ℕ} (hk : k < X.n) :
    (((zkPcsVerify (X.OC k) (X.pf k)).run (X.c k)).eval X.f).1 = true ∧
      ∀ e ∈ zkPcsLog X.f (X.c k) (X.OC k) (X.pf k), logEntry12 e ∈ X.t := by
  obtain ⟨t, ht⟩ := batch_some X hk
  obtain ⟨rounds, hm, hacc, hlog⟩ := zkVerifyBatchProg_some ht
  have hOC : X.OC k = rounds := by
    change mergeHidden (zkOpeningClaims (X.sh k) (X.ch k).zeta) _ = some rounds at hm
    unfold CtxZk.OC; rw [hm]; rfl
  rw [hOC]
  exact ⟨hacc, fun e he => X.hW e (X.R.hlogBatch _ (sh_mem X hk) e (hlog e he))⟩

/-- **Shard `k`'s extracted contents agree with its hiding PCS run.** -/
theorem agrees {k : ℕ} (hk : k < X.n) :
    (X.C k).AgreesZk X.f (zkPcsLog X.f (X.c k) (X.OC k) (X.pf k)) (X.OC k) (X.pf k) :=
  agrees_star_zk X.ht X.hnc (run_shard_pair X hk).2.1 (batch_merge X hk) _
    (batch_pcs_acc X hk).2

end CtxZkFacts

open CtxZkFacts in
/-- **The hiding PCS is sound** (far or close): `pcs_sound_zk` (`Zk/Ipm/DetPcs.lean`). -/
theorem pcs_sound_zkX (X : CtxZk) {k : ℕ} (hk : k < X.n) (hg : (X.P k).Good) :
    4 * ((X.P k).passIdx omegaK3).card ≤ 3 * 2 ^ (X.P k).run.L ∨ Close (X.P k) :=
  pcs_sound_zk (run_shard_pair X hk).1 (batch_merge X hk) (batch_pcs_acc X hk).1 (X.C k)
    (agrees X hk) hg

open CtxZkFacts in
/-- **The canonical decodings open to the claimed values**: `opens_oraclesOfZk`. -/
theorem opens_oraclesOfZkX (X : CtxZk) {k : ℕ} (hk : k < X.n) (hclose : Close (X.P k)) :
    ZkOpens (X.sh k) (X.ch k).zeta (X.O k) :=
  (pcs_ideal_zk (run_shard_pair X hk).1 (run_shard_pair X hk).2.2 (batch_merge X hk) X.f (X.c k)
    (X.C k) hclose).2

open CtxZkFacts in
/-- **T_input's decodings are the opening's skeleton**: `inputBound_oraclesOfZk`. -/
theorem inputBound_oraclesOfZkX (X : CtxZk) (h0 : 0 < X.n) (hclose : Close (X.P 0))
    (hrows : ∀ m < 2 ^ (X.o.logHeight + 2), (X.C 0).input 3 0 m = Pcs.rowF (X.o.lde.getD m #[])) :
    InputBound X.o (X.O 0) := by
  have hlh : X.o.logHeight + 1 < 32 := by
    have := X.R.hlh.2; unfold zkMaxLogHeight at this; omega
  exact inputBound_of_close (run_shard_pair X h0).1 (run_shard_pair X h0).2.2
    (run_shard0_withInput X h0) (batch_merge X h0) X.f (X.c 0) (X.C 0) hclose hlh hrows

end Verifier.V4.ZkPcs
