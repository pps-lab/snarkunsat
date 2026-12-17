import Verifier.V4.Proof.Pcs.Loops
import Verifier.V4.Exec.ZkVerify

/-!
# Reading an accepting run of the ZK verifier: loops, batch checks, transcripts

Helpers for `zk_accept_run` and `ZkAcceptRun.checks` (`Zk/Ipm/Run.lean`), copies of the
non-ZK `loop_spec`, `loop_fst` (`V4/Proof/Ipm/Run.lean`), `verifyBatchProg_some`,
`btRun_shared` (`V4/Proof/Ipm/RunFacts.lean`) for `ZkShard`, `zkVerifyBatchProg` and
`zkBatchTranscript`.
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier Verifier.V4 Verifier.V4.Pcs

/-- The shard loop (any shard type): every iteration either adds the shard's terminal sum or
stops with `some false`. -/
theorem loop_spec_gen {α : Type} (f : S12 → S12) (P : α → Prog (Option EF3))
    (B : α → Option Bool × EF3 → Prog (ForInStep (Option Bool × EF3)))
    (hBe : ∀ sh s, (B sh s).eval f = match (P sh).eval f with
      | some t => ForInStep.yield (none, s.2 + t)
      | none => ForInStep.done (some false, s.2))
    (hBl : ∀ sh s, (B sh s).log f = (P sh).log f)
    (shards : List α) (W : List (S12 × S12))
    (hW : ∀ e ∈ (forIn shards ((none : Option Bool), EF3.zero) B).log f, e ∈ W)
    (hnone : ((forIn shards ((none : Option Bool), EF3.zero) B).eval f).1 = none) :
    (∀ sh ∈ shards, (∃ t, (P sh).eval f = some t) ∧ ∀ e ∈ (P sh).log f, e ∈ W) ∧
      ((forIn shards ((none : Option Bool), EF3.zero) B).eval f).2 =
        EF3.sum (shards.map fun sh => ((P sh).eval f).getD EF3.zero) := by
  have key := forIn_inv f shards ((none : Option Bool), EF3.zero) B W hW
    (fun i b => b.1 = none ∧ b.2 = EF3.sum ((shards.take i).map fun sh =>
      ((P sh).eval f).getD EF3.zero) ∧ ∀ j < i, ∀ (hj : j < shards.length),
        (∃ t, (P shards[j]).eval f = some t) ∧ ∀ e ∈ (P shards[j]).log f, e ∈ W)
    (fun b => b.1 = some false)
    ⟨rfl, by simp [EF3.sum], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun i hi b hb hl => by
      obtain ⟨hb1, hb2, hb3⟩ := hb
      rw [hBl] at hl
      rw [hBe]
      cases hP : (P shards[i]).eval f with
      | none => exact Or.inr ⟨_, rfl, rfl⟩
      | some t =>
        refine Or.inl ⟨_, rfl, rfl, ?_, fun j hj hjl => ?_⟩
        · rw [hb2, List.take_add_one, List.map_append, EF3.sum, EF3.sum, List.foldl_append,
            List.getElem?_eq_getElem hi]
          simp [hP]
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hb3 j hj hjl
          · exact ⟨⟨t, hP⟩, hl⟩)
  rcases key with ⟨h1, h2, h3⟩ | hq
  · refine ⟨fun sh hsh => ?_, by rw [h2, List.take_length]⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsh
    exact h3 j hj hj
  · rw [hnone] at hq; cases hq

/-- The shard loop stops only with `some false`. -/
theorem loop_fst_gen {α : Type} (f : S12 → S12) (P : α → Prog (Option EF3))
    (B : α → Option Bool × EF3 → Prog (ForInStep (Option Bool × EF3)))
    (hBe : ∀ sh s, (B sh s).eval f = match (P sh).eval f with
      | some t => ForInStep.yield (none, s.2 + t)
      | none => ForInStep.done (some false, s.2))
    (shards : List α) :
    ((forIn shards ((none : Option Bool), EF3.zero) B).eval f).1 = none ∨
      ((forIn shards ((none : Option Bool), EF3.zero) B).eval f).1 = some false := by
  have key := forIn_inv f shards ((none : Option Bool), EF3.zero) B _ (fun _ h => h)
    (fun _ b => b.1 = none) (fun b => b.1 = some false) rfl
    (fun i _ b hb _ => by
      rw [hBe]
      cases (P shards[i]).eval f with
      | none => exact Or.inr ⟨_, rfl, rfl⟩
      | some t => exact Or.inl ⟨_, rfl, rfl⟩)
  exact key

/-- After the root: the shared triple, then the shard loop. -/
theorem tail_spec_zk (f : S12 → S12) (W : List (S12 × S12)) (shards : List ZkShard)
    (B : ZkShared → ZkShard → Option Bool × EF3 → Prog (ForInStep (Option Bool × EF3)))
    (hBe : ∀ p sh s, (B p sh s).eval f = match (zkVerifyBatchProg sh p).eval f with
      | some t => ForInStep.yield (none, s.2 + t)
      | none => ForInStep.done (some false, s.2))
    (hBl : ∀ p sh s, (B p sh s).log f = (zkVerifyBatchProg sh p).log f)
    (M : Option Bool × EF3 → Prog Bool)
    (hM : ∀ s, (M s).eval f = match s.1 with | some r => r | none => s.2.isZero)
    (h : (zkSharedChallenges shards >>= fun shared =>
      forIn shards ((none : Option Bool), EF3.zero) (B shared) >>= M).eval f = true)
    (hW : ∀ e ∈ (zkSharedChallenges shards >>= fun shared =>
      forIn shards ((none : Option Bool), EF3.zero) (B shared) >>= M).log f, e ∈ W) :
    (∀ e ∈ (zkSharedChallenges shards).log f, e ∈ W) ∧
    (∀ sh ∈ shards, (∃ t, (zkVerifyBatchProg sh ((zkSharedChallenges shards).eval f)).eval f
        = some t) ∧
      ∀ e ∈ (zkVerifyBatchProg sh ((zkSharedChallenges shards).eval f)).log f, e ∈ W) ∧
    (EF3.sum (shards.map fun sh =>
      ((zkVerifyBatchProg sh ((zkSharedChallenges shards).eval f)).eval f).getD
        EF3.zero)).isZero = true := by
  rw [Prog.eval_bind, Prog.eval_bind, hM] at h
  rw [Prog.log_bind, Prog.log_bind] at hW
  set p := (zkSharedChallenges shards).eval f
  have hW1 : ∀ e ∈ (zkSharedChallenges shards).log f, e ∈ W := fun e he =>
    hW e (List.mem_append_left _ he)
  have hW2 : ∀ e ∈ (forIn shards ((none : Option Bool), EF3.zero) (B p)).log f, e ∈ W :=
    fun e he => hW e (List.mem_append_right _ (List.mem_append_left _ he))
  rcases loop_fst_gen f (fun sh => zkVerifyBatchProg sh p) (B p) (hBe p) shards with h1 | h1
  · rw [h1] at h
    obtain ⟨h2, h3⟩ := loop_spec_gen f (fun sh => zkVerifyBatchProg sh p) (B p) (hBe p)
      (hBl p) shards W hW2 h1
    exact ⟨hW1, h2, by rw [← h3]; exact h⟩
  · rw [h1] at h
    exact absurd h Bool.false_ne_true

/-- The transcript part of a ZK batch check. -/
noncomputable def btRunZk (f : S12 → S12) (sh : ZkShard) (p : ZkShared) :
    ZkChallenges × Challenger :=
  ((zkBatchTranscript sh p).run Challenger.init).eval f

/-- **What an accepting ZK batch check gives**: the hiding PCS check of the merged claims
accepted, every instance passed the out-of-domain check, and it returned its terminal sum. -/
theorem zkVerifyBatchProg_some_run {f : S12 → S12} {sh : ZkShard} {p : ZkShared} {t : EF3}
    (h : (zkVerifyBatchProg sh p).eval f = some t) :
    ∃ rounds, mergeHidden (zkOpeningClaims sh (btRunZk f sh p).1.zeta)
        sh.proof.hiddenOpenings = some rounds ∧
      (((zkPcsVerify rounds sh.proof.openingProof).run (btRunZk f sh p).2).eval f).1 = true ∧
      (∀ i < sh.spec.zkAirs.length, zkOodOK sh (btRunZk f sh p).1 i = true) ∧
      t = zkTerminalSum sh.proof := by
  unfold zkVerifyBatchProg at h
  rw [Prog.eval_bind] at h
  unfold btRunZk
  rcases hb : ((zkBatchTranscript sh p).run Challenger.init).eval f with ⟨ch, c⟩
  rw [hb] at h
  simp only at h ⊢
  rcases hm : mergeHidden (zkOpeningClaims sh ch.zeta) sh.proof.hiddenOpenings with _ | rounds
  · rw [hm] at h; exact absurd h (by simp [Prog.eval])
  rw [hm] at h
  simp only [Prog.eval_bind, StateT.run'_eq] at h
  have hmap : Prog.eval f ((fun x => x.1) <$> StateT.run (zkPcsVerify rounds
      sh.proof.openingProof) c) = (Prog.eval f (StateT.run (zkPcsVerify rounds
      sh.proof.openingProof) c)).1 := by
    rw [map_eq_pure_bind, Prog.eval_bind]; rfl
  rw [hmap] at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    exact ⟨rounds, rfl, hc.1, fun i hi => hc.2 i hi, (Option.some.inj h).symm⟩
  · exact absurd h (by simp [Prog.eval])

/-- A ZK shard's transcript carries the shared triple. -/
theorem btRunZk_shared (f : S12 → S12) (sh : ZkShard) (p : ZkShared) :
    (btRunZk f sh p).1.shared = p := by
  unfold btRunZk zkBatchTranscript
  simp only [T.eval_bind, T.eval_pure]

end Verifier.V4.Zk
