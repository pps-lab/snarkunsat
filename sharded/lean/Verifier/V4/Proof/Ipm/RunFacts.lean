import Verifier.V4.Proof.Ipm.Run
import Verifier.V4.Proof.Model
/-!
# The sharded run of an accepting run, and its non-PCS checks

From `accept_run`'s stages: the shards (`AcceptRun.shards`), the shared pair, and every shard's
transcript (`btRun`) form the `ShardedRun` (`AcceptRun.run`), which passes `Checks`
(`AcceptRun.checks`): the layout is `shardSpecs`' (`shardSpecs_idEnd`), each batch check returns
`some` (`verifyBatchProg_some`: its PCS check accepted, every instance passed the out-of-domain
check, and it returned its terminal sum), and each shard's transcript carries the shared pair
(`btRun_shared`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm
open Verifier.V4.Pcs

/-- The transcript part of a batch check. -/
noncomputable def btRun (f : S12 → S12) (sh : Shard) (p : EF3 × EF3) : Challenges × Challenger :=
  ((batchTranscript sh (some p)).run Challenger.init).eval f

theorem verifyBatchProg_some {f : S12 → S12} {sh : Shard} {p : EF3 × EF3} {t : EF3}
    (h : (verifyBatchProg sh (some p)).eval f = some t) :
    (((pcsVerify (openingClaims sh (btRun f sh p).1.zeta) sh.proof.openingProof).run
        (btRun f sh p).2).eval f).1 = true ∧
      (∀ i < sh.spec.airs.length, oodOK sh (btRun f sh p).1 i = true) ∧
      t = terminalSum sh.proof := by
  unfold verifyBatchProg at h
  rw [Prog.eval_bind] at h
  unfold btRun
  rcases hb : ((batchTranscript sh (some p)).run Challenger.init).eval f with ⟨ch, c⟩
  rw [hb] at h
  simp only [Prog.eval_bind, StateT.run'_eq] at h
  have hmap : Prog.eval f ((fun x => x.1) <$> StateT.run (pcsVerify (openingClaims sh ch.zeta)
      sh.proof.openingProof) c) = (Prog.eval f (StateT.run (pcsVerify (openingClaims sh ch.zeta)
      sh.proof.openingProof) c)).1 := by
    rw [map_eq_pure_bind, Prog.eval_bind]; rfl
  rw [hmap] at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    refine ⟨hc.1, fun i hi => hc.2 i hi, ?_⟩
    exact (Option.some.inj h).symm
  · exact absurd h (by simp)

theorem btRun_shared (f : S12 → S12) (sh : Shard) (p : EF3 × EF3) :
    (btRun f sh p).1.alphaL = p.1 ∧ (btRun f sh p).1.betaL = p.2 := by
  obtain ⟨a, b⟩ := p
  unfold btRun batchTranscript
  simp only [T.eval_bind, T.eval_pure]
  exact ⟨trivial, trivial⟩

theorem shardSpecs_go_idEnd : ∀ (es : List ℕ) (start i : ℕ) (specs : List ShardSpec),
    shardSpecs.go start i es = some specs → specs.map (·.idEnd) = es
  | [], start, i, specs, h => by
    simp only [shardSpecs.go, Option.some.injEq] at h; subst h; rfl
  | e :: es, start, i, specs, h => by
    simp only [shardSpecs.go] at h
    split_ifs at h
    rcases hg : shardSpecs.go (e + 1) (i + 1) es with _ | specs'
    · rw [hg] at h; simp at h
    · rw [hg] at h
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [List.map_cons, shardSpecs_go_idEnd es _ _ _ hg]

theorem shardSpecs_idEnd {start : ℕ} {es : List ℕ} {specs : List ShardSpec}
    (h : shardSpecs start es = some specs) : specs.map (·.idEnd) = es := by
  unfold shardSpecs at h
  split_ifs at h
  exact shardSpecs_go_idEnd es _ _ _ h

theorem getD_mem' {α : Type} [Inhabited α] {l : List α} {k : ℕ} (hk : k < l.length) :
    l.getD k default ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem _

variable {f : S12 → S12} {W : List (S12 × S12)} {cnfText : String} {certBytes : ByteArray}

/-- The pairs of a run. -/
def AcceptRun.pairs (R : AcceptRun f W cnfText certBytes) : List (ShardSpec × BatchProof) :=
  R.specs.zip (R.certs.toList.map (·.proof))

/-- The shards of a run. -/
def AcceptRun.shards (R : AcceptRun f W cnfText certBytes) : List Shard :=
  shardsOf R.pairs ((preRootWithInput R.cnf).eval f) R.rootRng

/-- The shared pair of a run. -/
def AcceptRun.shared (R : AcceptRun f W cnfText certBytes) : EF3 × EF3 :=
  (sharedChallenges R.shards).eval f

/-- **The sharded run** the core (`Proof/Core.lean`) reads. -/
noncomputable def AcceptRun.run (R : AcceptRun f W cnfText certBytes) : ShardedRun :=
  ⟨R.cnf, R.shards, R.shared, fun k => (btRun f (R.shards.getD k default) R.shared).1⟩

theorem AcceptRun.shard_eq (R : AcceptRun f W cnfText certBytes) (k : ℕ) :
    R.run.shard k = R.shards.getD k default := rfl

theorem AcceptRun.specs_eq (R : AcceptRun f W cnfText certBytes) :
    R.shards.map (·.spec) = R.specs := by
  have hl : R.specs.length = (R.certs.toList.map (·.proof)).length := by
    have := congrArg List.length (shardSpecs_idEnd R.hspecs)
    simpa using this
  simp only [AcceptRun.shards, shardsOf, AcceptRun.pairs, List.map_map]
  exact List.map_fst_zip (le_of_eq hl)

theorem AcceptRun.pairs_eq (R : AcceptRun f W cnfText certBytes) :
    R.shards.map (fun sh => (sh.spec, sh.proof)) = R.pairs := by
  simp only [AcceptRun.shards, shardsOf, List.map_map]
  exact List.map_id'' (fun _ => rfl) _

theorem AcceptRun.mem_pairs (R : AcceptRun f W cnfText certBytes) {sh : Shard}
    (h : sh ∈ R.shards) : (sh.spec, sh.proof) ∈ R.pairs := by
  rw [← R.pairs_eq]; exact List.mem_map_of_mem h

theorem AcceptRun.batch_some (R : AcceptRun f W cnfText certBytes) {sh : Shard}
    (h : sh ∈ R.shards) : ∃ t, (verifyBatchProg sh (some R.shared)).eval f = some t :=
  R.hbatch sh h

theorem AcceptRun.checks_specs (R : AcceptRun f W cnfText certBytes) :
    shardSpecs (firstDerivedId R.run.cnf) (R.run.shards.map (·.spec.idEnd)) =
      some (R.run.shards.map (·.spec)) := by
  show shardSpecs (firstDerivedId R.cnf) (R.shards.map (·.spec.idEnd)) = some (R.shards.map (·.spec))
  have e1 : R.shards.map (·.spec.idEnd) = (R.shards.map (·.spec)).map (·.idEnd) := by
    rw [List.map_map]; rfl
  rw [e1, R.specs_eq, shardSpecs_idEnd R.hspecs]
  exact R.hspecs

theorem AcceptRun.checks_chShared (R : AcceptRun f W cnfText certBytes) :
    ∀ k < R.run.shards.length, (R.run.ch k).alphaL = R.run.shared.1 ∧
      (R.run.ch k).betaL = R.run.shared.2 :=
  fun k _ => btRun_shared f (R.shards.getD k default) R.shared

theorem AcceptRun.checks_ood (R : AcceptRun f W cnfText certBytes) :
    ∀ k < R.run.shards.length, ∀ i < (R.run.shard k).numInst,
      oodOK (R.run.shard k) (R.run.ch k) i = true := by
  intro k hk i hi
  obtain ⟨t, ht⟩ := R.batch_some ((getD_mem' hk))
  exact (verifyBatchProg_some ht).2.1 i hi

theorem AcceptRun.checks_terminals (R : AcceptRun f W cnfText certBytes) :
    (EF3.sum (R.run.shards.map fun sh => terminalSum sh.proof)).isZero = true := by
  have h := R.hsum
  have e : R.shards.map (fun sh => terminalSum sh.proof) = R.shards.map fun sh =>
      ((verifyBatchProg sh (some R.shared)).eval f).getD EF3.zero := by
    refine List.map_congr_left fun sh hsh => ?_
    obtain ⟨t, ht⟩ := R.batch_some hsh
    rw [ht, (verifyBatchProg_some ht).2.2]
    rfl
  show (EF3.sum (R.shards.map fun sh => terminalSum sh.proof)).isZero = true
  rw [e]
  exact h

theorem AcceptRun.checks_crossBound (R : AcceptRun f W cnfText certBytes) :
    crossBoundOK (R.run.shards.map fun sh => (sh.spec, sh.proof)) = true := by
  show crossBoundOK (R.shards.map fun sh => (sh.spec, sh.proof)) = true
  rw [R.pairs_eq]; exact R.hcross

theorem AcceptRun.checks_logupSize (R : AcceptRun f W cnfText certBytes) :
    logupSizeOK (R.run.shards.map fun sh => (sh.spec, sh.proof)) = true := by
  show logupSizeOK (R.shards.map fun sh => (sh.spec, sh.proof)) = true
  rw [R.pairs_eq]; exact R.hlogup

theorem AcceptRun.checks_shape (R : AcceptRun f W cnfText certBytes) :
    ∀ sh ∈ R.run.shards, shapeOK R.run.cnf sh.spec sh.proof = true := by
  intro sh hsh
  have hsh' : sh ∈ R.shards := hsh
  have := R.hshape _ (R.mem_pairs hsh')
  exact this

theorem AcceptRun.checks_commits (R : AcceptRun f W cnfText certBytes) :
    ∀ sh ∈ R.run.shards, commitsOK sh.proof = true := by
  intro sh hsh
  exact R.hcommits _ (R.mem_pairs hsh)

theorem AcceptRun.checks (R : AcceptRun f W cnfText certBytes) : R.run.Checks where
  cnfOK := R.hcnf
  specs := R.checks_specs
  shape := R.checks_shape
  commits := R.checks_commits
  crossBound := R.checks_crossBound
  logupSize := R.checks_logupSize
  chShared := R.checks_chShared
  ood := R.checks_ood
  terminals := R.checks_terminals

end Verifier.V4.Ipm