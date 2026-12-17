import Verifier.V4.Proof.Ipm.RunFacts
import Verifier.V4.Proof.Zk.Ipm.RunAux
import Verifier.V4.Proof.Zk.FormulaCommitment

/-!
# An accepting run of the reference ZK verifier

The ZK analogue of `V4/Proof/Ipm/Run.lean`: if `zkVerifyShardedProg o certBytes` returns `true`
against `f`, the run decomposes into its stages (`ZkAcceptRun`): the opening's log height is in
range, the certificate decodes and embeds that height, the layout is `zkShardSpecs`', every
shard passes `zkCommitsOK` and `zkShapeOK`, the cross-shard bound and the LogUp cap hold, the
embedded root is the opening's root (`zkCommitProg o`), every shard's batch check returns its
terminal sum, the sums add to zero, and every stage's calls are calls of the whole run.

`zk_accept_run` and `ZkAcceptRun.checks` are copies of `accept_run`,
`AcceptRun.checks`.
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier Verifier.V4 Verifier.V4.Ipm

/-! ## `zkShardSpecs`: one spec per shard -/

theorem zkShardSpecs_go_length (top i : ℕ) (dbs : List (Array ℕ)) :
    (zkShardSpecs.go top i dbs).1.length = dbs.length := by
  induction dbs generalizing top i with
  | nil => rfl
  | cons db rest ih =>
    have := ih (top + zkStep (i == 0) db) (i + 1)
    simp only [zkShardSpecs.go]
    rcases hg : zkShardSpecs.go (top + zkStep (i == 0) db) (i + 1) rest with ⟨sp, tp⟩
    rw [hg] at this
    simpa using this

/-- `zkShardSpecs` gives one spec per degree-bits array. -/
theorem zkShardSpecs_length {t : ℕ} {dbs : List (Array ℕ)} {specs : List ZkShardSpec}
    (h : zkShardSpecs t dbs = some specs) : specs.length = dbs.length := by
  unfold zkShardSpecs at h
  split at h
  · cases h
  · have hl := zkShardSpecs_go_length t 0 dbs
    rcases hg : zkShardSpecs.go t 0 dbs with ⟨sp, tp⟩
    rw [hg] at h hl
    simp only at h hl
    split_ifs at h
    cases h
    exact hl

/-- `zkShardSpecs` refuses an empty layout. -/
theorem zkShardSpecs_nil (t : ℕ) : zkShardSpecs t [] = none := by
  simp [zkShardSpecs]

/-- The pairs of a decoded certificate under a layout. -/
def zkPairs (cert : ZkShardedCert) (specs : List ZkShardSpec) : List (ZkShardSpec × ZkBatchProof) :=
  specs.zip (cert.shards.toList.map (·.proof))

/-- The shards of a run, the root given to shard `0`. -/
def shardsOfZk (pairs : List (ZkShardSpec × ZkBatchProof)) (root : Digest) : List ZkShard :=
  pairs.map fun p => ⟨p.1, p.2, if p.1.withInput then some root else none⟩

/-- **The stages of an accepting run** of the reference ZK verifier against `f`, each stage's
calls inside `W`. -/
structure ZkAcceptRun (f : S12 → S12) (W : List (S12 × S12)) (o : ZkOpening)
    (certBytes : ByteArray) where
  cert : ZkShardedCert
  specs : List ZkShardSpec
  hlh : zkMinLogHeight ≤ o.logHeight ∧ o.logHeight ≤ zkMaxLogHeight
  hdec : decodeZkSharded certBytes = some cert
  hlhc : cert.formula.logHeight = o.logHeight
  hspecs : zkShardSpecs (2 ^ o.logHeight)
    ((cert.shards.toList.map (·.proof)).map (·.degreeBits)) = some specs
  hcommits : ∀ p ∈ zkPairs cert specs, zkCommitsOK p.2 = true
  hshape : ∀ p ∈ zkPairs cert specs, zkShapeOK (o.logHeight + 1) p.1 p.2 = true
  hcross : zkCrossBoundOK (zkPairs cert specs) = true
  hlogup : zkLogupSizeOK (zkPairs cert specs) = true
  hroot : cert.formula.root.words = ((zkCommitProg o).eval f).words
  hbatch : ∀ sh ∈ shardsOfZk (zkPairs cert specs) ((zkCommitProg o).eval f),
    ∃ t, (zkVerifyBatchProg sh ((zkSharedChallenges (shardsOfZk (zkPairs cert specs)
      ((zkCommitProg o).eval f))).eval f)).eval f = some t
  hsum : (EF3.sum ((shardsOfZk (zkPairs cert specs) ((zkCommitProg o).eval f)).map fun sh =>
      ((zkVerifyBatchProg sh ((zkSharedChallenges (shardsOfZk (zkPairs cert specs)
        ((zkCommitProg o).eval f))).eval f)).eval f).getD EF3.zero)).isZero = true
  hlogRoot : ∀ e ∈ (zkCommitProg o).log f, e ∈ W
  hlogShared : ∀ e ∈ (zkSharedChallenges (shardsOfZk (zkPairs cert specs)
      ((zkCommitProg o).eval f))).log f, e ∈ W
  hlogBatch : ∀ sh ∈ shardsOfZk (zkPairs cert specs) ((zkCommitProg o).eval f),
    ∀ e ∈ (zkVerifyBatchProg sh ((zkSharedChallenges (shardsOfZk (zkPairs cert specs)
      ((zkCommitProg o).eval f))).eval f)).log f, e ∈ W

namespace ZkAcceptRun

variable {f : S12 → S12} {W : List (S12 × S12)} {o : ZkOpening} {certBytes : ByteArray}

set_option linter.unusedVariables false in
/-- The root the run recomputed from the opening. -/
def root (R : ZkAcceptRun f W o certBytes) : Digest := (zkCommitProg o).eval f

/-- The shards of the run. -/
def shards (R : ZkAcceptRun f W o certBytes) : List ZkShard := shardsOfZk (zkPairs R.cert R.specs) R.root

/-- The shared challenges. -/
def shared (R : ZkAcceptRun f W o certBytes) : ZkShared := (zkSharedChallenges R.shards).eval f

/-- **The run as `ZkShardedRun`**: the statement `⟨lh, root⟩`, the shards, the shared
challenges, each shard's transcript challenges. -/
def run (R : ZkAcceptRun f W o certBytes) : ZkShardedRun :=
  ⟨⟨o.logHeight, R.root⟩, R.shards, R.shared, fun k =>
    (((zkBatchTranscript (R.shards.getD k default) R.shared).run Challenger.init).eval f).1⟩

end ZkAcceptRun

/-- **An accepting run decomposes into its stages** (copy of `accept_run`). -/
theorem zk_accept_run (f : S12 → S12) (W : List (S12 × S12)) (o : ZkOpening)
    (certBytes : ByteArray) (hW : ∀ e ∈ (zkVerifyShardedProg o certBytes).log f, e ∈ W)
    (h : (zkVerifyShardedProg o certBytes).eval f = true) :
    Nonempty (ZkAcceptRun f W o certBytes) := by
  unfold zkVerifyShardedProg at h hW
  by_cases hl : (zkMinLogHeight ≤ o.logHeight && o.logHeight ≤ zkMaxLogHeight) = true
  swap
  · simp only [hl, Bool.not_false, ite_true] at h; exact absurd h Bool.false_ne_true
  simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false] at h hW
  rcases hd : decodeZkSharded certBytes with _ | cert
  · simp only [hd] at h; exact absurd h Bool.false_ne_true
  simp only [hd] at h hW
  by_cases hlc : (cert.formula.logHeight != o.logHeight) = true
  · simp only [hlc, ite_true] at h; exact absurd h Bool.false_ne_true
  simp only [hlc, Bool.false_eq_true, ite_false] at h hW
  rcases hs : zkShardSpecs (2 ^ o.logHeight)
      ((cert.shards.toList.map (·.proof)).map (·.degreeBits)) with _ | specs
  · simp only [hs] at h; exact absurd h Bool.false_ne_true
  simp only [hs] at h hW
  set pairs := specs.zip (cert.shards.toList.map (·.proof)) with hpairs
  by_cases h1 : (pairs.all fun x => zkCommitsOK x.2) = true
  swap
  · simp only [h1, Bool.not_false, ite_true] at h; exact absurd h Bool.false_ne_true
  simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false] at h hW
  by_cases h2 : (pairs.all fun x => zkShapeOK (o.logHeight + 1) x.1 x.2) = true
  swap
  · simp only [h2, Bool.not_false, ite_true] at h; exact absurd h Bool.false_ne_true
  simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false] at h hW
  by_cases h3 : zkCrossBoundOK pairs = true
  swap
  · simp only [h3, Bool.not_false, ite_true] at h; exact absurd h Bool.false_ne_true
  simp only [h3, Bool.not_true, Bool.false_eq_true, ite_false] at h hW
  by_cases h4 : zkLogupSizeOK pairs = true
  swap
  · simp only [h4, Bool.not_false, ite_true] at h; exact absurd h Bool.false_ne_true
  simp only [h4, Bool.not_true, Bool.false_eq_true, ite_false] at h hW
  rw [Prog.eval_bind] at h
  rw [Prog.log_bind] at hW
  have hWroot : ∀ e ∈ (zkCommitProg o).log f, e ∈ W := fun e he =>
    hW e (List.mem_append_left _ he)
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  rw [List.all_eq_true] at h1 h2
  by_cases hr : (cert.formula.root.words != ((zkCommitProg o).eval f).words) = true
  · simp only [hr, ite_true] at h; exact absurd h Bool.false_ne_true
  simp only [hr, Bool.false_eq_true, ite_false] at h hW
  have T := tail_spec_zk f W (shardsOfZk pairs ((zkCommitProg o).eval f)) _ ?hBe ?hBl _ ?hM h hW
  case hBe =>
    intro p sh s
    rw [Prog.eval_bind]
    cases (zkVerifyBatchProg sh p).eval f <;> rfl
  case hBl =>
    intro p sh s
    rw [Prog.log_bind]
    cases (zkVerifyBatchProg sh p).eval f <;> simp [Prog.log_pure]
  case hM =>
    intro s
    rcases s with ⟨_ | r, t⟩ <;> rfl
  obtain ⟨T1, T2, T3⟩ := T
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlc hr
  exact ⟨⟨cert, specs, hl, hd, hlc, hs, fun p hp => h1 p hp, fun p hp => h2 p hp, h3, h4, hr,
    fun sh hsh => (T2 sh hsh).1, T3, hWroot, T1, fun sh hsh => (T2 sh hsh).2⟩⟩

namespace ZkAcceptRun

variable {f : S12 → S12} {W : List (S12 × S12)} {o : ZkOpening} {certBytes : ByteArray}

theorem specs_length (R : ZkAcceptRun f W o certBytes) :
    R.specs.length = (R.cert.shards.toList.map (·.proof)).length := by
  have := zkShardSpecs_length R.hspecs
  simpa using this

theorem specs_eq (R : ZkAcceptRun f W o certBytes) : R.shards.map (·.spec) = R.specs := by
  simp only [ZkAcceptRun.shards, shardsOfZk, zkPairs, List.map_map]
  exact List.map_fst_zip (le_of_eq R.specs_length)

theorem pairs_eq (R : ZkAcceptRun f W o certBytes) :
    R.shards.map (fun sh => (sh.spec, sh.proof)) = zkPairs R.cert R.specs := by
  simp only [ZkAcceptRun.shards, shardsOfZk, List.map_map]
  exact List.map_id'' (fun _ => rfl) _

theorem mem_pairs (R : ZkAcceptRun f W o certBytes) {sh : ZkShard} (h : sh ∈ R.shards) :
    (sh.spec, sh.proof) ∈ zkPairs R.cert R.specs := by
  rw [← R.pairs_eq]; exact List.mem_map_of_mem h

theorem batch_some (R : ZkAcceptRun f W o certBytes) {sh : ZkShard} (h : sh ∈ R.shards) :
    ∃ t, (zkVerifyBatchProg sh R.shared).eval f = some t :=
  R.hbatch sh h

theorem proofs_eq (R : ZkAcceptRun f W o certBytes) :
    R.shards.map (·.proof) = R.cert.shards.toList.map (·.proof) := by
  simp only [ZkAcceptRun.shards, shardsOfZk, zkPairs, List.map_map]
  exact List.map_snd_zip (ge_of_eq R.specs_length)

theorem checks_specs (R : ZkAcceptRun f W o certBytes) :
    zkShardSpecs (2 ^ R.run.fcom.logHeight) (R.run.shards.map (·.proof.degreeBits)) =
      some (R.run.shards.map (·.spec)) := by
  show zkShardSpecs (2 ^ o.logHeight) (R.shards.map (·.proof.degreeBits)) =
    some (R.shards.map (·.spec))
  have e1 : R.shards.map (·.proof.degreeBits) = (R.shards.map (·.proof)).map (·.degreeBits) := by
    rw [List.map_map]; rfl
  rw [e1, R.proofs_eq, R.specs_eq]
  exact R.hspecs

theorem checks_preRoot (R : ZkAcceptRun f W o certBytes) :
    ∀ sh ∈ R.run.shards, sh.preRoot = if sh.spec.withInput then some R.run.fcom.root else none := by
  intro sh hsh
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hsh
  rfl

theorem checks_ood (R : ZkAcceptRun f W o certBytes) :
    ∀ k < R.run.shards.length, ∀ i < (R.run.shard k).numInst,
      zkOodOK (R.run.shard k) (R.run.ch k) i = true := by
  intro k hk i hi
  obtain ⟨t, ht⟩ := R.batch_some (getD_mem' hk)
  obtain ⟨-, -, -, h, -⟩ := zkVerifyBatchProg_some_run ht
  exact h i hi

theorem checks_terminals (R : ZkAcceptRun f W o certBytes) :
    (EF3.sum (R.run.shards.map fun sh => zkTerminalSum sh.proof)).isZero = true := by
  have h := R.hsum
  have e : R.shards.map (fun sh => zkTerminalSum sh.proof) = R.shards.map fun sh =>
      ((zkVerifyBatchProg sh R.shared).eval f).getD EF3.zero := by
    refine List.map_congr_left fun sh hsh => ?_
    obtain ⟨t, ht⟩ := R.batch_some hsh
    obtain ⟨-, -, -, -, he⟩ := zkVerifyBatchProg_some_run ht
    rw [ht, ← he]
    rfl
  show (EF3.sum (R.shards.map fun sh => zkTerminalSum sh.proof)).isZero = true
  rw [e]
  exact h

theorem run_ch (R : ZkAcceptRun f W o certBytes) (k : ℕ) :
    R.run.ch k = (btRunZk f (R.shards.getD k default) R.shared).1 := rfl

theorem run_shards (R : ZkAcceptRun f W o certBytes) : R.run.shards = R.shards := rfl

theorem run_shared (R : ZkAcceptRun f W o certBytes) : R.run.shared = R.shared := rfl

theorem checks_chShared (R : ZkAcceptRun f W o certBytes) :
    ∀ k < R.run.shards.length, (R.run.ch k).shared = R.run.shared := by
  intro k _
  rw [R.run_ch, R.run_shared]
  exact btRunZk_shared f (R.shards.getD k default) R.shared

theorem checks_commits (R : ZkAcceptRun f W o certBytes) :
    ∀ sh ∈ R.run.shards, zkCommitsOK sh.proof = true := by
  rw [R.run_shards]
  exact fun sh hsh => R.hcommits _ (R.mem_pairs hsh)

theorem checks_shape (R : ZkAcceptRun f W o certBytes) :
    ∀ sh ∈ R.run.shards, zkShapeOK R.run.fcom.inputDb sh.spec sh.proof = true := by
  rw [R.run_shards]
  exact fun sh hsh => R.hshape _ (R.mem_pairs hsh)

theorem checks_crossBound (R : ZkAcceptRun f W o certBytes) :
    zkCrossBoundOK (R.run.shards.map fun sh => (sh.spec, sh.proof)) = true := by
  rw [R.run_shards, R.pairs_eq]; exact R.hcross

theorem checks_logupSize (R : ZkAcceptRun f W o certBytes) :
    zkLogupSizeOK (R.run.shards.map fun sh => (sh.spec, sh.proof)) = true := by
  rw [R.run_shards, R.pairs_eq]; exact R.hlogup

end ZkAcceptRun

/-- **The run passes every non-FRI check** (copy of `AcceptRun.checks`:
the OOD checks and the terminal sum from `hbatch`/`hsum`, `zkVerifyBatchProg`'s branches). -/
theorem ZkAcceptRun.checks {f : S12 → S12} {W : List (S12 × S12)} {o : ZkOpening}
    {certBytes : ByteArray} (R : ZkAcceptRun f W o certBytes) : R.run.Checks where
  specs := R.checks_specs
  preRoot := R.checks_preRoot
  commits := R.checks_commits
  shape := R.checks_shape
  crossBound := R.checks_crossBound
  logupSize := R.checks_logupSize
  chShared := R.checks_chShared
  ood := R.checks_ood
  terminals := R.checks_terminals

end Verifier.V4.Zk
