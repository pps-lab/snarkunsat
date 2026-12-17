import Verifier.V4.Proof.Pcs.Loops

/-!
# An accepting run of the sharded verifier

`accept_run`: if `verifyShardedProg cnfText certBytes` returns `true` against any function
`f`, the run decomposes into its stages (`AcceptRun`): the formula and the certificate parse,
the shard layout is `shardSpecs`', every shard passes `shapeOK` and `commitsOK`, the
cross-shard bound and the LogUp size cap hold; the preprocessed roots, the shared pair, and every shard's batch check
(which returns its terminal sum) are the evals of their programs, the terminal sums add to zero,
and every stage's calls are calls of the whole run.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.V4.Pcs

/-- The shards of a run, from the pairs and the preprocessed roots. -/
def shardsOf (pairs : List (ShardSpec × BatchProof)) (rootIn rootRng : Digest) : List Shard :=
  pairs.map fun p => ⟨p.1, p.2, if p.1.withInput then rootIn else rootRng⟩

/-- **The stages of an accepting run** against `f`, each stage's calls inside `W`. -/
structure AcceptRun (f : S12 → S12) (W : List (S12 × S12)) (cnfText : String)
    (certBytes : ByteArray) where
  cnf : Cnf
  certs : Array ShardCert
  specs : List ShardSpec
  hparse : parseDimacs cnfText = some cnf
  hcnf : cnfOK cnf = true
  hdec : decodeSharded certBytes = some certs
  hspecs : shardSpecs (firstDerivedId cnf) (certs.toList.map (·.idEnd)) = some specs
  hshape : ∀ p ∈ specs.zip (certs.toList.map (·.proof)), shapeOK cnf p.1 p.2 = true
  hcommits : ∀ p ∈ specs.zip (certs.toList.map (·.proof)), commitsOK p.2 = true
  hcross : crossBoundOK (specs.zip (certs.toList.map (·.proof))) = true
  hlogup : logupSizeOK (specs.zip (certs.toList.map (·.proof))) = true
  rootRng : Digest
  hrootRng : (specs.zip (certs.toList.map (·.proof))).length > 1 →
    rootRng = preRootRngOnly.eval f
  hbatch : ∀ sh ∈ shardsOf (specs.zip (certs.toList.map (·.proof)))
      ((preRootWithInput cnf).eval f) rootRng,
    ∃ t, (verifyBatchProg sh (some ((sharedChallenges (shardsOf (specs.zip
      (certs.toList.map (·.proof))) ((preRootWithInput cnf).eval f) rootRng)).eval f))).eval f =
      some t
  hsum : (EF3.sum ((shardsOf (specs.zip (certs.toList.map (·.proof)))
      ((preRootWithInput cnf).eval f) rootRng).map fun sh =>
      ((verifyBatchProg sh (some ((sharedChallenges (shardsOf (specs.zip
        (certs.toList.map (·.proof))) ((preRootWithInput cnf).eval f) rootRng)).eval f))).eval
          f).getD EF3.zero)).isZero = true
  hlogIn : ∀ e ∈ (preRootWithInput cnf).log f, e ∈ W
  hlogRng : (specs.zip (certs.toList.map (·.proof))).length > 1 →
    ∀ e ∈ preRootRngOnly.log f, e ∈ W
  hlogShared : ∀ e ∈ (sharedChallenges (shardsOf (specs.zip (certs.toList.map (·.proof)))
      ((preRootWithInput cnf).eval f) rootRng)).log f, e ∈ W
  hlogBatch : ∀ sh ∈ shardsOf (specs.zip (certs.toList.map (·.proof)))
      ((preRootWithInput cnf).eval f) rootRng,
    ∀ e ∈ (verifyBatchProg sh (some ((sharedChallenges (shardsOf (specs.zip
      (certs.toList.map (·.proof))) ((preRootWithInput cnf).eval f) rootRng)).eval f))).log f,
      e ∈ W

/-- The shard loop: every iteration either adds the shard's terminal sum or stops with
`some false`. -/
theorem loop_spec (f : S12 → S12) (P : Shard → Prog (Option EF3))
    (B : Shard → Option Bool × EF3 → Prog (ForInStep (Option Bool × EF3)))
    (hBe : ∀ sh s, (B sh s).eval f = match (P sh).eval f with
      | some t => ForInStep.yield (none, s.2 + t)
      | none => ForInStep.done (some false, s.2))
    (hBl : ∀ sh s, (B sh s).log f = (P sh).log f)
    (shards : List Shard) (W : List (S12 × S12))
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
theorem loop_fst (f : S12 → S12) (P : Shard → Prog (Option EF3))
    (B : Shard → Option Bool × EF3 → Prog (ForInStep (Option Bool × EF3)))
    (hBe : ∀ sh s, (B sh s).eval f = match (P sh).eval f with
      | some t => ForInStep.yield (none, s.2 + t)
      | none => ForInStep.done (some false, s.2))
    (shards : List Shard) :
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

/-- After the preprocessed roots: the shared pair, then the shard loop. -/
theorem tail_spec (f : S12 → S12) (W : List (S12 × S12)) (shards : List Shard)
    (B : EF3 × EF3 → Shard → Option Bool × EF3 → Prog (ForInStep (Option Bool × EF3)))
    (hBe : ∀ p sh s, (B p sh s).eval f = match (verifyBatchProg sh (some p)).eval f with
      | some t => ForInStep.yield (none, s.2 + t)
      | none => ForInStep.done (some false, s.2))
    (hBl : ∀ p sh s, (B p sh s).log f = (verifyBatchProg sh (some p)).log f)
    (M : Option Bool × EF3 → Prog Bool)
    (hM : ∀ s, (M s).eval f = match s.1 with | some r => r | none => s.2.isZero)
    (h : (sharedChallenges shards >>= fun shared =>
      forIn shards ((none : Option Bool), EF3.zero) (B shared) >>= M).eval f = true)
    (hW : ∀ e ∈ (sharedChallenges shards >>= fun shared =>
      forIn shards ((none : Option Bool), EF3.zero) (B shared) >>= M).log f, e ∈ W) :
    (∀ e ∈ (sharedChallenges shards).log f, e ∈ W) ∧
    (∀ sh ∈ shards, (∃ t, (verifyBatchProg sh (some ((sharedChallenges shards).eval f))).eval f
        = some t) ∧
      ∀ e ∈ (verifyBatchProg sh (some ((sharedChallenges shards).eval f))).log f, e ∈ W) ∧
    (EF3.sum (shards.map fun sh =>
      ((verifyBatchProg sh (some ((sharedChallenges shards).eval f))).eval f).getD
        EF3.zero)).isZero = true := by
  rw [Prog.eval_bind, Prog.eval_bind, hM] at h
  rw [Prog.log_bind, Prog.log_bind] at hW
  set p := (sharedChallenges shards).eval f
  have hW1 : ∀ e ∈ (sharedChallenges shards).log f, e ∈ W := fun e he =>
    hW e (List.mem_append_left _ he)
  have hW2 : ∀ e ∈ (forIn shards ((none : Option Bool), EF3.zero) (B p)).log f, e ∈ W :=
    fun e he => hW e (List.mem_append_right _ (List.mem_append_left _ he))
  rcases loop_fst f (fun sh => verifyBatchProg sh (some p)) (B p) (hBe p) shards with h1 | h1
  · rw [h1] at h
    obtain ⟨h2, h3⟩ := loop_spec f (fun sh => verifyBatchProg sh (some p)) (B p) (hBe p)
      (hBl p) shards W hW2 h1
    exact ⟨hW1, h2, by rw [← h3]; exact h⟩
  · rw [h1] at h
    exact absurd h Bool.false_ne_true


/-- **An accepting run decomposes into its stages.** -/
theorem accept_run (f : S12 → S12) (W : List (S12 × S12)) (cnfText : String)
    (certBytes : ByteArray)
    (hW : ∀ e ∈ (verifyShardedProg cnfText certBytes).log f, e ∈ W)
    (h : (verifyShardedProg cnfText certBytes).eval f = true) :
    Nonempty (AcceptRun f W cnfText certBytes) := by
  unfold verifyShardedProg at h hW
  rcases hp : parseDimacs cnfText with _ | cnf
  · simp only [hp] at h; exact absurd h Bool.false_ne_true
  simp only [hp] at h hW
  by_cases hc : cnfOK cnf = true
  swap
  · simp only [hc, Bool.not_false, ite_true] at h; exact absurd h Bool.false_ne_true
  simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at h hW
  rcases hd : decodeSharded certBytes with _ | certs
  · simp only [hd] at h; exact absurd h Bool.false_ne_true
  simp only [hd] at h hW
  rcases hs : shardSpecs (firstDerivedId cnf) (certs.toList.map (·.idEnd)) with _ | specs
  · simp only [hs] at h; exact absurd h Bool.false_ne_true
  simp only [hs] at h hW
  set pairs := specs.zip (certs.toList.map (·.proof)) with hpairs
  by_cases h1 : (pairs.all fun x => shapeOK cnf x.1 x.2) = true
  swap
  · simp only [h1, Bool.not_false, ite_true] at h; exact absurd h Bool.false_ne_true
  simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false] at h hW
  by_cases h2 : (pairs.all fun x => commitsOK x.2) = true
  swap
  · simp only [h2, Bool.not_false, ite_true] at h; exact absurd h Bool.false_ne_true
  simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false] at h hW
  by_cases h3 : crossBoundOK pairs = true
  swap
  · simp only [h3, Bool.not_false, ite_true] at h; exact absurd h Bool.false_ne_true
  simp only [h3, Bool.not_true, Bool.false_eq_true, ite_false] at h hW
  by_cases h4 : logupSizeOK pairs = true
  swap
  · simp only [h4, Bool.not_false, ite_true] at h; exact absurd h Bool.false_ne_true
  simp only [h4, Bool.not_true, Bool.false_eq_true, ite_false] at h hW
  rw [Prog.eval_bind] at h
  rw [Prog.log_bind] at hW
  have hWin : ∀ e ∈ (preRootWithInput cnf).log f, e ∈ W := fun e he =>
    hW e (List.mem_append_left _ he)
  replace hW := fun e he => hW e (List.mem_append_right _ he)
  rw [List.all_eq_true] at h1 h2
  split_ifs at h hW with hlen
  · rw [Prog.eval_bind] at h
    rw [Prog.log_bind] at hW
    have hWrng : ∀ e ∈ preRootRngOnly.log f, e ∈ W := fun e he =>
      hW e (List.mem_append_left _ he)
    replace hW := fun e he => hW e (List.mem_append_right _ he)
    have T := tail_spec f W (shardsOf pairs ((preRootWithInput cnf).eval f)
      (preRootRngOnly.eval f)) _ ?hBe ?hBl _ ?hM h hW
    case hBe =>
      intro p sh s
      rw [Prog.eval_bind]
      cases (verifyBatchProg sh (some p)).eval f <;> rfl
    case hBl =>
      intro p sh s
      rw [Prog.log_bind]
      cases (verifyBatchProg sh (some p)).eval f <;> simp [Prog.log_pure]
    case hM =>
      intro s
      rcases s with ⟨_ | r, t⟩ <;> rfl
    obtain ⟨T1, T2, T3⟩ := T
    exact ⟨⟨cnf, certs, specs, hp, hc, hd, hs, fun p hp => h1 p hp, fun p hp => h2 p hp, h3,
      h4, preRootRngOnly.eval f, fun _ => rfl, fun sh hsh => (T2 sh hsh).1, T3, hWin,
      fun _ => hWrng, T1, fun sh hsh => (T2 sh hsh).2⟩⟩
  · rw [Prog.eval_bind] at h
    rw [Prog.log_bind] at hW
    have T := tail_spec f W (shardsOf pairs ((preRootWithInput cnf).eval f) default) _ ?hBe ?hBl
      _ ?hM h (fun e he => hW e (List.mem_append_right _ he))
    case hBe =>
      intro p sh s
      rw [Prog.eval_bind]
      cases (verifyBatchProg sh (some p)).eval f <;> rfl
    case hBl =>
      intro p sh s
      rw [Prog.log_bind]
      cases (verifyBatchProg sh (some p)).eval f <;> simp [Prog.log_pure]
    case hM =>
      intro s
      rcases s with ⟨_ | r, t⟩ <;> rfl
    obtain ⟨T1, T2, T3⟩ := T
    exact ⟨⟨cnf, certs, specs, hp, hc, hd, hs, fun p hp => h1 p hp, fun p hp => h2 p hp, h3,
      h4, default, fun h' => absurd h' hlen, fun sh hsh => (T2 sh hsh).1, T3, hWin,
      fun h' => absurd h' hlen, T1, fun sh hsh => (T2 sh hsh).2⟩⟩

end Verifier.V4.Ipm
