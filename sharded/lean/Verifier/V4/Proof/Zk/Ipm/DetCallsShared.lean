import Verifier.V4.Proof.Zk.Ipm.DetCallsBatch
import Verifier.V4.Proof.Ipm.DetRoots
import Verifier.V4.Proof.Zk.Ipm.DetBatch

/-!
# The shared call, the claims' commitments, and the roots before the calls

* `shared_call_zk_gen` (copy of `shared_call_gen`): the cross-shard transcript
  (`zkSharedTranscript`) squeezes `α_L, β_L, γ` — nine samples over two calls of one round —
  from the call that absorbed `encSharedZk shards`, on whose chain every shard's main root and
  preprocessed root (`com_F`) are absorbed.
* The commitments of the merged claims `X.OC k` are those of `zkOpeningClaims` (random `0`,
  main `1`, quotient `2`, `com_F` `3` in shard `0`, permutation last), one root each.
* `root_created_zk`, `friRoot_created_zk` (copies of `root_created`, `friRoot_created`): a root
  of shard `k` absorbed by a call was created before it — from the accepted *hiding* Merkle
  checks of query `0` (`hidingMerkleVerify` = `merkleVerify` on `row ‖ salt` at widths `w + 4`).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm OracleComp Verifier
open Verifier.V4 Verifier.V4.ZkPcs _root_.Verifier.V4.Challenger

namespace Calls

variable {π : Equiv.Perm St12}

/-! ## The cross-shard transcript -/

/-- The observations of the ZK cross-shard transcript. -/
def zkSharedPre (shards : List ZkShard) : T PUnit := do
  observeUsize shardTag
  observeUsize shards.length
  forIn shards PUnit.unit fun sh _ => do
    zkObserveBinding sh.spec sh.proof sh.preRoot
    pure (ForInStep.yield PUnit.unit)

theorem zkSharedTranscript_eq (shards : List ZkShard) :
    zkSharedTranscript shards = (do
      zkSharedPre shards
      let a ← sampleEF
      let b ← sampleEF
      let g ← sampleEF
      pure ⟨a, b, g⟩) := by
  simp only [zkSharedTranscript, zkSharedPre, bind_assoc]

theorem obs_zkSharedPre (shards : List ZkShard) :
    Obs π (zkSharedPre shards) (encSharedZk shards) := by
  have h := obs_bind (obs_observeUsize (π := π) shardTag) fun _ =>
    obs_bind (obs_observeUsize shards.length) fun _ =>
      obs_forIn_list shards _ _ (fun sh _ => obs_yield (obs_zkObserveBinding sh.spec sh.proof sh.preRoot))
        (fun _ _ c => fst_bind_yield _ _ c fun _ c => fst_pure_yield c)
  have e : encSharedZk shards = encUsize shardTag ++ (encUsize shards.length ++
      shards.flatMap fun sh => encBindingZk sh.spec sh.proof sh.preRoot) := by
    simp only [encSharedZk, List.append_assoc]
  rw [e]
  exact h

theorem obsD_zkSharedPre (shards : List ZkShard) :
    ObsD π (zkSharedPre shards)
      (shards.flatMap fun sh => sh.proof.mainCommit.toList ++ sh.preRoot.toList) := by
  unfold zkSharedPre
  rw [show (shards.flatMap fun sh => sh.proof.mainCommit.toList ++ sh.preRoot.toList) =
    [] ++ ([] ++ shards.flatMap fun sh => sh.proof.mainCommit.toList ++ sh.preRoot.toList) by simp]
  exact obsD_bind (obsD_spec (chSpec_observeUsize shardTag))
    (obsD_bind (obsD_spec (chSpec_observeUsize _))
      (obsD_forIn_yield shards (fun sh => zkObserveBinding sh.spec sh.proof sh.preRoot)
        (fun sh => sh.proof.mainCommit.toList ++ sh.preRoot.toList)
        fun sh => obsD_zkObserveBinding sh.spec sh.proof sh.preRoot))

/-- **The ZK cross-shard transcript's call** (generic in the trace). -/
theorem shared_call_zk_gen {t : Hist 6} (ht : ∀ e ∈ t, π (inp e) = out e)
    (hnc : NoColl t) (shards : List ZkShard)
    (hlog : ∀ e ∈ ((zkSharedTranscript shards).run Challenger.init).log (liftPerm12 π),
      logEntry12 e ∈ t) :
    ∃ call : Call π t (encSharedZk shards),
      (((zkSharedTranscript shards).run Challenger.init).eval (liftPerm12 π)).1.alphaL.toK3 =
        ofCoeffs3 (fun i => sampleAt π call.x (0 + i)) ∧
      (((zkSharedTranscript shards).run Challenger.init).eval (liftPerm12 π)).1.betaL.toK3 =
        ofCoeffs3 (fun i => sampleAt π call.x (3 + i)) ∧
      (((zkSharedTranscript shards).run Challenger.init).eval (liftPerm12 π)).1.gamma.toK3 =
        ofCoeffs3 (fun i => sampleAt π call.x (6 + i)) ∧
      ∀ d ∈ shards.flatMap (fun sh => sh.proof.mainCommit.toList ++ sh.preRoot.toList),
        Absorbs π (digestBlk d) call := by
  have hin : ∀ y ∈ (((zkSharedTranscript shards).run Challenger.init).log (liftPerm12 π)).map
      (·.1.toSt), y ∈ t.map inp := fun y hy => mem_inputs_of_log hlog hy
  clear hlog
  rw [zkSharedTranscript_eq] at hin ⊢
  simp only [T.eval_bind, T.log_bind, T.eval_pure, T.log_pure, List.append_nil,
    List.map_append] at hin ⊢
  set c0 := Challenger.init
  obtain ⟨xs1, bs1, h1, hl1, ha1, -, hn1⟩ := obs_zkSharedPre (π := π) shards c0 [] [] (chInv_init π)
  have hr1 := hn1 (by simp [encSharedZk, encUsize])
  have h0abs : absorbedTotal c0 [] = [] := by simp [absorbedTotal, c0, Challenger.init]
  rw [h0abs, List.nil_append] at ha1
  simp only [List.nil_append] at h1 ha1
  set c1 := (((zkSharedPre shards).run c0).eval (liftPerm12 π)).2 with hc1
  obtain ⟨x, xs0, bs0, hd, hf, hlast, hp, hva, bs', hs, -⟩ := sampleEF_first h1 hr1
  obtain ⟨hvb, bsb, hsb, -⟩ := sampleEF_stream hs
  obtain ⟨hvg, -⟩ := sampleEF_stream hsb
  have e6 : (3 + 3 : ℕ) = 6 := rfl
  rw [e6] at hvg
  set LA := xs1 ++ ((sampleEF.run c1).log (liftPerm12 π)).map (·.1.toSt) with hLA
  rw [hl1] at hin
  have hinA : ∀ y ∈ LA, y ∈ t.map inp := by
    intro y hy
    apply hin
    rw [hLA] at hy
    rw [← List.append_assoc]
    exact List.mem_append_left _ hy
  have eA : xs0 ++ [x] = LA := by
    obtain ⟨ys0, cs0, hd0, he0⟩ := chain_of_stream hs (by norm_num)
    rw [he0] at hp hinA
    rw [chain_prefix_eq ht hnc hd0 hinA hp, he0]
  refine ⟨⟨x, xs0, bs0, hd, by rw [eA]; exact hinA, by rw [hf, ha1], hlast⟩, hva, hvb, hvg,
    fun d hd => ?_⟩
  obtain ⟨x', ys, bs'', k1, k2, k3⟩ := (obsD_zkSharedPre (π := π) shards).2 c0 [] [] (chInv_init π)
    sampleEF chSpec_sampleEF chCall_sampleEF d hd
  refine ⟨x', ys, bs'', k1, k2, ?_⟩
  rw [StateT.run_bind, Prog.log_bind, List.map_append, hl1, List.nil_append] at k3
  show _ <+: xs0 ++ [x]
  rw [eA]; exact k3

/-! ## The commitments of the claims -/

theorem zkCommits_sizes {pf : ZkBatchProof} (h : zkCommitsOK pf = true) :
    pf.mainCommit.size = 1 ∧ pf.quotientCommit.size = 1 ∧
      (pf.permutationCommit.getD #[]).size = 1 ∧ (pf.randomCommit.getD #[]).size = 1 ∧
      ∀ r < pf.openingProof.commitPhaseCommits.size,
        (pf.openingProof.commitPhaseCommits[r]!).size = 1 := by
  unfold zkCommitsOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, fun r hr => ?_⟩
  rw [getElem!_pos _ r hr]
  exact h.2 r hr

/-! Rounds `0..2`: `zoc_commit0..2` (`DetBatch.lean`); rounds `3`, `4` by the preprocessed
root: -/

theorem zkClaims_commit3 (sh : ZkShard) (z : EF3) :
    ((zkOpeningClaims sh z).getD 3 default).commit =
      match sh.preRoot with
      | some r => #[r]
      | none => sh.proof.permutationCommit.getD #[] := by
  unfold zkOpeningClaims
  cases sh.preRoot <;> rfl

theorem zkClaims_commit4 (sh : ZkShard) (z : EF3) {r : Digest} (hr : sh.preRoot = some r) :
    ((zkOpeningClaims sh z).getD 4 default).commit = sh.proof.permutationCommit.getD #[] := by
  unfold zkOpeningClaims
  rw [hr]; rfl

variable (X : CtxZk)

/-- The number of merged claims (`CtxZk.oc_length`, by the preprocessed root). -/
theorem OC_length {k : ℕ} (hk : k < X.n) :
    (X.OC k).length = if (X.sh k).preRoot.isSome then 5 else 4 := by
  rw [X.oc_length hk, (CtxZkFacts.run_shard_pair X hk).2.2]; unfold permRoundZk
  cases (X.sh k).spec.withInput <;> rfl

/-! ## The shared call in the setting -/

/-- **The shared call.** -/
theorem shared_call_zk' : Nonempty (SharedCallZk X) := by
  obtain ⟨call, h1, h2, h3, habs⟩ := shared_call_zk_gen X.ht X.hnc X.R.run.shards (sharedLog_inT X)
  have e := shared_eq X
  refine ⟨⟨call, by rw [e]; exact h1, by rw [e]; exact h2, by rw [e]; exact h3,
    fun k hk a ha => ?_⟩⟩
  have hco := zkCommits_sizes (CtxZkFacts.run_shard_pair X hk).2.1
  have hmem : ∀ d ∈ (X.sh k).proof.mainCommit.toList ++ (X.sh k).preRoot.toList,
      Absorbs X.π (digestBlk d) call :=
    fun d hd => habs d (List.mem_flatMap.2 ⟨X.sh k, CtxZkFacts.sh_mem X hk, hd⟩)
  rw [X.oc_commit hk (by rw [OC_length X hk]; rcases ha with rfl | ⟨-, rfl⟩ <;> split <;> omega)]
  rcases ha with rfl | ⟨rfl, rfl⟩
  · rw [zoc_commit1]
    exact absorbs_rootOf hco.1 fun d hd => hmem d (List.mem_append_left _ hd)
  · rw [zkClaims_commit3, preRoot0 X hk]
    exact absorbs_rootOf rfl fun d hd => hmem d (by rw [preRoot0 X hk]; simp_all)

/-! ## The roots before the calls -/

theorem hidingMerkleVerify_inner {f : S12 → S12} {commit : Array Digest} {dims : List (ℕ × ℕ)}
    {index : ℕ} {rows salts : Array (Array FE)} {path : Array Digest}
    (h : (hidingMerkleVerify commit dims index rows salts path).eval f = true) :
    (merkleVerify commit (saltDims dims) index (rows.zipWith (· ++ ·) salts) path).eval f = true ∧
      (hidingMerkleVerify commit dims index rows salts path).log f =
        (merkleVerify commit (saltDims dims) index (rows.zipWith (· ++ ·) salts) path).log f := by
  unfold hidingMerkleVerify at h ⊢
  split_ifs at h ⊢ with hc
  · simp at h
  · exact ⟨h, rfl⟩

theorem saltDims_pos' (d : List (ℕ × ℕ)) : ∀ x ∈ saltDims d, 0 < x.1 := by
  intro x hx
  simp only [saltDims, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  simp [saltElems]

/-- A root absorbed by a call `c` is absorbed by a call first occurring no later than `c.x`. -/
theorem absorbs_before {A : List Fp} {c : Call X.π X.t A} {root : Blk 6}
    (habs : Absorbs X.π root c) :
    ∃ x', AbsorbedIn X.π X.t root x' ∧ firstIdx X.t x' ≤ firstIdx X.t c.x := by
  obtain ⟨x', ys, bs', hch, hdig, hpre⟩ := habs
  have hx'm : x' ∈ c.xs ++ [c.x] :=
    hpre.subset (List.mem_append_right _ (List.mem_singleton_self _))
  refine ⟨x', ⟨ys, bs', hch, fun y hy => c.inT y (hpre.subset hy), hdig⟩, ?_⟩
  rcases List.mem_append.1 hx'm with h | h
  · exact ((duplex_timing X.ht X.hnc c.chain c.inT).2.2.2.1 _ h).le
  · rw [List.mem_singleton.1 h]

/-- **An absorbed claim root of shard `k` was created before the absorbing call.** -/
theorem root_created_zk {k : ℕ} (hk : k < X.n) {a : ℕ} (ha : a < (X.OC k).length) {A : List Fp}
    {c : Call X.π X.t A} (habs : Absorbs X.π (rootOf ((X.OC k).getD a default).commit) c) :
    ∃ i, rootIdx (X.hist c.x) (rootOf ((X.OC k).getD a default).commit) = some i := by
  obtain ⟨x', hx', hle⟩ := absorbs_before X habs
  obtain ⟨-, hacc, hlogT⟩ := pcs_acc X hk
  rw [zkPcsVerify_eq] at hacc
  have P := pcsVerifyZ_spec hidI hidS hacc
  obtain ⟨ro, folded, hoi, hoiW, -⟩ := P.query 0 (by decide)
  obtain ⟨hacc', hlog⟩ := (openInputWith_spec hoi hoiW).merkle a ha
  unfold hidI at hacc' hlog
  obtain ⟨hm, hl⟩ := hidingMerkleVerify_inner hacc'
  rw [hl] at hlog
  exact created_of_merkle X.ht X.hnc hm (fun e he => hlogT e (hlog e he)) (saltDims_pos' _) hx' hle

/-- **An accepted `verifyQueryWith` passed every commit-phase check**, with its calls in `W`
(copy of `verifyQuery_merkle`). -/
theorem verifyQueryWith_merkle {S : Type} [Inhabited S] {logArityOf : S → Nat}
    {siblingsOf : S → Array EF3}
    {check : Commitment → List (Nat × Nat) → Nat → Array (Array FE) → S → Prog Bool}
    {f : S12 → S12} {W : List (S12 × S12)} {logMax : ℕ}
    {betas : Array EF3} {commits : Array Commitment} {steps : Array S} {i : ℕ}
    {ro : List (ℕ × EF3)} {folded : EF3}
    (h : (verifyQueryWith logArityOf siblingsOf check logMax betas commits steps i ro).eval f =
      some folded)
    (hW : ∀ e ∈ (verifyQueryWith logArityOf siblingsOf check logMax betas commits steps i ro).log f,
      e ∈ W) :
    ∀ r < steps.size, ∃ dims idx rows st,
      (check (commits.getD r #[]) dims idx rows st).eval f = true ∧
      ∀ e ∈ (check (commits.getD r #[]) dims idx rows st).log f, e ∈ W := by
  rcases ro with _ | ⟨first, rs⟩
  · simp [verifyQueryWith] at h
  rw [verifyQueryWith_eq] at h hW
  by_cases hf : (first.1 != logMax) = true
  · rw [ite_eq_left hf] at h; cases h
  rw [ite_eq_right hf] at h hW
  rw [Prog.eval_bind] at h
  rw [Prog.log_bind] at hW
  have key := Verifier.V4.Pcs.forIn_range_inv f steps.size (none, first.2, rs, logMax, i)
    (bodyW logArityOf siblingsOf check logMax betas commits steps) W
    (fun e he => hW e (List.mem_append_left _ he))
    (fun j (st : Option (Option EF3) × EF3 × List (ℕ × EF3) × ℕ × ℕ) => st.1 = none ∧
      ∀ r < j, ∃ dims idx rows st,
      (check (commits.getD r #[]) dims idx rows st).eval f = true ∧
      ∀ e ∈ (check (commits.getD r #[]) dims idx rows st).log f, e ∈ W)
    (fun st => st.1 = some none) ⟨rfl, fun r hr => absurd hr (Nat.not_lt_zero _)⟩ ?_
  · generalize (forIn [:steps.size] (none, first.2, rs, logMax, i)
      (bodyW logArityOf siblingsOf check logMax betas commits steps)).eval f = st at key h
    rcases key with ⟨-, hm⟩ | hq
    · exact hm
    · simp [VQ.post, OI.brk, hq] at h
  intro j hj st hst hbW
  obtain ⟨r0, fo, rest, logCur, idx⟩ := st
  obtain ⟨h1, hm⟩ := hst
  simp only at h1 hm
  subst h1
  unfold bodyW at hbW ⊢
  dsimp only at hbW ⊢
  by_cases c1 : (!(decide (1 ≤ logArityOf (steps[j]!)) &&
      decide (logArityOf (steps[j]!) ≤ min maxLogArity logCur))) = true
  · right; rw [ite_eq_left c1]; exact ⟨_, rfl, rfl⟩
  rw [ite_eq_right c1] at hbW ⊢
  by_cases c2 : ((siblingsOf (steps[j]!)).size != 2 ^ logArityOf (steps[j]!) - 1) = true
  · right; rw [ite_eq_left c2]; exact ⟨_, rfl, rfl⟩
  rw [ite_eq_right c2] at hbW ⊢
  rw [Prog.eval_bind]
  rw [Prog.log_bind] at hbW
  generalize hmb : (check (commits.getD j #[]) _ _ _ _).eval f = mb at hbW ⊢
  cases mb
  · right; exact ⟨_, rfl, rfl⟩
  left
  have hm' : ∀ r < j + 1, ∃ dims idx rows st,
      (check (commits.getD r #[]) dims idx rows st).eval f = true ∧
      ∀ e ∈ (check (commits.getD r #[]) dims idx rows st).log f, e ∈ W := by
    intro r hr
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
    · exact hm r hr
    · exact ⟨_, _, _, _, hmb, fun e he => hbW e (List.mem_append_left _ he)⟩
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rcases rest with _ | ⟨⟨lh, v⟩, rs'⟩
  · exact ⟨_, rfl, rfl, hm'⟩
  · by_cases hlh : (lh == logCur - logArityOf (steps[j]!)) = true
    · simp only [hlh, ite_true]; exact ⟨_, rfl, rfl, hm'⟩
    · simp only [hlh, ite_false, Bool.false_eq_true]; exact ⟨_, rfl, rfl, hm'⟩

/-- **An absorbed commit-phase root of shard `k` was created before the absorbing call.** -/
theorem friRoot_created_zk {k : ℕ} (hk : k < X.n) {r : ℕ} (hr : r < X.nR k)
    {A : List Fp} {c : Call X.π X.t A}
    (habs : Absorbs X.π (rootOf ((X.pf k).commitPhaseCommits.getD r #[])) c) :
    ∃ i, rootIdx (X.hist c.x) (rootOf ((X.pf k).commitPhaseCommits.getD r #[])) = some i := by
  obtain ⟨x', hx', hle⟩ := absorbs_before X habs
  obtain ⟨-, hacc, hlogT⟩ := pcs_acc X hk
  rw [zkPcsVerify_eq] at hacc
  have P := pcsVerifyZ_spec hidI hidS hacc
  obtain ⟨ro, folded, -, -, hvq, hvqW, -⟩ := P.query 0 (by decide)
  have hq0 : (X.pf k).queryProofs.getD 0 default ∈ (X.pf k).queryProofs := by
    have h0 : 0 < (X.pf k).queryProofs.size := by rw [P.num_queries]; decide
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0, Option.getD_some]
    exact Array.getElem_mem h0
  obtain ⟨dims, idx, rows, st, hacc', hlog⟩ :=
    verifyQueryWith_merkle hvq hvqW r (by rw [P.rounds_size _ hq0]; exact hr)
  unfold hidS at hacc' hlog
  obtain ⟨hm, hl⟩ := hidingMerkleVerify_inner hacc'
  rw [hl] at hlog
  exact created_of_merkle X.ht X.hnc hm (fun e he => hlogT e (hlog e he)) (saltDims_pos' _) hx' hle

end Calls

end Verifier.V4.Zk
