import Verifier.V4.Proof.Ipm.Main
import Verifier.V4.Exec.FormulaCommitment

/-!
# Soundness with a one-time setup

`setup` followed by `verifyWithCommitment` (`V4/Exec/FormulaCommitment.lean`) is
`verifySharded` with the formula's preprocessed roots computed up front:

* `verifyWithCommitment_eval`: against any function,
  `verifyWithCommitmentProg (setupProg cnfText)` returns what `verifyShardedProg cnfText`
  returns (with one shard the rng-only root is no shard's root, `shardsOf_rng_irrel`);
* `bounded_transfer`: a query bound on setup-then-verify is one on `verifyShardedProg`, which
  makes the same calls on every path or fewer;
* `Bounded.comm`, `run_comm`: the setup, which the prover does not depend on, may run before
  the prover as well as after it;
* `soundness_commitment_ipm`: so the experiment
  `setup >>= fun com => A >>= verifyWithCommitment com` has the acceptance probability and
  query bound of `experimentV4`, and `soundness_sharded_ipm` bounds it.
-/

namespace Verifier.OracleComp

variable {D α β γ : Type}

/-- `bind` of a query. -/
theorem bind_query' (q : Query D) (k : D → OracleComp D α) (f : α → OracleComp D β) :
    (query q k >>= f) = query q fun y => k y >>= f := rfl

/-- `Bounded` passes from `x >>= f` to `x >>= g` when it passes from every `f a` to `g a`. -/
theorem Bounded.bind_congr {x : OracleComp D α} {f g : α → OracleComp D β} {n : ℕ}
    (hfg : ∀ a m, (f a).Bounded m → (g a).Bounded m) (h : (x >>= f).Bounded n) :
    (x >>= g).Bounded n := by
  induction x generalizing n with
  | pure a => exact hfg a n h
  | query q k ih =>
    rw [bind_query'] at h ⊢
    match n, h with
    | 0, h => exact h.elim
    | n + 1, h => exact fun y => ih y (h y)

/-- Dropping a computation whose result is unused keeps the bound. -/
theorem Bounded.of_bind_const [Nonempty D] {x : OracleComp D α} {y : OracleComp D β} {n : ℕ}
    (h : (x >>= fun _ => y).Bounded n) : y.Bounded n := by
  induction x generalizing n with
  | pure a => exact h
  | query q k ih =>
    rw [bind_query'] at h
    match n, h with
    | 0, h => exact h.elim
    | n + 1, h => exact (ih (Classical.arbitrary D) (h _)).mono (Nat.le_succ n)

/-- One query of the continuation, after `S`, moves in front of `S`. -/
theorem Bounded.pull [Nonempty D] {S : OracleComp D α} {q : Query D} {h : α → D → OracleComp D β}
    {n : ℕ} (hb : (S >>= fun k => query q (h k)).Bounded n) :
    ∃ m, n = m + 1 ∧ ∀ y, (S >>= fun k => h k y).Bounded m := by
  induction S generalizing n with
  | pure a =>
    match n, hb with
    | 0, hb => exact hb.elim
    | m + 1, hb => exact ⟨m, rfl, hb⟩
  | query q' k ih =>
    rw [bind_query'] at hb
    match n, hb with
    | 0, hb => exact hb.elim
    | m + 1, hb =>
      obtain ⟨m', rfl, -⟩ := ih (Classical.arbitrary D) (hb (Classical.arbitrary D))
      refine ⟨m' + 1, rfl, fun y z => ?_⟩
      obtain ⟨m'', hm, hz⟩ := ih z (hb z)
      obtain rfl : m' = m'' := by omega
      exact hz y

/-- A computation `S` that `A` does not depend on can run after `A` instead of before. -/
theorem Bounded.comm [Nonempty D] {S : OracleComp D α} {A : OracleComp D β}
    {g : α → β → OracleComp D γ} {n : ℕ} (h : (S >>= fun k => A >>= g k).Bounded n) :
    (A >>= fun c => S >>= fun k => g k c).Bounded n := by
  induction A generalizing n with
  | pure c => exact h
  | query q kA ih =>
    rw [bind_query']
    simp only [bind_query'] at h
    obtain ⟨m, rfl, hm⟩ := Bounded.pull h
    exact fun y => ih y (hm y)

/-- A deterministic computation `S` that `A` does not depend on returns the same, run before or
after `A`. -/
theorem run_comm (π : Equiv.Perm D) (S : OracleComp D α) (A : OracleComp D β)
    (g : α → β → OracleComp D γ) :
    (S >>= fun k => A >>= g k).run π = (A >>= fun c => S >>= fun k => g k c).run π := by
  simp only [run_bind]

end Verifier.OracleComp

namespace Verifier.V4

open OracleComp

/-- `shard_specs` places the input table in shard 0. -/
theorem shardSpecs_head_withInput {start : Nat} {idEnds : List Nat} {s : ShardSpec}
    {rest : List ShardSpec} (h : shardSpecs start idEnds = some (s :: rest)) :
    s.withInput = true := by
  unfold shardSpecs at h
  split_ifs at h
  match idEnds, h with
  | e :: es, h =>
    simp only [shardSpecs.go] at h
    split_ifs at h
    cases hg : shardSpecs.go (e + 1) (0 + 1) es with
    | none => simp [hg] at h
    | some r =>
      simp only [hg, Option.map_eq_map, Option.map_some, Option.some.injEq,
        List.cons.injEq] at h
      rw [← h.1]
      rfl

/-- With at most one shard, the rng-only root is no shard's root. -/
theorem shardsOf_rng_irrel {start : Nat} {idEnds : List Nat} {specs : List ShardSpec}
    (proofs : List BatchProof) (hs : shardSpecs start idEnds = some specs)
    (hlen : ¬ (specs.zip proofs).length > 1) (r1 r2 r2' : Digest) :
    Ipm.shardsOf (specs.zip proofs) r1 r2 = Ipm.shardsOf (specs.zip proofs) r1 r2' := by
  match specs, proofs, hs, hlen with
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | s :: rest, q :: qs, hs, hlen =>
    have hw := shardSpecs_head_withInput hs
    have hz : rest.zip qs = [] := by
      simp only [List.zip_cons_cons, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos,
        not_lt, Nat.le_zero, List.length_eq_zero_iff] at hlen
      exact hlen
    simp only [Ipm.shardsOf, List.zip_cons_cons, hz, List.map_cons, List.map_nil, hw, ite_true]
/-- The common tail of `verifyShardedProg` and `verifyWithCommitmentProg`: the shared
challenges, every shard's batch check, and the terminal sums. -/
def shardsTail (shards : List Shard) : Prog Bool := do
  let shared ← sharedChallenges shards
  let mut total := EF3.zero
  for sh in shards do
    let some t ← verifyBatchProg sh (some shared) | return false
    total := total + t
  return total.isZero

/-- **The query bound passes back** from setup-then-verify to `verifyShardedProg`: on every
path the latter makes the same calls, except that it skips the rng-only root for one shard
and makes no root calls at all when the formula or certificate checks fail. -/
theorem bounded_transfer (cnfText : String) (c : ByteArray) (n : ℕ)
    (h : ((setupProg cnfText >>= fun k => verifyWithCommitmentProg k c).runWith
      oraclePerm12).Bounded n) :
    ((verifyShardedProg cnfText c).runWith oraclePerm12).Bounded n := by
  unfold setupProg at h
  unfold verifyShardedProg
  rcases hp : parseDimacs cnfText with _ | cnf
  · exact trivial
  simp only [hp] at h
  by_cases hc : cnfOK cnf = true
  swap
  · simp only [hc, Bool.not_false, ite_true]; exact trivial
  simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, bind_assoc, pure_bind] at h ⊢
  unfold verifyWithCommitmentProg at h
  rcases hd : decodeSharded c with _ | certs
  · exact trivial
  simp only [hd] at h
  rcases hs : shardSpecs (firstDerivedId cnf) (certs.toList.map (·.idEnd)) with _ | specs
  · simp only [hs]; exact trivial
  simp only [hs, shapeOK] at h ⊢
  set pairs := specs.zip (certs.toList.map (·.proof)) with hpairs
  by_cases h1 : (pairs.all fun x => shapeOKDb (inputDb cnf) x.1 x.2) = true
  swap
  · simp only [h1, Bool.not_false, ite_true]; exact trivial
  simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
  by_cases h2 : (pairs.all fun x => commitsOK x.2) = true
  swap
  · simp only [h2, Bool.not_false, ite_true]; exact trivial
  simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
  by_cases h3 : crossBoundOK pairs = true
  swap
  · simp only [h3, Bool.not_false, ite_true]; exact trivial
  simp only [h3, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
  by_cases h4 : logupSizeOK pairs = true
  swap
  · simp only [h4, Bool.not_false, ite_true]; exact trivial
  simp only [h4, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
  replace h : ((preRootWithInput cnf >>= fun r1 => preRootRngOnly >>= fun r2 =>
      shardsTail (Ipm.shardsOf pairs r1 r2)).runWith oraclePerm12).Bounded n := h
  split_ifs with hlen
  · exact h
  · show ((preRootWithInput cnf >>= fun r1 => shardsTail (Ipm.shardsOf pairs r1 default)).runWith
      oraclePerm12).Bounded n
    rw [Prog.runWith_bind] at h ⊢
    refine Bounded.bind_congr (fun r1 m hb => ?_) h
    rw [Prog.runWith_bind] at hb
    have e : ∀ r2, Ipm.shardsOf pairs r1 r2 = Ipm.shardsOf pairs r1 default :=
      fun r2 => shardsOf_rng_irrel _ hs hlen r1 r2 default
    simp only [e] at hb
    exact Bounded.of_bind_const hb

/-- **Setup then verify returns what `verifyShardedProg` returns**, against any function. -/
theorem verifyWithCommitment_eval (f : S12 → S12) (cnfText : String) (c : ByteArray) :
    (verifyWithCommitmentProg ((setupProg cnfText).eval f) c).eval f =
      (verifyShardedProg cnfText c).eval f := by
  unfold setupProg verifyShardedProg
  rcases hp : parseDimacs cnfText with _ | cnf
  · rfl
  simp only []
  by_cases hc : cnfOK cnf = true
  swap
  · simp only [hc, Bool.not_false, ite_true]; rfl
  simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, Prog.eval_bind, Prog.eval_pure]
  unfold verifyWithCommitmentProg
  simp only []
  rcases hd : decodeSharded c with _ | certs
  · rfl
  simp only []
  rcases hs : shardSpecs (firstDerivedId cnf) (certs.toList.map (·.idEnd)) with _ | specs
  · simp only [hs]
  simp only [hs, shapeOK]
  set pairs := specs.zip (certs.toList.map (·.proof)) with hpairs
  by_cases h1 : (pairs.all fun x => shapeOKDb (inputDb cnf) x.1 x.2) = true
  swap
  · simp only [h1, Bool.not_false, ite_true]
  simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases h2 : (pairs.all fun x => commitsOK x.2) = true
  swap
  · simp only [h2, Bool.not_false, ite_true]
  simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases h3 : crossBoundOK pairs = true
  swap
  · simp only [h3, Bool.not_false, ite_true]
  simp only [h3, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases h4 : logupSizeOK pairs = true
  swap
  · simp only [h4, Bool.not_false, ite_true]
  simp only [h4, Bool.not_true, Bool.false_eq_true, ite_false]
  split_ifs with hlen
  · show (shardsTail (Ipm.shardsOf pairs ((preRootWithInput cnf).eval f)
        (preRootRngOnly.eval f))).eval f =
      (preRootWithInput cnf >>= fun rootIn => preRootRngOnly >>= fun rootRng =>
        shardsTail (Ipm.shardsOf pairs rootIn rootRng)).eval f
    simp only [Prog.eval_bind]
  · show (shardsTail (Ipm.shardsOf pairs ((preRootWithInput cnf).eval f)
        (preRootRngOnly.eval f))).eval f =
      (preRootWithInput cnf >>= fun rootIn => (pure default : Prog Digest) >>= fun rootRng =>
        shardsTail (Ipm.shardsOf pairs rootIn rootRng)).eval f
    simp only [Prog.eval_bind, Prog.eval_pure]
    rw [shardsOf_rng_irrel _ hs hlen _ _ default]

/-- The experiment of the headline: the setup, then the prover, then the verifier against the
setup's formula commitment, every permutation call answered by the oracle. -/
def experimentCommitment (A : OracleComp St12 ByteArray) (cnfText : String) :
    OracleComp St12 Bool :=
  setup oraclePerm12 cnfText >>= fun com => A >>= verifyWithCommitment oraclePerm12 com

theorem experimentCommitment_run (A : OracleComp St12 ByteArray) (cnfText : String)
    (π : Equiv.Perm St12) :
    (experimentCommitment A cnfText).run π = (experimentV4 A cnfText).run π := by
  show ((setupProg cnfText).runWith oraclePerm12 >>= fun com =>
    A >>= fun c => (verifyWithCommitmentProg com c).runWith oraclePerm12).run π = _
  rw [run_bind, Prog.run_runWith_oracle, run_bind, Prog.run_runWith_oracle, experimentV4_run]
  exact verifyWithCommitment_eval _ _ _

theorem experimentCommitment_bounded {A : OracleComp St12 ByteArray} {cnfText : String} {T : ℕ}
    (h : (experimentCommitment A cnfText).Bounded T) : (experimentV4 A cnfText).Bounded T := by
  have h' := Bounded.comm (g := fun com c => verifyWithCommitment oraclePerm12 com c) h
  refine Bounded.bind_congr (fun c m hc => bounded_transfer cnfText c m ?_) h'
  rw [Prog.runWith_bind]
  exact hc

namespace Ipm

/-- **Soundness with a one-time setup, in the ideal permutation model.** -/
theorem soundness_commitment_ipm (cnfText : String)
    (hsat : ∀ cnf, parseDimacs cnfText = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf))
    (A : OracleComp St12 ByteArray) (T : ℕ) (hT : (experimentCommitment A cnfText).Bounded T) :
    probPerm (fun π => (experimentCommitment A cnfText).run π = true) ≤ T / 2 ^ 128 := by
  have h := soundness_sharded_ipm cnfText hsat A T (experimentCommitment_bounded hT)
  unfold cheatProbV4 at h
  simpa only [experimentCommitment_run] using h

end Ipm

end Verifier.V4
