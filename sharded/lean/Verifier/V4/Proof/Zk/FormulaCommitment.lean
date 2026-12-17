import Verifier.V4.Proof.FormulaCommitment
import Verifier.V4.Proof.Zk.Model
import Verifier.V4.Proof.Zk.FormulaCommitmentAux

/-!
# The ZK experiment and its reference verifier

The experiment of the ZK headlines (`Spec/ZkMain.lean`) runs the prover, which outputs an
opening `o` of `com_F` and a certificate; recomputes the root `zkCommit oraclePerm12 o`; and
runs the real verifier `zkVerify` on the statement `encodeFormulaCommitment ⟨o.logHeight,
root⟩` and the certificate (`experimentZk`).  As `verifyWithCommitment` against
`verifyShardedProg` (`V4/Proof/FormulaCommitment.lean`), the proof works with a reference
program that computes the root *inside* the verifier, after the shape checks, as
`verifyShardedProg` computes its preprocessed roots (`zkVerifyShardedProg`):

* `zkVerify_eval_of_lt`: against `liftPerm12 π`, the real verifier on the encoded
  statement returns what `zkVerifyShardedProg o` returns, for `lh < 2^32` (the `.fcom`
  encoding round-trips for `lh ∈ [10, 30]` and the canonical root an oracle-answered program
  returns, `merkleRoot_canon`; outside that range both reject);
* there is no unconditional version: the `.fcom` `u32` truncates the log height, so for
  `lh ≥ 2^32` with `lh mod 2^32 ∈ [10, 30]` the reference rejects at once while the real
  verifier checks the certificate against `⟨lh mod 2^32, root⟩`; such an opening costs more
  than `2^128` calls to commit, which is why the headlines go through the bounded route below;
* `zk_bounded_transfer`: a query bound on root-then-verify is one on
  `zkVerifyShardedProg`, which makes the same calls on every path or fewer (none before the
  shape checks pass), for every root an oracle-answered `zkCommitProg` returns
  (`Bounded.bind_congr_of`, `zkCommit_allOut`);
* `experimentZk_run_of_bounded`, `experimentZk_bounded`: under a query bound `T < 2^128` the
  opening has `lh < 2^32` (its root makes `2^(lh+2)` calls, `zkCommit_log_ge`), so the
  experiment has the result and (at most) the calls of `experimentZkV4`, the prover followed
  by the reference verifier;
  `experimentZkV4_run`, `experimentZkV4_trace`: pointwise in `π`, that is the fixed-opening
  experiment `experimentZkFixed` at the opening the prover outputs at `π`.
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Verifier Verifier.V4 OracleComp

/-- **The reference ZK verifier**: `zkVerifyProg` with the statement recomputed from the
opening `o` (`zkCommitProg o`) after the shape checks, as `verifyShardedProg` recomputes its
preprocessed roots. -/
def zkVerifyShardedProg (o : ZkOpening) (certBytes : ByteArray) : Prog Bool := do
  if !(zkMinLogHeight ≤ o.logHeight && o.logHeight ≤ zkMaxLogHeight) then return false
  let some cert := decodeZkSharded certBytes | pure false
  if cert.formula.logHeight != o.logHeight then return false
  let proofs := cert.shards.toList.map (·.proof)
  let some specs := zkShardSpecs (2 ^ o.logHeight) (proofs.map (·.degreeBits))
    | pure false
  let pairs := specs.zip proofs
  if !pairs.all (fun (_, pf) => zkCommitsOK pf) then return false
  if !pairs.all (fun (s, pf) => zkShapeOK (o.logHeight + 1) s pf) then return false
  if !zkCrossBoundOK pairs then return false
  if !zkLogupSizeOK pairs then return false
  -- the statement, recomputed from the opening
  let root ← zkCommitProg o
  if cert.formula.root.words != root.words then return false
  let shards : List ZkShard := pairs.map fun (s, pf) =>
    ⟨s, pf, if s.withInput then some root else none⟩
  let shared ← zkSharedChallenges shards
  let mut total := EF3.zero
  for sh in shards do
    let some t ← zkVerifyBatchProg sh shared | return false
    total := total + t
  return total.isZero

/-- The reference ZK verifier, every call answered by `perm`. -/
@[specialize] def zkVerifySharded {m : Type → Type} [Monad m] (perm : S12 → m S12)
    (o : ZkOpening) (certBytes : ByteArray) : m Bool :=
  (zkVerifyShardedProg o certBytes).runWith perm

/-- **The experiment of the ZK headlines**: the prover outputs an opening and a certificate;
the root is recomputed from the opening; the real verifier checks the certificate against
the encoded statement. -/
def experimentZk (A : OracleComp St12 (ZkOpening × ByteArray)) : OracleComp St12 Bool :=
  A >>= fun p => zkCommit oraclePerm12 p.1 >>= fun root =>
    zkVerify oraclePerm12 (encodeFormulaCommitment ⟨p.1.logHeight, root⟩) p.2

/-- The experiment with the reference verifier. -/
def experimentZkV4 (A : OracleComp St12 (ZkOpening × ByteArray)) : OracleComp St12 Bool :=
  A >>= fun p => zkVerifySharded oraclePerm12 p.1 p.2

/-- The fixed-opening experiment with the reference verifier (the setting of `determZk`). -/
def experimentZkFixed (A : OracleComp St12 ByteArray) (o : ZkOpening) : OracleComp St12 Bool :=
  A >>= zkVerifySharded oraclePerm12 o

/-- `zkVerify_eval` for a log height the `.fcom` encoding's `u32` holds. -/
theorem zkVerify_eval_of_lt (π : Equiv.Perm St12) (o : ZkOpening) (c : ByteArray)
    (hlh : o.logHeight < 2 ^ 32) :
    (zkVerifyProg (encodeFormulaCommitment ⟨o.logHeight, (zkCommitProg o).eval (liftPerm12 π)⟩)
      c).eval (liftPerm12 π) = (zkVerifyShardedProg o c).eval (liftPerm12 π) := by
  set F := liftPerm12 π with hF
  set R := (zkCommitProg o).eval F with hR
  have hroot : DCanon R := zkCommit_eval_canon π o
  unfold zkVerifyProg zkVerifyShardedProg
  rw [decodeFormulaCommitment_encode_eq ⟨o.logHeight, R⟩ hlh hroot]
  by_cases hr : (zkMinLogHeight ≤ o.logHeight && o.logHeight ≤ zkMaxLogHeight) = true
  swap
  · simp only [hr, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  simp only [hr, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
  rcases hd : decodeZkSharded c with _ | cert
  · rfl
  simp only []
  by_cases hl : cert.formula.logHeight = o.logHeight
  swap
  · have hs : (⟨o.logHeight, R⟩ : ZkFormulaCommitment).same cert.formula = false := by
      simp [ZkFormulaCommitment.same, Ne.symm hl]
    have hb : (cert.formula.logHeight != o.logHeight) = true := by simp [hl]
    simp only [hs, hb, Bool.not_false, ite_true]
  have hb : (cert.formula.logHeight != o.logHeight) = false := by simp [hl]
  simp only [hb, Bool.false_eq_true, ite_false]
  by_cases hw : cert.formula.root.words = R.words
  swap
  · have hs : (⟨o.logHeight, R⟩ : ZkFormulaCommitment).same cert.formula = false := by
      simp [ZkFormulaCommitment.same, Ne.symm hw]
    have hw' : (cert.formula.root.words != R.words) = true := by simp [hw]
    simp only [hs, Bool.not_false, ite_true]
    split
    swap
    · rfl
    split_ifs
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [Prog.eval_bind, ← hR]
      simp only [hw', ite_true]
  have hs : (⟨o.logHeight, R⟩ : ZkFormulaCommitment).same cert.formula = true := by
    simp [ZkFormulaCommitment.same, hl, hw]
  have hw' : (cert.formula.root.words != R.words) = false := by simp [hw]
  simp only [hs, Bool.not_true, Bool.false_eq_true, ite_false]
  rcases hsp : zkShardSpecs (2 ^ o.logHeight)
      ((cert.shards.toList.map (·.proof)).map (·.degreeBits)) with _ | specs
  · simp only [hsp]
  simp only [hsp]
  split_ifs <;> first
    | rfl
    | (exfalso; rename_i a b _ _; exact b a)
    | (exfalso; rename_i a _ _ b; exact a b)
    | (rw [Prog.eval_bind F (zkCommitProg o), ← hR]
       simp only [hw', Bool.false_eq_true, ite_false]
       rfl)

/-- **The query bound passes back** from root-then-verify to the reference verifier
(as `bounded_transfer`). -/
theorem zk_bounded_transfer (o : ZkOpening) (c : ByteArray) (n : ℕ)
    (h : ((zkCommitProg o >>= fun root =>
      zkVerifyProg (encodeFormulaCommitment ⟨o.logHeight, root⟩) c).runWith oraclePerm12).Bounded n) :
    ((zkVerifyShardedProg o c).runWith oraclePerm12).Bounded n := by
  unfold zkVerifyShardedProg
  by_cases hr : (zkMinLogHeight ≤ o.logHeight && o.logHeight ≤ zkMaxLogHeight) = true
  swap
  · simp only [hr, Bool.not_false, ite_true]
    exact trivial
  have hlh : o.logHeight < 2 ^ 32 := by
    have h30 : o.logHeight ≤ zkMaxLogHeight := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      exact hr.2
    simp only [zkMaxLogHeight] at h30
    omega
  simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false]
  rcases hd : decodeZkSharded c with _ | cert
  · exact trivial
  simp only []
  by_cases hl : cert.formula.logHeight = o.logHeight
  swap
  · have hb : (cert.formula.logHeight != o.logHeight) = true := by simp [hl]
    simp only [hb, ite_true]
    exact trivial
  have hb : (cert.formula.logHeight != o.logHeight) = false := by simp [hl]
  simp only [hb, Bool.false_eq_true, ite_false]
  rcases hsp : zkShardSpecs (2 ^ o.logHeight)
      ((cert.shards.toList.map (·.proof)).map (·.degreeBits)) with _ | specs
  · simp only [hsp]
    exact trivial
  simp only [hsp]
  set pairs := specs.zip (cert.shards.toList.map (·.proof)) with hpairs
  by_cases h1 : (pairs.all fun x => zkCommitsOK x.2) = true
  swap
  · simp only [h1, Bool.not_false, ite_true]; exact trivial
  simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases h2 : (pairs.all fun x => zkShapeOK (o.logHeight + 1) x.1 x.2) = true
  swap
  · simp only [h2, Bool.not_false, ite_true]; exact trivial
  simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases h3 : zkCrossBoundOK pairs = true
  swap
  · simp only [h3, Bool.not_false, ite_true]; exact trivial
  simp only [h3, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases h4 : zkLogupSizeOK pairs = true
  swap
  · simp only [h4, Bool.not_false, ite_true]; exact trivial
  simp only [h4, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [Prog.runWith_bind] at h ⊢
  refine Bounded.bind_congr_of (zkCommit_allOut o) (fun root m hroot hb' => ?_) h
  by_cases hw : cert.formula.root.words = root.words
  swap
  · have hw' : (cert.formula.root.words != root.words) = true := by simp [hw]
    simp only [hw', ite_true]
    exact trivial
  have hw' : (cert.formula.root.words != root.words) = false := by simp [hw]
  simp only [hw', Bool.false_eq_true, ite_false]
  unfold zkVerifyProg at hb'
  rw [decodeFormulaCommitment_encode_eq ⟨o.logHeight, root⟩ hlh hroot] at hb'
  have hs : (⟨o.logHeight, root⟩ : ZkFormulaCommitment).same cert.formula = true := by
    simp [ZkFormulaCommitment.same, hl, hw]
  simp only [hr, ite_true, hd, hs, Bool.not_true, Bool.false_eq_true, ite_false] at hb'
  simp only [hsp, ← hpairs] at hb'
  have h2' : (pairs.all fun x => zkShapeOK (⟨o.logHeight, root⟩ : ZkFormulaCommitment).inputDb
      x.1 x.2) = true := h2
  simp only [h1, h2', h3, h4, Bool.not_true, Bool.false_eq_true, ite_false] at hb'
  exact hb'


/-- Under a query bound below `2^128`, the opening the prover outputs has a log height the
`.fcom` `u32` holds: the root's calls (`2^(lh + 2)`, `zkCommit_log_ge`) are counted. -/
theorem experimentZk_logHeight_lt (A : OracleComp St12 (ZkOpening × ByteArray))
    (π : Equiv.Perm St12) {T : ℕ} (hT : (experimentZk A).Bounded T) (hT' : T < 2 ^ 128) :
    (A.run π).1.logHeight < 2 ^ 32 := by
  have hl := trace_length_le hT π
  unfold experimentZk zkCommit at hl
  rw [trace_bind, trace_bind, Prog.trace_runWith_oracle] at hl
  simp only [List.length_append, List.length_map] at hl
  have h1 := zkCommit_log_ge (liftPerm12 π) (A.run π).1
  have h2 : 2 ^ ((A.run π).1.logHeight + 2) < 2 ^ 128 := by omega
  have h3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
  omega

/-- **The experiment returns what the reference experiment returns**, under a query bound
below `2^128` (`zkVerify_eval_of_lt` at the opening the prover outputs). -/
theorem experimentZk_run_of_bounded (A : OracleComp St12 (ZkOpening × ByteArray))
    (π : Equiv.Perm St12) {T : ℕ} (hT : (experimentZk A).Bounded T) (hT' : T < 2 ^ 128) :
    (experimentZk A).run π = (experimentZkV4 A).run π := by
  have hlh := experimentZk_logHeight_lt A π hT hT'
  unfold experimentZk experimentZkV4 zkCommit zkVerify zkVerifySharded
  simp only [run_bind, Prog.run_runWith_oracle]
  exact zkVerify_eval_of_lt π _ _ hlh

theorem experimentZk_bounded {A : OracleComp St12 (ZkOpening × ByteArray)} {T : ℕ}
    (h : (experimentZk A).Bounded T) : (experimentZkV4 A).Bounded T :=
  Bounded.bind_congr (fun p m hp => zk_bounded_transfer p.1 p.2 m (by
    rw [Prog.runWith_bind]
    exact hp)) h

/-- At `π`, the adaptive experiment returns what the fixed-opening experiment returns for the
opening the prover outputs at `π`. -/
theorem experimentZkV4_run (A : OracleComp St12 (ZkOpening × ByteArray)) (π : Equiv.Perm St12) :
    (experimentZkV4 A).run π =
      (experimentZkFixed (A >>= fun p => Pure.pure p.2) (A.run π).1).run π := by
  unfold experimentZkV4 experimentZkFixed
  rw [run_bind, run_bind, run_bind]
  rfl

/-- At `π`, the adaptive experiment makes the queries of the fixed-opening experiment for the
opening the prover outputs at `π`, in the same order. -/
theorem experimentZkV4_trace (A : OracleComp St12 (ZkOpening × ByteArray))
    (π : Equiv.Perm St12) :
    (experimentZkV4 A).trace π =
      (experimentZkFixed (A >>= fun p => Pure.pure p.2) (A.run π).1).trace π := by
  unfold experimentZkV4 experimentZkFixed
  rw [trace_bind, trace_bind, trace_bind, run_bind]
  show _ = _ ++ [] ++ _
  rw [List.append_nil]
  rfl

end Verifier.V4.Zk
