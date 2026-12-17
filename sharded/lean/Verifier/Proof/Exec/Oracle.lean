import Verifier.Spec.Ideal
import Verifier.Proof.Exec.Prog
import Verifier.Proof.GoldilocksSpec

/-!
# The verifier against the oracle

`experiment A cnfText = A >>= verify oraclePerm cnfText` is the soundness experiment of
`verify` (the sharded analogue is in `V4/`): the prover `A` outputs a certificate, and the
verifier checks it, every permutation call becoming one forward query to the oracle.  When the oracle is `π`, the result is
that of the verifier run against the plain function `liftPerm π` (`run_runWith_oracle`), for
the verifier and for each of its parts (`verifyWith_run`, `prepareWith_run`, …).  In
particular the experiment's result is the verifier's result on the prover's certificate,
both read against `π` (`experiment_run`).

Also: canonical words denote what they encode (`FE.toF_ofF`, `S8.toSt_ofSt`).
-/

namespace Verifier

open OracleComp

/-- The permutation the verifier sees when the oracle is `π`. -/
def liftPerm (π : Equiv.Perm St) : S8 → S8 := fun s => S8.ofSt (π s.toSt)

/-- **The experiment**: the prover `A` computes a certificate with
oracle access to the permutation (and its inverse); the verifier then checks it against the
formula `cnfText`, its permutation calls answered by the same oracle. -/
def experiment (A : OracleComp St ByteArray) (cnfText : String) : OracleComp St Bool :=
  A >>= verify oraclePerm cnfText

/-! ## Words and states -/

@[simp] theorem FE.toF_ofF (a : Fp) : (FE.ofF a).toF = a := by
  simp [FE.ofF, FE.toF_ofNat]

@[simp] theorem S8.toSt_ofSt (y : St) : (S8.ofSt y).toSt = y := by
  funext i
  fin_cases i <;> simp [S8.toSt, S8.ofSt, S8.get]

theorem liftPerm_apply (π : Equiv.Perm St) (s : S8) : liftPerm π s = S8.ofSt (π s.toSt) := rfl

@[simp] theorem toSt_liftPerm (π : Equiv.Perm St) (s : S8) :
    (liftPerm π s).toSt = π s.toSt := by
  simp [liftPerm_apply]

/-! ## One call -/

/-- An oracle call is a single forward query. -/
theorem oraclePerm_eq (s : S8) :
    oraclePerm s = OracleComp.query (.fwd s.toSt) fun y => OracleComp.pure (S8.ofSt y) := rfl

theorem oraclePerm_bind {β : Type} (s : S8) (g : S8 → OracleComp St β) :
    oraclePerm s >>= g = OracleComp.query (.fwd s.toSt) fun y => g (S8.ofSt y) := rfl

@[simp] theorem run_oraclePerm (π : Equiv.Perm St) (s : S8) :
    (oraclePerm s).run π = liftPerm π s := rfl

/-! ## Programs -/

/-- **Running against the oracle `π` is running against `liftPerm π`.** -/
theorem Prog.run_runWith_oracle {α : Type} (π : Equiv.Perm St) (P : Prog α) :
    (P.runWith oraclePerm).run π = P.eval (liftPerm π) := by
  induction P with
  | pure a => rfl
  | call s k ih => exact ih (liftPerm π s)

/-- **The verifier against the oracle `π`** is the verifier against `liftPerm π`. -/
theorem verifyWith_run (π : Equiv.Perm St) (cnfText : String) (certBytes : ByteArray) :
    (verify oraclePerm cnfText certBytes).run π =
      verify (m := Id) (liftPerm π) cnfText certBytes :=
  Prog.run_runWith_oracle π _

theorem prepareWith_run (π : Equiv.Perm St) (cnfText : String) (certBytes : ByteArray) :
    (prepareWith oraclePerm cnfText certBytes).run π =
      prepareWith (m := Id) (liftPerm π) cnfText certBytes :=
  Prog.run_runWith_oracle π _

theorem Run.challengerAtZetaWith_run (π : Equiv.Perm St) (r : Run) :
    (r.challengerAtZetaWith oraclePerm).run π = r.challengerAtZetaWith (m := Id) (liftPerm π) :=
  Prog.run_runWith_oracle π _

theorem Run.pcsOKWith_run (π : Equiv.Perm St) (r : Run) :
    (r.pcsOKWith oraclePerm).run π = r.pcsOKWith (m := Id) (liftPerm π) :=
  Prog.run_runWith_oracle π _

theorem hashList_run (π : Equiv.Perm St) (xs : List FE) :
    ((hashList xs).runWith oraclePerm).run π = (hashList xs).eval (liftPerm π) :=
  Prog.run_runWith_oracle π _

theorem compress_run (π : Equiv.Perm St) (l r : Digest) :
    ((compress l r).runWith oraclePerm).run π = (compress l r).eval (liftPerm π) :=
  Prog.run_runWith_oracle π _

theorem merkleVerify_run (π : Equiv.Perm St) (commit : Array Digest) (dims : List (Nat × Nat))
    (index : Nat) (rows : Array (Array FE)) (path : Array Digest) :
    ((merkleVerify commit dims index rows path).runWith oraclePerm).run π =
      (merkleVerify commit dims index rows path).eval (liftPerm π) :=
  Prog.run_runWith_oracle π _

theorem merkleRoot_run (π : Equiv.Perm St) (mats : List (Array (Array FE))) :
    ((merkleRoot mats).runWith oraclePerm).run π = (merkleRoot mats).eval (liftPerm π) :=
  Prog.run_runWith_oracle π _

theorem transcript_run (π : Equiv.Perm St) (pub : Publics) (pf : BatchProof) (preRoot : Digest)
    (c : Challenger) :
    (((transcript pub pf preRoot).run c).runWith oraclePerm).run π =
      ((transcript pub pf preRoot).run c).eval (liftPerm π) :=
  Prog.run_runWith_oracle π _

theorem pcsVerify_run (π : Equiv.Perm St) (rounds : List RoundClaim) (proof : FriProof)
    (c : Challenger) :
    (((pcsVerify rounds proof).run c).runWith oraclePerm).run π =
      ((pcsVerify rounds proof).run c).eval (liftPerm π) :=
  Prog.run_runWith_oracle π _

/-! ## The experiment -/

/-- **The experiment's result**: the verifier, against `liftPerm π`, on the certificate the
prover outputs against `π`. -/
theorem experiment_run (A : OracleComp St ByteArray) (cnfText : String) (π : Equiv.Perm St) :
    (experiment A cnfText).run π = verify (m := Id) (liftPerm π) cnfText (A.run π) := by
  rw [← verifyWith_run]
  show (A.bind (verify oraclePerm cnfText)).run π = _
  induction A with
  | pure a => rfl
  | query q k ih => exact ih _

end Verifier
