import Verifier.V4.Proof.Zk.Ipm.Main

/-!
# Adaptive ZK soundness: the prover chooses the opening

The ZK copy of `V4/Proof/Adaptive.lean`.  The prover `A : OracleComp St12 (ZkOpening ×
ByteArray)` outputs an opening of `com_F` and a certificate after querying the permutation;
the experiment recomputes the root from the opening and runs the real verifier on the encoded
statement (`experimentZk`).  The event bounded is "the opening does not open to an
unsatisfiable formula and the verifier accepts".  Pointwise in `π`: `experimentZk_run_of_bounded`
(below `T = 2^128`; above, the bound is trivial),
`experimentZk_bounded` pass to the reference verifier, `experimentZkV4_run`,
`experimentZkV4_trace` to the fixed-opening experiment at the opening chosen at `π`, where
`determZk` applies; the bad events depend on the history alone (`prob_bad_le_zk`).
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Ipm OracleComp Verifier Verifier.V4

/-- **Adaptive soundness of the sharded ZK verifier, in the ideal permutation model.** -/
theorem soundness_zk_adaptive_ipm (A : OracleComp St12 (ZkOpening × ByteArray)) (T : ℕ)
    (hT : (experimentZk A).Bounded T) :
    probPerm (fun π =>
      (∀ cnf, decodeSkeleton (A.run π).1 = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf)) ∧
        (experimentZk A).run π = true) ≤ T / 2 ^ 128 := by
  by_cases hbig : 2 ^ 128 ≤ T
  · refine (probPerm_le_one _).trans ?_
    rw [one_le_div (by positivity)]
    exact_mod_cast hbig
  refine (probPerm_mono ?_).trans (prob_bad_le_zk _ T (experimentZk_bounded hT) (by omega))
  rintro π ⟨hsat, hacc⟩
  by_contra hn
  simp only [not_or, not_not] at hn
  rw [experimentZk_run_of_bounded A π hT (by omega), experimentZkV4_run] at hacc
  rw [experimentZkV4_trace] at hn
  obtain ⟨cnf, hp, hu⟩ := determZk hacc hn.1 hn.2
  exact hsat cnf hp hu

/-- **The fixed-opening theorem is the adaptive one** for the prover that outputs the fixed
opening `o` with its certificate: the root computation, which `A` does not depend on, may run
after `A` (`Bounded.comm`, `run_comm`). -/
theorem soundness_zk_of_adaptive (o : ZkOpening)
    (hsat : ∀ cnf, decodeSkeleton o = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf))
    (A : OracleComp St12 ByteArray) (T : ℕ)
    (hT : (zkCommit oraclePerm12 o >>= fun root =>
      A >>= zkVerify oraclePerm12 (encodeFormulaCommitment ⟨o.logHeight, root⟩)).Bounded T) :
    probPerm (fun π => (zkCommit oraclePerm12 o >>= fun root =>
      A >>= zkVerify oraclePerm12 (encodeFormulaCommitment ⟨o.logHeight, root⟩)).run π = true) ≤
      T / 2 ^ 128 := by
  let A' : OracleComp St12 (ZkOpening × ByteArray) := A >>= fun c => Pure.pure (o, c)
  have heq : experimentZk A' = (A >>= fun c => zkCommit oraclePerm12 o >>= fun root =>
      zkVerify oraclePerm12 (encodeFormulaCommitment ⟨o.logHeight, root⟩) c) := by
    rw [experimentZk, bind_assoc]
    rfl
  have hb : (experimentZk A').Bounded T := by
    rw [heq]
    exact Bounded.comm
      (g := fun root c => zkVerify oraclePerm12 (encodeFormulaCommitment ⟨o.logHeight, root⟩) c) hT
  refine le_trans (probPerm_mono ?_) (soundness_zk_adaptive_ipm A' T hb)
  intro π hacc
  have hrun : A'.run π = (o, A.run π) := run_bind _ _ _
  refine ⟨by rw [hrun]; exact hsat, ?_⟩
  rw [heq, ← run_comm]
  exact hacc

end Verifier.V4.Zk
