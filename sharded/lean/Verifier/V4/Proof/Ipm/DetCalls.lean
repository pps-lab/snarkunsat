import Verifier.V4.Proof.Ipm.DetBatchCalls
import Verifier.V4.Proof.Ipm.DetPcsCalls

/-!
# Det step: all challenge calls of a shard (assembly)

`shard_calls`: `batch_calls` (the transcript) followed by `pcs_calls` (the PCS check, started
from the transcript's final ghost state) give `ShardCalls X k`.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp

/-- **Every challenge call of shard `k`.** -/
theorem shard_calls (X : Ctx) {k : ℕ} (hk : k < X.n) : Nonempty (ShardCalls X k) := by
  obtain ⟨B⟩ := batch_calls X hk
  obtain ⟨Q⟩ := pcs_calls X hk B.inv B.total B.zeta.inT
  exact ⟨{ alpha := B.alpha, zeta := B.zeta, fri := Q.fri, beta := Q.beta, pow := Q.pow
           zeta_after := B.zeta_after, fri_after := Q.fri_after, beta_after := Q.beta_after
           pow_after := Q.pow_after, alpha_eq := B.alpha_eq, zeta_eq := B.zeta_eq
           fri_eq := Q.fri_eq, beta_eq := Q.beta_eq, pow_eq := Q.pow_eq, idx_eq := Q.idx_eq
           absIn := B.absIn, absQuot := B.absQuot, absFri := Q.absFri }⟩

end Verifier.V4.Ipm
