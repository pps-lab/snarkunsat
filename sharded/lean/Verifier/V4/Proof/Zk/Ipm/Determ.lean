import Verifier.V4.Proof.Zk.Core
import Verifier.V4.Proof.Zk.Ipm.DetCalls
import Verifier.V4.Proof.Zk.Ipm.DetRounds
import Verifier.V4.Proof.Zk.Ipm.DetPcs

/-!
# The deterministic core of the sharded ZK soundness theorem

**`determZk`.**  If the fixed-opening experiment (`experimentZkFixed A o`: the prover, then the
reference verifier, which recomputes `com_F` from `o`) accepts against `π`, and on its trace no
fresh answer is a collision and no fresh forward call starts a bad chain
(`¬ HitsChainBad 42 chainBadZk`), then `o` opens to an unsatisfiable formula:
`decodeSkeleton o = some cnf` with `cnfOf cnf` unsatisfiable.

Outline (the non-ZK `Ipm/Determ.lean`, with the ZK changes): the
accepting run gives the setting `CtxZk` (`ctx_of_zk`).  Per shard: the challenge calls
(`shard_calls_zk`; five opening rounds in shard `0`, the randomization root before `ζ`), the
roots before them (`roots_before_zk`); the PCS half (`shard_pcs_zk`: `fri_good_zk`,
`pcs_sound_zk`, `not_far_zk` ⟹ `Close`, then `opens_oraclesOfZk`, and in shard `0`
`pre_rows_zk` — `com_F` binds the exhibited opening — and `inputBound_oraclesOfZk`); the IOP
rounds (`alpha_good_zk`, `zeta_good_zk`); the shared triple (`shared_call_zk`,
`shared_roots_before_zk`, `shared_good_zk`, with `γ`).  The run's checks
(`ZkAcceptRun.checks`) and `unsat_of_checks_zk` conclude.
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm OracleComp Verifier
open Verifier.V4 Verifier.Fri Verifier.V4.Fri

/-- The fixed-opening experiment returns the reference verifier's verdict against
`liftPerm12 π` on the prover's certificate. -/
theorem experimentZkFixed_run (A : OracleComp St12 ByteArray) (o : ZkOpening)
    (π : Equiv.Perm St12) :
    (experimentZkFixed A o).run π = (zkVerifyShardedProg o (A.run π)).eval (liftPerm12 π) := by
  rw [← Prog.run_runWith_oracle]
  show (A.bind (zkVerifySharded oraclePerm12 o)).run π = _
  induction A with
  | pure a => rfl
  | query q k ih => exact ih _

/-- The fixed-opening experiment's trace: the prover's queries, then the reference
verifier's calls. -/
theorem trace_experimentZkFixed (A : OracleComp St12 ByteArray) (o : ZkOpening)
    (π : Equiv.Perm St12) :
    (experimentZkFixed A o).trace π =
      A.trace π ++ ((zkVerifyShardedProg o (A.run π)).log (liftPerm12 π)).map logEntry12 := by
  rw [← Prog.trace_runWith_oracle]
  show (A.bind (zkVerifySharded oraclePerm12 o)).trace π = _
  induction A with
  | pure a => rfl
  | query q k ih => exact congrArg _ (ih _)

/-- A run that passes the checks has a shard (`zkShardSpecs` refuses an empty layout). -/
theorem ZkShardedRun.Checks.pos {r : ZkShardedRun} (hc : r.Checks) : 0 < r.shards.length := by
  have h := hc.specs
  rcases hs : r.shards with _ | ⟨a, l⟩
  · rw [hs] at h; simp [zkShardSpecs] at h
  · simp

/-- **The setting** of an accepting fixed-opening experiment. -/
theorem ctx_of_zk {o : ZkOpening} {A : OracleComp St12 ByteArray} {π : Equiv.Perm St12}
    (hacc : (experimentZkFixed A o).run π = true)
    (hnc : NoColl ((experimentZkFixed A o).trace π))
    (hc : ¬ HitsChainBad 42 chainBadZk π ((experimentZkFixed A o).trace π)) :
    ∃ X : CtxZk, X.o = o := by
  have hv : (zkVerifyShardedProg o (A.run π)).eval (liftPerm12 π) = true := by
    rw [experimentZkFixed_run] at hacc; exact hacc
  obtain ⟨R⟩ := zk_accept_run (liftPerm12 π) _ o (A.run π) (fun e he => he) hv
  refine ⟨⟨π, (experimentZkFixed A o).trace π, o, A.run π, _, R,
    fun e he => OracleComp.trace_edge π _ e he, hnc, hc, fun e he => ?_⟩, rfl⟩
  rw [trace_experimentZkFixed]
  exact List.mem_append_right _ (List.mem_map_of_mem he)

/-- **The PCS half, one ZK shard**: the canonical decodings open to the claimed values; in
shard `0`, T_input's decodings are the exhibited opening's skeleton. -/
theorem shard_pcs_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) (D : ShardCallsZk X k)
    (hR : RootsBeforeZk X k D) :
    ZkOpens (X.sh k) (X.ch k).zeta (X.O k) ∧ (k = 0 → InputBound X.o (X.O k)) := by
  rcases pcs_sound_zk X hk (fri_good_zk X hk D hR) with hfar | hclose
  · exact absurd hfar (not_far_zk X hk D hR)
  · refine ⟨opens_oraclesOfZk X hk hclose, fun h0 => ?_⟩
    subst h0
    exact inputBound_oraclesOfZk X hk hclose (pre_rows_zk X hk)

/-- **The deterministic core, in the setting.** -/
theorem determ_ctx_zk (X : CtxZk) :
    ∃ cnf, decodeSkeleton X.o = some cnf ∧ Std.Sat.CNF.Unsat (cnfOf cnf) := by
  have hshard : ∀ k < X.n, (ZkOpens (X.sh k) (X.ch k).zeta (X.O k) ∧
      (k = 0 → InputBound X.o (X.O k))) ∧
      AlphaRoundGoodZk (X.sh k).rowShape (X.O k).main (X.O k).pre (X.O k).perm (X.sh k).terminalK3
        (X.ch k).shared.alphaL.toK3 (X.ch k).shared.betaL.toK3 (X.ch k).shared.gamma.toK3
        (X.ch k).alpha.toK3 ∧
      ZetaRoundGoodZk (X.sh k).rowShape (X.O k).main (X.O k).pre (X.O k).perm (X.sh k).terminalK3
        (X.O k).quot (X.ch k).shared.alphaL.toK3 (X.ch k).shared.betaL.toK3
        (X.ch k).shared.gamma.toK3 (X.ch k).alpha.toK3 (X.ch k).zeta.toK3 := by
    intro k hk
    obtain ⟨D⟩ := shard_calls_zk X hk
    have hR := roots_before_zk X hk D
    exact ⟨shard_pcs_zk X hk D hR, alpha_good_zk X hk D hR, zeta_good_zk X hk D hR⟩
  obtain ⟨S⟩ := shared_call_zk X
  have hsh := shared_good_zk X S (shared_roots_before_zk X S)
  have hc := X.R.checks
  have hpos : 0 < X.n := hc.pos
  have hgood : X.R.run.Good X.O :=
    ⟨hsh, fun k hk => (hshard k hk).2.1, fun k hk => (hshard k hk).2.2⟩
  exact unsat_of_checks_zk X.R.run hc X.O (fun k hk => (hshard k hk).1.1) X.o rfl
    ((hshard 0 hpos).1.2 rfl) hgood

/-- **The deterministic core of the ZK theorem.** -/
theorem determZk {o : ZkOpening} {A : OracleComp St12 ByteArray} {π : Equiv.Perm St12}
    (hacc : (experimentZkFixed A o).run π = true)
    (hnc : NoColl ((experimentZkFixed A o).trace π))
    (hc : ¬ HitsChainBad 42 chainBadZk π ((experimentZkFixed A o).trace π)) :
    ∃ cnf, decodeSkeleton o = some cnf ∧ Std.Sat.CNF.Unsat (cnfOf cnf) := by
  obtain ⟨X, hX⟩ := ctx_of_zk hacc hnc hc
  rw [← hX]
  exact determ_ctx_zk X

end Verifier.V4.Zk
