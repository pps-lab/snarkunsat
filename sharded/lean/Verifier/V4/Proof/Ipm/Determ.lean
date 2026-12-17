import Verifier.V4.Proof.Ipm.DetCalls
import Verifier.V4.Proof.Ipm.DetShared
import Verifier.V4.Proof.Ipm.DetRoots
import Verifier.V4.Proof.Ipm.DetAlpha
import Verifier.V4.Proof.Ipm.DetZeta
import Verifier.V4.Proof.Ipm.DetFriAlpha
import Verifier.V4.Proof.Ipm.DetFriBeta
import Verifier.V4.Proof.Ipm.DetPow
import Verifier.V4.Proof.Ipm.DetPre
import Verifier.V4.Proof.Ipm.DetOracles
import Verifier.V4.Proof.Ipm.DetLogUp

/-!
# The deterministic core of the sharded v4 soundness theorem

**`determV4`.**  If the experiment accepts against `π`, and on its trace `t` no fresh answer is
a collision (`NoColl`) and no fresh forward call starts a bad chain
(`¬ HitsChainBad 42 chainBadV4`), then the formula is unsatisfiable.

Outline (`Ipm/Det*.lean`).  `trace_experimentV4` splits `t` into the
prover's queries and the verifier's log; the accepting run of `verifyShardedProg` gives the
setting `Ctx` (`ctx_of`): a `ShardedRun` with `r.Checks`.  Every challenge is read from the
outputs of a call of one of the verifier's duplex chains (`shard_calls`, `shared_call`), first
occurring as a fresh forward query whose history determines the absorbed blocks, hence the
round's data (`Ipm/Data.lean`, `batch_fields`, `batch_O`, `batch_ops`); the chain read by the
round is outside the round's (guarded) bad set (`not_bad`), and the roots the round reads were
created before it (`root_created`).  Per shard, the committed contents `X.C k` extracted at
each root's creation agree with every accepted Merkle check (`agrees_star`), so
`pcs_exec_v4` holds; the FRI challenges are good (`fri_alpha_good`, `fri_beta_good`), so
`pcs_sound_v4` gives: at most `3/4` of the indices pass — impossible, the proof-of-work chain
would be a query chain (`not_far`) — or the openings are `Close`, and the canonical decodings
`X.O k` open to the claimed values and interpolate the skeletons (`opens_oraclesOf`,
`preHonest_oraclesOf`, `pre_rows`).  The IOP challenges are good for them (`logup_good`,
`alpha_good`, `zeta_good`), so `ShardedRun.Good` holds (`good_iff_rounds`) and
`unsat_of_checks_v4'` concludes.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Soundness.Model

/-- **The setting** of an accepting experiment. -/
theorem ctx_of {cnfText : String} {A : OracleComp St12 ByteArray} {π : Equiv.Perm St12}
    (hacc : (experimentV4 A cnfText).run π = true)
    (hnc : NoColl ((experimentV4 A cnfText).trace π))
    (hc : ¬ HitsChainBad 42 chainBadV4 π ((experimentV4 A cnfText).trace π)) :
    ∃ X : Ctx, X.cnfText = cnfText := by
  have hv : (verifyShardedProg cnfText (A.run π)).eval (liftPerm12 π) = true := by
    rw [experimentV4_run] at hacc; exact hacc
  obtain ⟨R⟩ := accept_run (liftPerm12 π) _ cnfText (A.run π) (fun e he => he) hv
  refine ⟨⟨π, (experimentV4 A cnfText).trace π, cnfText, A.run π, _, R,
    fun e he => OracleComp.trace_edge π _ e he, hnc, hc, fun e he => ?_⟩, rfl⟩
  rw [trace_experimentV4]
  exact List.mem_append_right _ (List.mem_map_of_mem he)

/-- **The PCS half, one shard**: the canonical decodings open to the claimed values and
interpolate the public skeletons. -/
theorem shard_pcs (X : Ctx) {k : ℕ} (hk : k < X.n) (D : ShardCalls X k)
    (hR : RootsBefore X k D) :
    Opens (X.sh k) (X.ch k).zeta (X.O k) ∧ PreHonest X.R.run.cnf (X.sh k) (X.O k) := by
  have hS := X.shape hk
  have hacc := X.pcs_acc hk
  have hAg : (X.C k).Agrees (liftPerm12 X.π) (pcsLog (liftPerm12 X.π) (X.c k) (X.OC k) (X.pf k))
      (X.OC k) (X.pf k) :=
    agrees_star X.ht X.hnc hS (X.commits hk) _ _ (X.pcsLog_inT hk)
  have E := pcs_exec_v4 hS hacc (X.C k) hAg
  have hg : (X.P k).Good := ⟨fri_alpha_good X hk D hR E, fri_beta_good X hk D hR E⟩
  rcases pcs_sound_v4 hS hacc (X.C k) hAg hg with hfar | hclose
  · exact absurd hfar (not_far X hk D hR E)
  · have h32 : maxHeight (X.OC k) ≤ 32 := E.L_eq ▸ E.L_le
    obtain ⟨hin, hrng⟩ := pre_rows X hk
    exact ⟨opens_oraclesOf hS _ _ _ h32 hclose, preHonest_oraclesOf hS _ _ _ h32 hclose hin hrng⟩

/-- **The deterministic core, in the setting.** -/
theorem determ_ctx (X : Ctx) :
    ∃ cnf, parseDimacs X.cnfText = some cnf ∧ Std.Sat.CNF.Unsat (cnfOf cnf) := by
  have hshard : ∀ k < X.n, (Opens (X.sh k) (X.ch k).zeta (X.O k) ∧
      PreHonest X.R.run.cnf (X.sh k) (X.O k)) ∧
      AlphaRoundGood (X.sh k).shape (X.O k).main (X.O k).pre (X.O k).perm (X.sh k).terminalK3
        (X.ch k).alphaL.toK3 (X.ch k).betaL.toK3 (X.ch k).alpha.toK3 ∧
      ZetaRoundGood (X.sh k).shape (X.O k).main (X.O k).pre (X.O k).perm (X.sh k).terminalK3
        (X.O k).quot (X.ch k).alphaL.toK3 (X.ch k).betaL.toK3 (X.ch k).alpha.toK3
        (X.ch k).zeta.toK3 := by
    intro k hk
    obtain ⟨D⟩ := shard_calls X hk
    have hR := roots_before X hk D
    exact ⟨shard_pcs X hk D hR, alpha_good X hk D hR, zeta_good X hk D hR⟩
  obtain ⟨S⟩ := shared_call X
  have hlog := logup_good X S (shared_roots_before X S)
  have hO : ∀ k < X.R.run.shards.length, Opens (X.R.run.shard k) (X.R.run.ch k).zeta (X.O k) := by
    intro k hk
    rw [X.run_n] at hk
    rw [X.run_shard, X.run_ch]
    exact (hshard k hk).1.1
  have hpre : ∀ k < X.R.run.shards.length, PreHonest X.R.run.cnf (X.R.run.shard k) (X.O k) := by
    intro k hk
    rw [X.run_n] at hk
    rw [X.run_shard]
    exact (hshard k hk).1.2
  have hg : X.R.run.Good X.O := by
    rw [ShardedRun.good_iff_rounds]
    simp only [X.run_n, X.run_shard, X.run_ch]
    exact ⟨hlog, fun k hk => (hshard k hk).2.1, fun k hk => (hshard k hk).2.2⟩
  exact unsat_of_checks_v4' X.cnfText X.R.run X.R.hparse X.R.checks X.O hO hpre hg

/-- **The deterministic core.** -/
theorem determV4 {cnfText : String} {A : OracleComp St12 ByteArray} {π : Equiv.Perm St12}
    (hacc : (experimentV4 A cnfText).run π = true)
    (hnc : NoColl ((experimentV4 A cnfText).trace π))
    (hc : ¬ HitsChainBad 42 chainBadV4 π ((experimentV4 A cnfText).trace π)) :
    ∃ cnf, parseDimacs cnfText = some cnf ∧ Std.Sat.CNF.Unsat (cnfOf cnf) := by
  obtain ⟨X, hX⟩ := ctx_of hacc hnc hc
  rw [← hX]
  exact determ_ctx X

end Verifier.V4.Ipm
