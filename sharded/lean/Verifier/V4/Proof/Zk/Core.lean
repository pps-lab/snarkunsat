import Verifier.V4.Proof.Zk.LogUp
import Verifier.V4.Proof.Zk.Bridge

/-!
# The IOP half of the ZK theorem

`unsat_of_checks_zk` is the ZK analogue of `unsat_of_checks_v4` (`V4/Proof/Core.lean`): a run
passing every non-FRI check, whose claimed openings are the oracles' (`ZkOpens`), whose T_input
oracles interpolate the exhibited opening's skeleton (`InputBound`, in place of `PreHonest`), and
whose challenges are good (`ZkShardedRun.Good`), commits — through the opening — to an
unsatisfiable formula.  Proof: `idPoly_eval_zeta_zk` (OOD at `ζ` from `zkOodOK` and
`ZkOpens`, `quotientAt (db−1) 2`), `constraints_vanish_on_rows_zk` at the base heights (good
`ζ`, then good `α`), `airRowsOK_of_vanish_zk`, the masked terminals (`terminal_eq_sum_zk`,
`netZero_joint_zk` with `GammaRoundGood`), then `cnf_unsat_of_rowFactsZk`
(`Zk/Bridge.lean`).
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Polynomial Soundness.Model Verifier Verifier.V4

theorem zkTerminalSum_toK3 {pf : ZkBatchProof} {n : ℕ} (hsz : pf.lookupTerminals.size = n) :
    (zkTerminalSum pf).toK3 =
      ((List.range n).map fun i => ((pf.lookupTerminals[i]!).getD EF3.zero).toK3).sum := by
  unfold zkTerminalSum
  rw [EF3.toK3_sum, List.map_map]
  have : pf.lookupTerminals.toList = (List.range n).map fun i => pf.lookupTerminals[i]! := by
    apply List.ext_getElem
    · simp [hsz]
    · intro k h1 h2
      simp only [Array.length_toList] at h1
      simp [getElem!_pos pf.lookupTerminals k h1]
  rw [this, List.map_map]
  rfl

/-- The terminals of all ZK shards add to zero (`zkTerminalSum`, the verifier's last check). -/
theorem ZkShardedRun.terminals_dsum (r : ZkShardedRun) (hc : r.Checks) :
    dsum r.shards.length (fun k => (r.shard k).rowShape.airs.length)
      (fun k => (r.shard k).terminalK3) = 0 := by
  have h := hc.terminals
  rw [EF3.isZero_iff, EF3.toK3_sum, List.map_map, list_map_eq_range] at h
  rw [← h, dsum]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.mp hk
  simp only [Function.comp_apply]
  show _ = (zkTerminalSum (r.shard k).proof).toK3
  rw [zkTerminalSum_toK3 (zkShapeFactsIop_of (hc.shape _ (r.shard_mem hk'))).term_size]
  rfl

/-- **The IOP half of the ZK theorem.** -/
theorem unsat_of_checks_zk (r : ZkShardedRun) (hc : r.Checks) (O : ℕ → Oracles)
    (hO : ∀ k < r.shards.length, ZkOpens (r.shard k) (r.ch k).zeta (O k))
    (o : ZkOpening) (hlh : o.logHeight = r.fcom.logHeight) (hin : InputBound o (O 0))
    (hgood : r.Good O) :
    ∃ cnf, decodeSkeleton o = some cnf ∧ Std.Sat.CNF.Unsat (cnfOf cnf) := by
  have hshape : ∀ k < r.shards.length,
      zkShapeOK r.fcom.inputDb (r.shard k).spec (r.shard k).proof = true :=
    fun k hk => hc.shape _ (r.shard_mem hk)
  have hdb : ∀ k < r.shards.length, ∀ i < (r.shard k).rowShape.airs.length,
      (r.shard k).rowShape.db i ≤ 32 := fun k hk i hi => zk_tdb_le (hshape k hk) hi
  have hvan : ∀ k < r.shards.length, ∀ i < (r.shard k).rowShape.airs.length,
      ∀ j < 2 ^ (r.shard k).rowShape.db i, ∀ C ∈ zkConstraints ((r.shard k).rowShape.air i),
      (C.eval (polyAssignZk (O k) (r.shard k).rowShape (r.shard k).terminalK3 (r.ch k).toK3
        i)).eval (ι3 (ωF ((r.shard k).rowShape.db i) ^ j)) = 0 := by
    intro k hk
    refine constraints_vanish_on_rows_zk (O k) (r.shard k).rowShape (r.shard k).terminalK3
      (r.ch k).toK3 (hdb k hk) (fun i hi => ?_)
      ((goodAlphaZk_iff_round _ _ _ _).mpr (hgood.alpha k hk))
    exact hgood.zeta k hk i hi (idPoly_eval_zeta_zk (r.shard k) (r.ch k) (O k) (hO k hk)
      (hshape k hk) i hi (hc.ood k hk i hi))
  have hrows := fun k (hk : k < r.shards.length) =>
    airRowsOK_of_vanish_zk (O k) (r.shard k).rowShape (r.shard k).terminalK3 (r.ch k).toK3
      (w := (r.shard k).spec.withInput) rfl (hdb k hk) (hvan k hk)
  have hnet := netZero_joint_zk r.shards.length (fun k => (r.shard k).rowShape) O
    (fun k => (r.shard k).terminalK3) (fun k => (r.ch k).toK3) r.shared.alphaL.toK3
    r.shared.betaL.toK3 r.shared.gamma.toK3 (fun k => (r.shard k).spec.withInput)
    (fun _ _ => rfl) hdb
    (fun k hk => ⟨congrArg (fun s => s.alphaL.toK3) (hc.chShared k hk),
      congrArg (fun s => s.betaL.toK3) (hc.chShared k hk),
      congrArg (fun s => s.gamma.toK3) (hc.chShared k hk)⟩)
    hvan hgood.shared.1 hgood.shared.2 (r.terminals_dsum hc)
  exact cnf_unsat_of_rowFactsZk r O hc o hlh hin hrows hnet

end Verifier.V4.Zk
