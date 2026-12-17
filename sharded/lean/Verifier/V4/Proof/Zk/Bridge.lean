import Verifier.V4.Proof.Zk.Model
import Verifier.V4.Proof.Zk.BridgeZk

/-!
# The AIR half of the ZK theorem

`cnf_unsat_of_rowFactsZk` is the ZK analogue of `cnf_unsat_of_rowFacts` (`V4/Proof/Bridge.lean`):
traces satisfying the ZK AIRs row by row (at the base heights, `ZkShard.rowShape`), whose buses
balance jointly, and whose T_input preprocessed polynomials interpolate the opening's skeleton,
spell — through I1'–I8' (I8' `lit · inv = is_real`: every real literal is a nonzero field
element, decoded canonically) and the ANCHOR bus (the three anchored line tables start at
`n + 1`) — a canonical skeleton (`decodeSkeleton o = some cnf`) whose formula the line tables
refute (`Soundness.V4.Private.main_theorem_private`: private shard boundaries, the layout
derived from the declared table heights, `ZkShardedRun.layout`).  The
non-ZK `PreHonest` layer is replaced by `InputBound`; the degree-2 forms by `Zk/BridgeForms.lean`.
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Polynomial Soundness.Model Verifier Verifier.V4

/-- The skeleton cell `c < 7` of `skelRow j`, in `Fp`, is the committed cell. -/
theorem skelRow_getD_cast (o : ZkOpening) (j c : ℕ) (hc : c < 7) :
    (((o.skelRow j).getD c 0 : ℕ) : Fp) = (o.cell (2 * j) c).toF := by
  have : (o.skelRow j).getD c 0 = (o.cell (2 * j) c).canon.toNat := by
    simp [ZkOpening.skelRow, Array.getD_eq_getD_getElem?, zkSkelWidth, hc]
  rw [this, FE.canon_toNat', ZMod.natCast_zmod_val]

/-- **The AIR half of the ZK theorem.**  The hypotheses are `ZkRowFacts` at the
oracles' cells (`Zk/BridgeZk.lean`), whose `cnf_unsat_of_zkRowFacts` and
`decodeSkeleton_some_ofZk` conclude. -/
theorem cnf_unsat_of_rowFactsZk (r : ZkShardedRun) (O : ℕ → Oracles) (hc : r.Checks)
    (o : ZkOpening) (hlh : o.logHeight = r.fcom.logHeight) (hin : InputBound o (O 0))
    (hrows : ∀ k < r.shards.length, ∀ i < (r.shard k).numInst,
      AirRowsOK ((r.shard k).rowShape.air i) (2 ^ (r.shard k).rowShape.db i)
        (mainCell (O k) (r.shard k).rowShape i) (preCell (O k) (r.shard k).rowShape i)
        ((r.shard k).pubF i))
    (hnet : NetZero (jointOccs r.shards.length (fun k => (r.shard k).rowShape) O)) :
    ∃ cnf, decodeSkeleton o = some cnf ∧ Std.Sat.CNF.Unsat (cnfOf cnf) := by
  -- T_input's true log-height is the opening's
  have hpos := (ZkShardedRun.layout hc.specs).1
  have hw0 : (r.shard 0).spec.withInput = true :=
    (((ZkShardedRun.layout hc.specs).2.1 0 hpos).2.2).mpr rfl
  have hdb : (r.shard 0).tdb 0 = o.logHeight := by
    have := (zkShapeFacts_of (hc.shape _ (r.shard_mem hpos))).db_input hw0
    unfold ZkShard.tdb ZkShard.db; rw [this, ZkFormulaCommitment.inputDb, hlh]; rfl
  have h : ZkRowFacts r o (fun k => mainCell (O k) (r.shard k).rowShape)
      (fun k => preCell (O k) (r.shard k).rowShape) :=
    { checks := hc
      logHeight := hlh
      skeleton := fun j hj c hc' => by
        show ((O 0).pre 0 c).eval (ωF ((r.shard 0).tdb 0) ^ j) = _
        rw [hdb, hin j hj c hc', skelRow_getD_cast o j c hc']
      rows := hrows
      net := hnet }
  obtain ⟨cnf, hdec⟩ := decodeSkeleton_some_ofZk h
  exact ⟨cnf, hdec, cnf_unsat_of_zkRowFacts h hdec⟩

end Verifier.V4.Zk
