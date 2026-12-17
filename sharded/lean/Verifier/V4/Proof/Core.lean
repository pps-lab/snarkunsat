import Verifier.V4.Proof.Bridge
import Verifier.V4.Proof.Ood
import Verifier.V4.Proof.LogUp

/-!
# The deterministic core of soundness for the sharded v4 verifier

**`unsat_of_checks_v4`.**  Let `r` be a sharded run that passes every check of
`verifyShardedProg` except the PCS (FRI) checks (`ShardedRun.Checks`).  Suppose that for
every shard there are committed polynomials `O k` whose values are the claimed openings
(`Opens`) and whose preprocessed part is honest (`PreHonest`), and that the challenges are
good (`ShardedRun.Good`): the **shared** LogUp pair for the lookup occurrences of all
shards jointly, and each shard's `α` and `ζ` for that shard.  Then the formula is
unsatisfiable.

Per shard: out-of-domain check + good `ζ` ⟹ `idPoly = 0`; good `α` ⟹ every constraint
vanishes on every row ⟹ `AirRowsOK`.  Across shards: the terminal sums of all shards add to
zero, each shard's terminals are its LogUp sum, and a good shared pair turns the vanishing
joint LogUp sum into `NetZero` of the joint occurrences.  Then the AIR half
(`cnf_unsat_of_rowFacts`, through the model's `main_theorem_sharded`).
-/

namespace Verifier.V4

open Polynomial

/-- The challenges of a sharded run are good for the oracles `O`: the shared LogUp pair
for all shards' lookup occurrences jointly, and each shard's `α` and `ζ`. -/
structure ShardedRun.Good (r : ShardedRun) (O : ℕ → Oracles) : Prop where
  logup : GoodLogUp (jointOccs r.shards.length (fun k => (r.shard k).shape) O)
    r.shared.1.toK3 r.shared.2.toK3
  alpha : ∀ k < r.shards.length,
    GoodAlpha (O k) (r.shard k).shape (r.shard k).terminalK3 (r.ch k).toK3
  zeta : ∀ k < r.shards.length,
    GoodZeta (O k) (r.shard k).shape (r.shard k).terminalK3 (r.ch k).toK3

theorem list_map_eq_range {α β : Type} [Inhabited α] (f : α → β) (l : List α) :
    l.map f = (List.range l.length).map fun k => f (l.getD k default) := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
    rfl

theorem terminalSum_toK3 {pf : BatchProof} {n : ℕ} (hsz : pf.lookupTerminals.size = n) :
    (terminalSum pf).toK3 =
      ((List.range n).map fun i => ((pf.lookupTerminals[i]!).getD EF3.zero).toK3).sum := by
  unfold terminalSum
  rw [EF3.toK3_sum, List.map_map]
  have : pf.lookupTerminals.toList = (List.range n).map fun i => pf.lookupTerminals[i]! := by
    apply List.ext_getElem
    · simp [hsz]
    · intro k h1 h2
      simp only [Array.length_toList] at h1
      simp [getElem!_pos pf.lookupTerminals k h1]
  rw [this, List.map_map]
  rfl

/-- **The deterministic core of soundness, sharded v4.** -/
theorem unsat_of_checks_v4 (r : ShardedRun) (hc : r.Checks) (O : ℕ → Oracles)
    (hO : ∀ k < r.shards.length, Opens (r.shard k) (r.ch k).zeta (O k))
    (hpre : ∀ k < r.shards.length, PreHonest r.cnf (r.shard k) (O k))
    (hgood : r.Good O) : Std.Sat.CNF.Unsat (cnfOf r.cnf) := by
  have hshape : ∀ k < r.shards.length, shapeOK r.cnf (r.shard k).spec (r.shard k).proof = true :=
    fun k hk => hc.shape _ (r.shard_mem hk)
  have hdb : ∀ k < r.shards.length, ∀ i < (r.shard k).shape.airs.length,
      (r.shard k).shape.db i ≤ 32 := fun k hk => (shapeFacts_of (hshape k hk)).db_le
  have hvan : ∀ k < r.shards.length, ∀ i < (r.shard k).shape.airs.length,
      ∀ j < 2 ^ (r.shard k).shape.db i, ∀ C ∈ ((r.shard k).shape.air i).constraints,
      (C.eval (polyAssign (O k) (r.shard k).shape (r.shard k).terminalK3 (r.ch k).toK3 i)).eval
        (ι3 (ωF ((r.shard k).shape.db i) ^ j)) = 0 := by
    intro k hk
    refine constraints_vanish_on_rows (O k) (r.shard k).shape (r.shard k).terminalK3
      (r.ch k).toK3 (hdb k hk) (fun i hi => ?_) (hgood.alpha k hk)
    exact hgood.zeta k hk i hi (idPoly_eval_zeta r.cnf (r.shard k) (r.ch k) (O k) (hO k hk)
      (hshape k hk) i hi (hc.ood k hk i hi))
  have hrows := fun k (hk : k < r.shards.length) =>
    airRowsOK_of_vanish (O k) (r.shard k).shape (r.shard k).terminalK3 (r.ch k).toK3
      (w := (r.shard k).spec.withInput) rfl (hdb k hk) (hvan k hk)
  -- the terminals of all shards add to zero
  have hsum : ((List.range r.shards.length).map fun k =>
      ((List.range (r.shard k).shape.airs.length).map (r.shard k).terminalK3).sum).sum = 0 := by
    have h := hc.terminals
    rw [EF3.isZero_iff, EF3.toK3_sum, List.map_map, list_map_eq_range] at h
    rw [← h]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    simp only [Function.comp_apply]
    show _ = (terminalSum (r.shard k).proof).toK3
    rw [terminalSum_toK3 (shapeFacts_of (hshape k hk')).term_size]
    rfl
  have hnet := netZero_joint r.shards.length (fun k => (r.shard k).shape) O
    (fun k => (r.shard k).terminalK3) (fun k => (r.ch k).toK3) r.shared.1.toK3 r.shared.2.toK3
    (fun k => (r.shard k).spec.withInput) (fun _ _ => rfl) hdb
    (fun k hk => ⟨congrArg EF3.toK3 (hc.chShared k hk).1, congrArg EF3.toK3 (hc.chShared k hk).2⟩)
    hvan hgood.logup hsum
  exact cnf_unsat_of_rowFacts r O hc hpre hrows hnet

/-- **The deterministic core, stated for the formula text.**  If the formula text parses to
the run's formula, every non-PCS check passes, every shard's openings are evaluations of
committed polynomials with honest preprocessed columns, and the challenges are good, then
the formula is unsatisfiable. -/
theorem unsat_of_checks_v4' (cnfText : String) (r : ShardedRun)
    (hparse : parseDimacs cnfText = some r.cnf) (hc : r.Checks) (O : ℕ → Oracles)
    (hO : ∀ k < r.shards.length, Opens (r.shard k) (r.ch k).zeta (O k))
    (hpre : ∀ k < r.shards.length, PreHonest r.cnf (r.shard k) (O k))
    (hgood : r.Good O) :
    ∃ cnf, parseDimacs cnfText = some cnf ∧ Std.Sat.CNF.Unsat (cnfOf cnf) :=
  ⟨r.cnf, hparse, unsat_of_checks_v4 r hc O hO hpre hgood⟩

end Verifier.V4
