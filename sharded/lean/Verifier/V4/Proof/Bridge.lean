import Verifier.V4.Proof.BridgeBus
import Verifier.V4.Proof.BridgeInput
import Verifier.V4.Proof.BridgeLayout
import Verifier.Proof.BridgeCnf

/-!
# From the shards' rows to the model's `ValidShardedTrace`: the AIR half

`validShardedTrace_of`: if a sharded run passes the non-PCS checks (`ShardedRun.Checks`),
every shard's preprocessed polynomials are honest (`PreHonest`), every instance of every
shard satisfies its AIR row by row on the trace its oracles determine (`AirRowsOK`), and
the joint lookup occurrences of all shards balance (`NetZero`), then the trace `traceOf r O`
— the shards' segments with the publics `shardSpecs` derived — is a `ValidShardedTrace` of
the sharded model (`Soundness.V4.Model`) for the formula, with `n = #clauses` and terminal line `id_end(last) − 1`.

`cnf_unsat_of_rowFacts` then applies `main_theorem_sharded` and transfers `Unsat` to the
core `Std.Sat.CNF` (`unsat_iff_cnf_unsat`).
-/

namespace Verifier.V4

open Soundness.Model (F goldilocks)
open Soundness.V4.Model (ShardedTrace ValidShardedTrace shardStart)

/-- The trace of the sharded model a sharded run and its oracles determine. -/
noncomputable def traceOf (r : ShardedRun) (O : ℕ → Oracles) : ShardedTrace where
  numSegs := r.shards.length
  seg k := shardSeg (r.shard k).shape (O k) (r.shard k).spec.withInput
    (r.shard k).spec.idStart (r.shard k).spec.idEnd (r.shard k).spec.isFinal
  idEnds k := (r.shard k).spec.idEnd - 1

/-- The number of derived lines: the last shard's `id_end`, shifted, minus `n`. -/
def ShardedRun.numLines (r : ShardedRun) : ℕ :=
  (r.shard (r.shards.length - 1)).spec.idEnd - 1 - r.cnf.clauses.size

theorem ShardedRun.shard_mem (r : ShardedRun) {k : ℕ} (hk : k < r.shards.length) :
    r.shard k ∈ r.shards := by
  rw [ShardedRun.shard, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact List.getElem_mem hk

/-- The layout of a run, shard by shard. -/
theorem ShardedRun.layout {r : ShardedRun}
    (h : shardSpecs (firstDerivedId r.cnf) (r.shards.map (·.spec.idEnd)) =
      some (r.shards.map (·.spec))) :
    0 < r.shards.length ∧ ∀ k < r.shards.length,
      (r.shard k).spec.idStart =
        (if k = 0 then firstDerivedId r.cnf else (r.shard (k - 1)).spec.idEnd + 1) ∧
      ((r.shard k).spec.isFinal = true ↔ k + 1 = r.shards.length) ∧
      ((r.shard k).spec.withInput = true ↔ k = 0) ∧
      (r.shard k).spec.idEnd < maxId ∧ (r.shard k).spec.idStart ≤ (r.shard k).spec.idEnd ∧
      firstDerivedId r.cnf ≤ (r.shard k).spec.idStart := by
  obtain ⟨hpos, -, hk⟩ := shardSpecs_spec h
  simp only [List.length_map] at hpos hk
  refine ⟨hpos, fun k hkl => ?_⟩
  obtain ⟨s, hs, h1, h2, h3, h4, h5, h6, h7⟩ := hk k hkl
  have hsk : s = (r.shard k).spec := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hkl] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    rw [← hs, ShardedRun.shard, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
    rfl
  have hes : ∀ j < r.shards.length,
      (r.shards.map (·.spec.idEnd)).getD j 0 = (r.shard j).spec.idEnd := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      ShardedRun.shard, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  subst hsk
  refine ⟨?_, h3, h4, h5, h6, h7⟩
  rw [h1, startOf]
  split_ifs with h0
  · rfl
  · rw [hes (k - 1) (by omega)]

theorem pow_le_32' {k : ℕ} (h : k ≤ 32) : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) h

theorem goldilocks_eq : goldilocks = 18446744069414584321 := by
  unfold goldilocks; norm_num

theorem natCast_sub_one {e : ℕ} (he : 1 ≤ e) : ((e - 1 : ℕ) : F) = (e : F) - 1 := by
  rw [Nat.cast_sub he, Nat.cast_one]

/-- **The AIR half of the v4 soundness proof.** -/
theorem validShardedTrace_of (r : ShardedRun) (O : ℕ → Oracles) (hc : r.Checks)
    (hpre : ∀ k < r.shards.length, PreHonest r.cnf (r.shard k) (O k))
    (hrows : ∀ k < r.shards.length, ∀ i < (r.shard k).numInst,
      AirRowsOK ((r.shard k).shape.air i) (2 ^ (r.shard k).db i)
        (mainCell (O k) (r.shard k).shape i) (preCell (O k) (r.shard k).shape i)
        ((r.shard k).pubF i))
    (hnet : NetZero (jointOccs r.shards.length (fun k => (r.shard k).shape) O)) :
    ValidShardedTrace (maxVar r.cnf) r.cnf.clauses.size r.numLines (formulaOf r.cnf)
      (traceOf r O) := by
  obtain ⟨hpos, hlay⟩ := ShardedRun.layout hc.specs
  have hwf := cnfWF_of_ok hc.cnfOK
  have hS : ∀ k < r.shards.length, ShapeFacts r.cnf (r.shard k).spec (r.shard k).proof :=
    fun k hk => shapeFacts_of (hc.shape _ (r.shard_mem hk))
  have hfd : firstDerivedId r.cnf = 1 + r.cnf.clauses.size := rfl
  have hidEnd_pos : ∀ k < r.shards.length, 1 + r.cnf.clauses.size ≤ (r.shard k).spec.idEnd := by
    intro k hk
    have := hlay k hk
    omega
  have hg := goldilocks_eq
  -- per-shard numerics
  have hlen : ∀ k, (r.shard k).numInst = dOff (r.shard k).spec.withInput + 4 := fun k =>
    shardAirs_length' _
  have hdb : ∀ k < r.shards.length, ∀ i < (r.shard k).numInst, (r.shard k).db i ≤ 32 :=
    fun k hk i hi => (hS k hk).db_le i hi
  have hrange : ∀ k < r.shards.length,
      (r.shard k).db (dOff (r.shard k).spec.withInput + 3) = rangeBits := by
    intro k hk
    have := (hS k hk).db_rng
    have hl : (r.shard k).spec.airs.length = dOff (r.shard k).spec.withInput + 4 := hlen k
    rw [hl] at this
    exact this
  -- the input shard's height fits the formula
  have h0 : (r.shard 0).spec.withInput = true := ((hlay 0 hpos).2.2.1).mpr rfl
  have hfit : Bridge.off r.cnf r.cnf.clauses.size ≤ 2 ^ (r.shard 0).db 0 := by
    rw [← Bridge.totalLits_eq, Shard.db, (hS 0 hpos).db_input h0]
    exact Bridge.nextPow2_spec _
  have hdb0 : (r.shard 0).db 0 ≤ 32 := hdb 0 hpos 0 (by rw [hlen]; omega)
  refine
    { clauseCount := Bridge.formulaOf_length r.cnf
      numSegs_pos := hpos
      idEnds_lt := fun k (hk : k < r.shards.length) => by
        have := (hlay k hk).2.2.2.1
        show (r.shard k).spec.idEnd - 1 < 2 ^ 29
        simp only [maxId] at this; omega
      idEnds_ge := fun k (hk : k < r.shards.length) => by
        show shardStart _ _ k ≤ (r.shard k).spec.idEnd - 1
        have := hlay k hk
        unfold shardStart
        split_ifs with hk0
        · subst hk0; simp at this; omega
        · simp only [hk0, ite_false] at this
          have := hidEnd_pos (k - 1) (by omega)
          show (r.shard (k - 1)).spec.idEnd - 1 + 1 ≤ _
          omega
      idEnds_last := by
        show (r.shard (r.shards.length - 1)).spec.idEnd - 1 =
          r.cnf.clauses.size + r.numLines
        have := hidEnd_pos (r.shards.length - 1) (by omega)
        unfold ShardedRun.numLines; omega
      pub_idStart := fun k (hk : k < r.shards.length) => by
        show ((r.shard k).spec.idStart : F) - 1 = (shardStart _ _ k : F)
        have := (hlay k hk).1
        unfold shardStart
        split_ifs with hk0
        · subst hk0; simp only [ite_true] at this; rw [this, hfd]; push_cast; ring
        · simp only [hk0, ite_false] at this
          have h1 := hidEnd_pos (k - 1) (by omega)
          dsimp only [traceOf]
          rw [this, show (r.shard (k - 1)).spec.idEnd - 1 + 1 = (r.shard (k - 1)).spec.idEnd
            by omega]
          push_cast; ring
      pub_idEnd := fun k (hk : k < r.shards.length) => by
        show ((r.shard k).spec.idEnd : F) - 1 = (((r.shard k).spec.idEnd - 1 : ℕ) : F)
        rw [natCast_sub_one (by have := hidEnd_pos k hk; omega)]
      pub_isFinal := fun k (hk : k < r.shards.length) => by
        show (if (r.shard k).spec.isFinal then (1 : F) else 0) =
          if k + 1 = r.shards.length then 1 else 0
        have := (hlay k hk).2.1
        by_cases hf : (r.shard k).spec.isFinal = true
        · rw [ite_eq_left hf, ite_eq_left (this.mp hf)]
        · rw [ite_eq_right hf, ite_eq_right (fun h => hf (this.mpr h))]
      inputPlacement := fun k (hk : k < r.shards.length) => by
        show (segOf _ _ _ _ _ _ _).input.isSome ↔ k = 0
        rw [← (hlay k hk).2.2.1]
        unfold segOf
        cases (r.shard k).spec.withInput <;> simp
      varBound := by have := Bridge.maxVar_lt r.cnf hwf.lit_ok; omega
      formulaBound := ?_
      heightBound := fun k (hk : k < r.shards.length) => by
        have hd := hdb k hk
        have h1 := pow_le_32' (hd _ (by rw [hlen]; omega) : (r.shard k).db (dOff (r.shard k).spec.withInput) ≤ 32)
        have h2 := pow_le_32' (hd _ (by rw [hlen]; omega) : (r.shard k).db (dOff (r.shard k).spec.withInput + 1) ≤ 32)
        have h3 := pow_le_32' (hd _ (by rw [hlen]; omega) : (r.shard k).db (dOff (r.shard k).spec.withInput + 2) ≤ 32)
        exact ⟨⟨Nat.one_le_two_pow, h1⟩, ⟨Nat.one_le_two_pow, h2⟩, ⟨Nat.one_le_two_pow, h3⟩⟩
      encodes := fun k (hk : k < r.shards.length) T hT => by
        change (segOf _ _ _ _ _ _ _).input = some T at hT
        unfold segOf at hT
        by_cases hw : (r.shard k).spec.withInput = true
        · have hk0 : k = 0 := ((hlay k hk).2.2.1).mp hw
          subst hk0
          rw [ite_eq_left hw, Option.some.injEq] at hT
          subst hT
          exact encodes_of (fun j hj c hc' => (hpre 0 hpos).input hw j hj c hc') hfit
        · rw [ite_eq_right hw] at hT; exact absurd hT (by simp)
      rngRange := fun k (hk : k < r.shards.length) => by
        refine ⟨?_, fun i hi => ?_⟩
        · show 2 ^ (r.shard k).db (dOff _ + 3) = 2 ^ 20
          rw [hrange k hk, rangeBits]
        · show preCell (O k) (r.shard k).shape (dOff _ + 3) i 0 = (i : F)
          have h := (hpre k hk).rng i hi
          rw [hlen k, show dOff (r.shard k).spec.withInput + 4 - 1 =
            dOff (r.shard k).spec.withInput + 3 by omega] at h
          exact h
      derivedOK := fun k (hk : k < r.shards.length) => by
        have hr := hrows k hk (dOff (r.shard k).spec.withInput) (by rw [hlen]; omega)
        rw [show (r.shard k).shape.air (dOff (r.shard k).spec.withInput) = DerivedAir.air from
          shardAirs_derived _] at hr
        exact derivedOK_of hr (Nat.two_pow_pos _) (by rw [pubF_derived]; rfl)
          (by rw [pubF_derived]; rfl) (by rw [pubF_derived]; rfl)
      hintOK := fun k (hk : k < r.shards.length) => by
        have hr := hrows k hk (dOff (r.shard k).spec.withInput + 1) (by rw [hlen]; omega)
        rw [show (r.shard k).shape.air (dOff (r.shard k).spec.withInput + 1) = HintAir.air from
          shardAirs_hint _] at hr
        exact hintOK_of hr (Nat.two_pow_pos _) (by rw [pubF_hint]; rfl) (by rw [pubF_hint]; rfl)
      conflictOK := fun k (hk : k < r.shards.length) => by
        have hr := hrows k hk (dOff (r.shard k).spec.withInput + 2) (by rw [hlen]; omega)
        rw [show (r.shard k).shape.air (dOff (r.shard k).spec.withInput + 2) = ConflictAir.air from
          shardAirs_conflict _] at hr
        exact conflictOK_of hr (Nat.two_pow_pos _) (by rw [pubF_conflict]; rfl)
          (by rw [pubF_conflict]; rfl)
      multBound := by
        have h := hc.crossBound
        simp only [crossBoundOK, decide_eq_true_eq] at h
        have h' : (r.shards.map fun sh => (sh.spec, sh.proof)).foldl
            (fun acc (x : ShardSpec × BatchProof) => acc + weightedHeight x.1.airs
              x.2.degreeBits) 0 < P := h
        rw [crossBound_sum, P_eq_goldilocks] at h'
        refine lt_of_le_of_lt (le_of_eq ?_) h'
        refine Finset.sum_congr rfl fun k _ => ?_
        show 4 * 2 ^ (r.shard k).db (dOff (r.shard k).spec.withInput + 1) + 4 * 2 ^ (r.shard k).db (dOff (r.shard k).spec.withInput + 2) = _
        show _ = weightedHeight (shardAirs (r.shard k).spec.withInput) (r.shard k).proof.degreeBits
        rw [weightedHeight_shardAirs]
        simp only [Shard.db, Array.getElem!_eq_getD]
        rfl
      copyBalanced := copyBalanced_joint r.shards.length (fun k => (r.shard k).shape) O
        (fun k => (r.shard k).spec.withInput) (fun k => (r.shard k).spec.idStart)
        (fun k => (r.shard k).spec.idEnd) (fun k => (r.shard k).spec.isFinal) (fun _ _ => rfl)
        hnet
      memBalanced := memBalanced_joint r.shards.length (fun k => (r.shard k).shape) O
        (fun k => (r.shard k).spec.withInput) (fun k => (r.shard k).spec.idStart)
        (fun k => (r.shard k).spec.idEnd) (fun k => (r.shard k).spec.isFinal) (fun _ _ => rfl)
        hnet
      rngBalanced := rngBalanced_joint r.shards.length (fun k => (r.shard k).shape) O
        (fun k => (r.shard k).spec.withInput) (fun k => (r.shard k).spec.idStart)
        (fun k => (r.shard k).spec.idEnd) (fun k => (r.shard k).spec.isFinal) (fun _ _ => rfl)
        hnet }
  intro C hC
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hC
  have hc' : c < r.cnf.clauses.size := by rwa [Bridge.formulaOf_length] at hc
  have hl : (formulaOf r.cnf)[c].length = (Bridge.clauseAt r.cnf c).size := by
    rw [← Option.getD_some (a := (formulaOf r.cnf)[c]) (b := []), ← List.getElem?_eq_getElem hc,
      ← Bridge.getD_eq, Bridge.formulaOf_getD, List.length_map, Array.length_toList]
  have := Bridge.size_le_off r.cnf hc'
  have := pow_le_32' hdb0
  omega

/-- **The AIR half, concluded**: the formula is unsatisfiable, as a core `Std.Sat.CNF`. -/
theorem cnf_unsat_of_rowFacts (r : ShardedRun) (O : ℕ → Oracles) (hc : r.Checks)
    (hpre : ∀ k < r.shards.length, PreHonest r.cnf (r.shard k) (O k))
    (hrows : ∀ k < r.shards.length, ∀ i < (r.shard k).numInst,
      AirRowsOK ((r.shard k).shape.air i) (2 ^ (r.shard k).db i)
        (mainCell (O k) (r.shard k).shape i) (preCell (O k) (r.shard k).shape i)
        ((r.shard k).pubF i))
    (hnet : NetZero (jointOccs r.shards.length (fun k => (r.shard k).shape) O)) :
    Std.Sat.CNF.Unsat (cnfOf r.cnf) := by
  have hu := (Soundness.V4.Model.main_theorem_sharded
    (validShardedTrace_of r O hc hpre hrows hnet)).2
  rw [Bridge.formulaOf_eq] at hu
  have hwf := cnfWF_of_ok hc.cnfOK
  have hm : 2 * maxVar r.cnf < goldilocks := by
    have := Bridge.maxVar_lt r.cnf hwf.lit_ok
    rw [goldilocks_eq]; omega
  exact (Soundness.Model.unsat_iff_cnf_unsat _ _ hm (Bridge.cnf_vars r.cnf hwf.lit_ok)).mp hu

end Verifier.V4
