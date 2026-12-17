import Verifier.V4.Proof.BridgeOK
import Verifier.Proof.BridgeBus

/-!
# The three buses of the sharded model balance in `F`, over all shards

LogUp gives `NetZero` of the joint occurrence list of all shards (`netZero_joint`): for
every bus `b` and tuple `t`, the multiplicities of all occurrences of `(b, t)` in all shards
sum to `0`.  Every table entry enters with the negated provider multiplicity and every
lookup with its consumer count, so per shard the net weight of `(b, t)` is
`consume − provide` of the model's segment (`shard_copy`, `shard_mem`, `shard_rng`), and summing
over the shards gives `BusBalanced` — in `F`, which is what the model (`Soundness.V4.Model`) asks for (no
normalization of the provider multiplicities).  Tuples are encoded with the id
shift: the model's COPY tuple `t` is the list `enc4 t = [t₀ + 1, t₁, t₂, t₃]`, the MEM tuple
`enc3 t`, the RANGE value `[t]`.
-/

namespace Verifier.V4

open Soundness.Model (F)
open Soundness.V4.Model (fcount Segment InputTable)
open Verifier.Bridge (rowNet occW enc4 enc3 enc4_iff enc3_iff)

/-! ## Row nets of the v4 AIRs -/

section
variable (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j b : ℕ) (t : List Fp)

theorem input_rowNet :
    rowNet InputAir.air n main pre pub j b t =
      if 0 = b ∧ [pre j 0, pre j 1, pre j 2, pre j 3] = t then -main j 0 else 0 := by
  simp only [rowNet, rowOccs, InputAir.air, InputAir.lookups, m, p, copyBus]
  simp [rowAssign, occW]

theorem derived_rowNet :
    rowNet DerivedAir.air n main pre pub j b t =
      (if 0 = b ∧ [main j 0, main j 1, main j 2, main j 3] = t then -main j 4 else 0) +
      (if 1 = b ∧ [main j 0, 0, main j 2] = t then -main j 5 else 0) := by
  simp only [rowNet, rowOccs, DerivedAir.air, DerivedAir.lookups, m, copyBus, memBus]
  simp [rowAssign, occW]

theorem hint_rowNet :
    rowNet HintAir.air n main pre pub j b t =
      (if 0 = b ∧ [main j 1, main j 3, main j 4, main j 8] = t then main j 10 else 0) +
      ((if 1 = b ∧ [main j 0, main j 6, main j 4] = t then 1 - main j 5 else 0) +
        ((if 1 = b ∧ [main j 0, main j 2, -main j 4] = t then -main j 9 else 0) +
          ((if 2 = b ∧ [main j 2 - 1 - main j 6] = t then main j 10 else 0) +
            if 2 = b ∧ [main j 0 - 1 - main j 1 - 1048576 * (main j 2 - 1 - main j 6)] = t then
              main j 5 * main j 10 else 0))) := by
  simp only [rowNet, rowOccs, HintAir.air, HintAir.lookups, HintAir.rOrd, m, copyBus,
    memBus, rngBus]
  simp [rowAssign, occW]

theorem conflict_rowNet :
    rowNet ConflictAir.air n main pre pub j b t =
      (if 0 = b ∧ [main j 1, main j 2, main j 3, main j 5] = t then main j 7 else 0) +
      ((if 1 = b ∧ [main j 0, main j 4, main j 3] = t then main j 7 else 0) +
        ((if 2 = b ∧ [main j 6] = t then main j 5 else 0) +
          if 2 = b ∧ [main j 0 - 1 - main j 1 - 1048576 * main j 6] = t then main j 5 else 0)) := by
  simp only [rowNet, rowOccs, ConflictAir.air, ConflictAir.lookups, m, copyBus, memBus,
    rngBus]
  simp [rowAssign, occW]

theorem rng_rowNet :
    rowNet RangeAir.air n main pre pub j b t =
      if 2 = b ∧ [pre j 0] = t then -main j 0 else 0 := by
  simp only [rowNet, rowOccs, RangeAir.air, RangeAir.lookups, m, p, rngBus]
  simp [rowAssign, occW]

end

/-! ## Net weights of whole tables -/

/-- The net weight all rows of one table contribute to `(b, t)`. -/
def airNet (a : Air) (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (b : ℕ)
    (t : List Fp) : Fp :=
  ∑ j ∈ Finset.range n, rowNet a n main pre pub j b t

theorem enc4_ne_enc3' (x0 x1 x2 : Fp) (t : F × F × F × F) : ¬ [x0, x1, x2] = enc4 t := by
  simp [enc4]

theorem enc4_ne_one (x0 : Fp) (t : F × F × F × F) : ¬ [x0] = enc4 t := by simp [enc4]
theorem enc3_ne_one (x0 : Fp) (t : F × F × F) : ¬ [x0] = enc3 t := by simp [enc3]
theorem enc3_ne_four (x0 x1 x2 x3 : Fp) (t : F × F × F) : ¬ [x0, x1, x2, x3] = enc3 t := by
  simp [enc3]

theorem ite_neg_F {q : Prop} [Decidable q] (x : Fp) :
    (if q then -x else 0) = -(if q then x else 0) := by
  split_ifs <;> simp

section
variable (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp)

theorem input_copy (t : F × F × F × F) :
    airNet InputAir.air n main pre pub 0 (enc4 t) = -(inputTbl n main pre).copyProvide t := by
  unfold airNet InputTable.copyProvide fcount
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [input_rowNet]
  simp only [true_and, enc4_iff, inputTbl, ite_neg_F]
  all_goals congr

theorem input_mem (t : F × F × F) : airNet InputAir.air n main pre pub 1 (enc3 t) = 0 := by
  unfold airNet
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [input_rowNet]; simp

theorem input_rng (t : F) : airNet InputAir.air n main pre pub 2 [t] = 0 := by
  unfold airNet
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [input_rowNet]; simp

theorem derived_copy (t : F × F × F × F) :
    airNet DerivedAir.air n main pre pub 0 (enc4 t) =
      -fcount n (fun i => ((derivedTbl n main).id i, (derivedTbl n main).pos i,
        (derivedTbl n main).lit i, (derivedTbl n main).isLast i)) (derivedTbl n main).use t := by
  unfold airNet fcount
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derived_rowNet]
  simp only [true_and, enc4_iff, derivedTbl, ite_neg_F, enc4_ne_enc3', and_false, ite_false,
    add_zero, show ¬ (1 = 0) from by decide]
  all_goals congr

theorem derived_mem (t : F × F × F) :
    airNet DerivedAir.air n main pre pub 1 (enc3 t) =
      -fcount n (fun i => ((derivedTbl n main).id i, (0 : F), (derivedTbl n main).lit i))
        (derivedTbl n main).mult t := by
  unfold airNet fcount
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derived_rowNet]
  simp only [true_and, enc3_iff, derivedTbl, ite_neg_F, enc3_ne_four, and_false, ite_false,
    zero_add, show ¬ (0 = 1) from by decide]
  all_goals congr

theorem derived_rng (t : F) : airNet DerivedAir.air n main pre pub 2 [t] = 0 := by
  unfold airNet
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [derived_rowNet]; simp

theorem hint_copy (t : F × F × F × F) :
    airNet HintAir.air n main pre pub 0 (enc4 t) =
      fcount n (fun i => ((hintTbl n main).h i, (hintTbl n main).pos i,
        (hintTbl n main).lit i, (hintTbl n main).last i)) (hintTbl n main).isReal t := by
  unfold airNet fcount
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hint_rowNet]
  simp only [true_and, enc4_iff, hintTbl, enc4_ne_enc3', enc4_ne_one, and_false, ite_false,
    add_zero, show ¬ (1 = 0) from by decide, show ¬ (2 = 0) from by decide]
  all_goals congr

theorem hint_mem (t : F × F × F) :
    airNet HintAir.air n main pre pub 1 (enc3 t) =
      fcount n (fun i => ((hintTbl n main).line i, (hintTbl n main).sU i, (hintTbl n main).lit i))
        (fun i => 1 - (hintTbl n main).isUnit i) t -
      fcount n (fun i => ((hintTbl n main).line i, (hintTbl n main).hidx i,
        -(hintTbl n main).lit i)) (hintTbl n main).mult t := by
  unfold airNet fcount
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hint_rowNet]
  simp only [true_and, enc3_iff, hintTbl, enc3_ne_four, enc3_ne_one, and_false, ite_false,
    add_zero, zero_add, show ¬ (0 = 1) from by decide, show ¬ (2 = 1) from by decide,
    ite_neg_F]
  ring_nf

theorem hint_rng (t : F) :
    airNet HintAir.air n main pre pub 2 [t] =
      fcount n (fun i => (hintTbl n main).hidx i - 1 - (hintTbl n main).sU i)
        (hintTbl n main).isReal t +
      fcount n (fun i => (hintTbl n main).line i - 1 - (hintTbl n main).h i -
          1048576 * ((hintTbl n main).hidx i - 1 - (hintTbl n main).sU i))
        (fun i => (hintTbl n main).isUnit i * (hintTbl n main).isReal i) t := by
  unfold airNet fcount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hint_rowNet]
  have e : main j 0 - 1 - 1 - (main j 1 - 1) - 1048576 * (main j 2 - 1 - main j 6) =
      main j 0 - 1 - main j 1 - 1048576 * (main j 2 - 1 - main j 6) := by ring
  simp only [true_and, hintTbl, Verifier.Bridge.singleton_iff, ite_false,
    zero_add, show ¬ (0 = 2) from by decide, show ¬ (1 = 2) from by decide, false_and, e]
  all_goals congr

theorem conflict_copy (t : F × F × F × F) :
    airNet ConflictAir.air n main pre pub 0 (enc4 t) =
      fcount n (fun i => ((conflictTbl n main).h i, (conflictTbl n main).pos i,
        (conflictTbl n main).lit i, (conflictTbl n main).last i))
        (conflictTbl n main).isReal t := by
  unfold airNet fcount
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conflict_rowNet]
  simp only [true_and, enc4_iff, conflictTbl, enc4_ne_enc3', enc4_ne_one, and_false, ite_false,
    add_zero, show ¬ (1 = 0) from by decide, show ¬ (2 = 0) from by decide]
  all_goals congr

theorem conflict_mem (t : F × F × F) :
    airNet ConflictAir.air n main pre pub 1 (enc3 t) =
      fcount n (fun i => ((conflictTbl n main).line i, (conflictTbl n main).sU i,
        (conflictTbl n main).lit i)) (conflictTbl n main).isReal t := by
  unfold airNet fcount
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conflict_rowNet]
  simp only [true_and, enc3_iff, conflictTbl, enc3_ne_four, enc3_ne_one, and_false, ite_false,
    add_zero, zero_add, show ¬ (0 = 1) from by decide, show ¬ (2 = 1) from by decide]
  all_goals congr

theorem conflict_rng (t : F) :
    airNet ConflictAir.air n main pre pub 2 [t] =
      fcount n (conflictTbl n main).hi (conflictTbl n main).last t +
      fcount n (fun i => (conflictTbl n main).line i - 1 - (conflictTbl n main).h i -
        1048576 * (conflictTbl n main).hi i) (conflictTbl n main).last t := by
  unfold airNet fcount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conflict_rowNet]
  have e : main j 0 - 1 - 1 - (main j 1 - 1) - 1048576 * main j 6 =
      main j 0 - 1 - main j 1 - 1048576 * main j 6 := by ring
  simp only [true_and, conflictTbl, Verifier.Bridge.singleton_iff, ite_false,
    zero_add, show ¬ (0 = 2) from by decide, show ¬ (1 = 2) from by decide, false_and, e]
  all_goals congr

theorem rng_copy (t : F × F × F × F) : airNet RangeAir.air n main pre pub 0 (enc4 t) = 0 := by
  unfold airNet
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [rng_rowNet]; simp

theorem rng_mem (t : F × F × F) : airNet RangeAir.air n main pre pub 1 (enc3 t) = 0 := by
  unfold airNet
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [rng_rowNet]; simp

theorem rng_rng (t : F) :
    airNet RangeAir.air n main pre pub 2 [t] =
      -fcount n (rngTbl n main pre).value (rngTbl n main pre).m16 t := by
  unfold airNet fcount
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rng_rowNet]
  simp only [true_and, rngTbl, Verifier.Bridge.singleton_iff, ite_neg_F]
  all_goals congr

end

/-! ## One shard -/

theorem sA_t0 : (shardAirs true).getD 0 default = InputAir.air := rfl
theorem sA_t1 : (shardAirs true).getD 1 default = DerivedAir.air := rfl
theorem sA_t2 : (shardAirs true).getD 2 default = HintAir.air := rfl
theorem sA_t3 : (shardAirs true).getD 3 default = ConflictAir.air := rfl
theorem sA_t4 : (shardAirs true).getD 4 default = RangeAir.air := rfl
theorem sA_f0 : (shardAirs false).getD 0 default = DerivedAir.air := rfl
theorem sA_f1 : (shardAirs false).getD 1 default = HintAir.air := rfl
theorem sA_f2 : (shardAirs false).getD 2 default = ConflictAir.air := rfl
theorem sA_f3 : (shardAirs false).getD 3 default = RangeAir.air := rfl
@[simp] theorem derivedTbl_height (n : ℕ) (M : ℕ → ℕ → Fp) : (derivedTbl n M).height = n := rfl
@[simp] theorem hintTbl_height (n : ℕ) (M : ℕ → ℕ → Fp) : (hintTbl n M).height = n := rfl
@[simp] theorem conflictTbl_height (n : ℕ) (M : ℕ → ℕ → Fp) : (conflictTbl n M).height = n :=
  rfl
@[simp] theorem rngTbl_height (n : ℕ) (M P : ℕ → ℕ → Fp) : (rngTbl n M P).height = n := rfl
theorem sA_tlen : (shardAirs true).length = 5 := rfl
theorem sA_flen : (shardAirs false).length = 4 := rfl

/-- The net weight of `(b, t)` over a shard's occurrences, instance by instance. -/
theorem netCount_shardOccsOf (S : ShardShape) (main pre : ℕ → ℕ → ℕ → Fp) (b : ℕ)
    (t : List Fp) :
    netCount (shardOccsOf S main pre) b t =
      ∑ i ∈ Finset.range S.airs.length,
        airNet (S.air i) (2 ^ S.db i) (main i) (pre i) (S.pub i) b t := by
  rw [Bridge.netCount_eq, shardOccsOf, Bridge.sum_map_flatMap, Bridge.list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tableOccs, Bridge.sum_map_flatMap, Bridge.list_sum_range]
  rfl

section
variable (S : ShardShape) (main pre : ℕ → ℕ → ℕ → Fp) (w : Bool)
  (hairs : S.airs = shardAirs w) (st en : ℕ) (fin : Bool)
include hairs

theorem shard_copy (t : F × F × F × F) :
    netCount (shardOccsOf S main pre) 0 (enc4 t) =
      (segOf w S.db main pre st en fin).copyConsume t -
        (segOf w S.db main pre st en fin).copyProvide t := by
  rw [netCount_shardOccsOf]
  simp only [ShardShape.air, hairs]
  cases w
  · simp only [sA_flen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sA_f0, sA_f1,
      sA_f2, sA_f3, derived_copy, hint_copy, conflict_copy, rng_copy]
    simp only [segOf, dOff, Soundness.V4.Model.Segment.copyConsume,
      Soundness.V4.Model.Segment.copyProvide, ite_false, Bool.false_eq_true, derivedTbl_height,
      hintTbl_height, conflictTbl_height]
    ring
  · simp only [sA_tlen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sA_t0, sA_t1,
      sA_t2, sA_t3, sA_t4, input_copy, derived_copy, hint_copy, conflict_copy, rng_copy]
    simp only [segOf, dOff, Soundness.V4.Model.Segment.copyConsume,
      Soundness.V4.Model.Segment.copyProvide, ite_true, derivedTbl_height,
      hintTbl_height, conflictTbl_height]
    ring

theorem shard_mem (t : F × F × F) :
    netCount (shardOccsOf S main pre) 1 (enc3 t) =
      (segOf w S.db main pre st en fin).memConsume t -
        (segOf w S.db main pre st en fin).memProvide t := by
  rw [netCount_shardOccsOf]
  simp only [ShardShape.air, hairs]
  cases w
  · simp only [sA_flen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sA_f0, sA_f1,
      sA_f2, sA_f3, derived_mem, hint_mem, conflict_mem, rng_mem]
    simp only [segOf, dOff, Soundness.V4.Model.Segment.memConsume,
      Soundness.V4.Model.Segment.memProvide, ite_false, Bool.false_eq_true, derivedTbl_height,
      hintTbl_height, conflictTbl_height]
    ring
  · simp only [sA_tlen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sA_t0, sA_t1,
      sA_t2, sA_t3, sA_t4, input_mem, derived_mem, hint_mem, conflict_mem, rng_mem]
    simp only [segOf, dOff, Soundness.V4.Model.Segment.memConsume,
      Soundness.V4.Model.Segment.memProvide, ite_true, derivedTbl_height,
      hintTbl_height, conflictTbl_height]
    ring

theorem shard_rng (t : F) :
    netCount (shardOccsOf S main pre) 2 [t] =
      (segOf w S.db main pre st en fin).rngConsume t -
        (segOf w S.db main pre st en fin).rngProvide t := by
  rw [netCount_shardOccsOf]
  simp only [ShardShape.air, hairs]
  cases w
  · simp only [sA_flen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sA_f0, sA_f1,
      sA_f2, sA_f3, derived_rng, hint_rng, conflict_rng, rng_rng]
    simp only [segOf, dOff, Soundness.V4.Model.Segment.rngConsume,
      Soundness.V4.Model.Segment.rngProvide, ite_false, Bool.false_eq_true,
      hintTbl_height, conflictTbl_height, rngTbl_height]
    ring
  · simp only [sA_tlen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sA_t0, sA_t1,
      sA_t2, sA_t3, sA_t4, input_rng, derived_rng, hint_rng, conflict_rng, rng_rng]
    simp only [segOf, dOff, Soundness.V4.Model.Segment.rngConsume,
      Soundness.V4.Model.Segment.rngProvide, ite_true,
      hintTbl_height, conflictTbl_height, rngTbl_height]
    ring

end

/-! ## All shards -/

/-- The segment of the sharded model of a shard with shape `S` and oracles `O`. -/
noncomputable def shardSeg (S : ShardShape) (O : Oracles) (w : Bool) (st en : ℕ) (fin : Bool) :
    Segment :=
  segOf w S.db (mainCell O S) (preCell O S) st en fin

theorem netCount_jointOccs (n : ℕ) (S : ℕ → ShardShape) (O : ℕ → Oracles) (b : ℕ)
    (t : List Fp) :
    netCount (jointOccs n S O) b t =
      ∑ k ∈ Finset.range n, netCount (shardOccs (S k) (O k)) b t := by
  rw [Bridge.netCount_eq, jointOccs, Bridge.sum_map_flatMap, Bridge.list_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Bridge.netCount_eq]

section
variable (n : ℕ) (S : ℕ → ShardShape) (O : ℕ → Oracles) (w : ℕ → Bool)
  (st en : ℕ → ℕ) (fin : ℕ → Bool)
  (hairs : ∀ k < n, (S k).airs = shardAirs (w k))
  (hnet : NetZero (jointOccs n S O))
include hairs hnet

omit hairs in
theorem balanced_of_net {T : Type} (provide consume : ℕ → T → F) (b : ℕ) (enc : T → List Fp)
    (hk : ∀ k < n, ∀ t, netCount (shardOccs (S k) (O k)) b (enc t) =
      consume k t - provide k t) :
    Soundness.V4.Model.BusBalanced n provide consume := by
  intro t
  have h := hnet b (enc t)
  rw [netCount_jointOccs, Finset.sum_congr rfl fun k hk' => hk k (Finset.mem_range.mp hk') t,
    Finset.sum_sub_distrib, sub_eq_zero] at h
  exact h.symm

theorem copyBalanced_joint :
    Soundness.V4.Model.BusBalanced n (fun k => (shardSeg (S k) (O k) (w k) (st k) (en k) (fin k)).copyProvide) (fun k => (shardSeg (S k) (O k) (w k) (st k) (en k) (fin k)).copyConsume) :=
  balanced_of_net n S O hnet _ _ 0 enc4 fun k hk t =>
    shard_copy (S k) _ _ (w k) (hairs k hk) (st k) (en k) (fin k) t

theorem memBalanced_joint :
    Soundness.V4.Model.BusBalanced n (fun k => (shardSeg (S k) (O k) (w k) (st k) (en k) (fin k)).memProvide) (fun k => (shardSeg (S k) (O k) (w k) (st k) (en k) (fin k)).memConsume) :=
  balanced_of_net n S O hnet _ _ 1 enc3 fun k hk t =>
    shard_mem (S k) _ _ (w k) (hairs k hk) (st k) (en k) (fin k) t

theorem rngBalanced_joint :
    Soundness.V4.Model.BusBalanced n (fun k => (shardSeg (S k) (O k) (w k) (st k) (en k) (fin k)).rngProvide) (fun k => (shardSeg (S k) (O k) (w k) (st k) (en k) (fin k)).rngConsume) :=
  balanced_of_net n S O hnet _ _ 2 (fun t => [t]) fun k hk t =>
    shard_rng (S k) _ _ (w k) (hairs k hk) (st k) (en k) (fin k) t

end

end Verifier.V4
