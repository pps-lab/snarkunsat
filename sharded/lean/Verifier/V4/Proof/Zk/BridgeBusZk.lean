import Verifier.V4.Proof.Zk.BridgeRowsZk


set_option autoImplicit false

/-!
# The buses of the ZK AIRs, row by row and table by table

The ZK analogue of `V4/Proof/BridgeBus.lean`.  The ZK buses are numbered by sorted name over
all shards: `anchor = 0`, `copy = 1`, `mem = 2`, `range = 3` (`V4/Exec/ZkAir.lean`), i.e. the
non-ZK `copy/mem/range = 0/1/2` **shifted by one**, with the new ANCHOR bus at `0`.

Per row, the net weight of every `(bus, tuple)` (`zk*_rowNet`), then per table
(`zk*_copy`, `zk*_mem`, `zk*_rng`, `zk*_anchor`) in the vocabulary of the private-boundary
model (`Soundness.V4.Private`): COPY and RANGE as `BridgeBus.lean` (bus `+1`); MEM with the
four-element tuples `(line, ·, lit, is_real)` (`memProvideP`, `memConsumeP`: T_derived's
`(id + is_final·(1 − is_real), 0, lit, is_real)` reads the public `is_final`, T_conflict's
lookup has multiplicity `1` on every row); `T_input` adds only an ANCHOR provide `id + 1` ×
`3·is_final` (it has no RANGE lookup: its literals are checked nonzero locally, I8');
`T_range` reads `val` and `mult` from the main trace.  Tuples carry the id shift: the model's
COPY and MEM tuple `t` is the list `enc4 t = [t₀ + 1, t₁, t₂, t₃]`.
-/

namespace Verifier.V4.Zk

open Verifier Verifier.V4
open Soundness.Model (F)
open Soundness.V4.Model (fcount Segment InputTable)
open Soundness.V4.Private (memProvideP memConsumeP)
open Verifier.Bridge (rowNet occW enc4 enc3 enc4_iff enc3_iff)

/-! ## Row nets -/

section
variable (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j b : ℕ) (t : List Fp)

theorem zkInput_rowNet :
    rowNet ZkInputAir.air n main pre pub j b t =
      (if 1 = b ∧ [pre j 0, pre j 1, pre j 2, pre j 3] = t then -main j 0 else 0) +
        (if 0 = b ∧ [pre j 0 + 1] = t then -(3 * pre j 6) else 0) := by
  simp only [rowNet, rowOccs, ZkInputAir.air, ZkInputAir.lookups, m, p, zkCopyBus, zkAnchorBus]
  simp [rowAssign, occW]

theorem zkDerived_rowNet (w : Bool) :
    rowNet (ZkDerivedAir.air w) n main pre pub j b t =
      (if 1 = b ∧ [main j 0, main j 1, main j 2, main j 3] = t then -main j 4 else 0) +
      ((if 2 = b ∧ [main j 0 + pub.getD 1 0 * (1 - main j 6), 0, main j 2, main j 6] = t then
          -main j 5 else 0) +
        (if w then (if 0 = b ∧ [main j 0] = t then main j 7 else 0) else 0)) := by
  cases w <;>
  · simp only [rowNet, rowOccs, ZkDerivedAir.air, ZkDerivedAir.lookups, m, pv, zkCopyBus,
      zkMemBus, zkAnchorBus]
    simp [rowAssign, occW]

theorem zkHint_rowNet (w : Bool) :
    rowNet (ZkHintAir.air w) n main pre pub j b t =
      (if 1 = b ∧ [main j 1, main j 3, main j 4, main j 8] = t then main j 10 else 0) +
      ((if 2 = b ∧ [main j 0, main j 6, main j 4, main j 10] = t then 1 - main j 5 else 0) +
        ((if 2 = b ∧ [main j 0, main j 2, -main j 4, main j 10] = t then -main j 9 else 0) +
          ((if 3 = b ∧ [main j 2 - 1 - main j 6] = t then main j 10 else 0) +
            ((if 3 = b ∧ [main j 0 - 1 - main j 1 - 1048576 * (main j 2 - 1 - main j 6)] = t then
              main j 5 * main j 10 else 0) +
              (if w then (if 0 = b ∧ [main j 0] = t then main j 11 else 0) else 0))))) := by
  cases w <;>
  · simp only [rowNet, rowOccs, ZkHintAir.air, ZkHintAir.lookups, HintAir.rOrd, m, zkCopyBus,
      zkMemBus, zkRngBus, zkAnchorBus]
    simp [rowAssign, occW]

theorem zkConflict_rowNet (w : Bool) :
    rowNet (ZkConflictAir.air w) n main pre pub j b t =
      (if 1 = b ∧ [main j 1, main j 2, main j 3, main j 5] = t then main j 7 else 0) +
      ((if 2 = b ∧ [main j 0, main j 4, main j 3, main j 7] = t then 1 else 0) +
        ((if 3 = b ∧ [main j 6] = t then main j 5 else 0) +
          ((if 3 = b ∧ [main j 0 - 1 - main j 1 - 1048576 * main j 6] = t then main j 5 else 0) +
            (if w then (if 0 = b ∧ [main j 0] = t then main j 8 else 0) else 0)))) := by
  cases w <;>
  · simp only [rowNet, rowOccs, ZkConflictAir.air, ZkConflictAir.lookups, m, zkCopyBus,
      zkMemBus, zkRngBus, zkAnchorBus]
    simp [rowAssign, occW]

theorem zkRng_rowNet :
    rowNet ZkRangeAir.air n main pre pub j b t =
      if 3 = b ∧ [main j 0] = t then -main j 1 else 0 := by
  simp only [rowNet, rowOccs, ZkRangeAir.air, ZkRangeAir.lookups, m, zkRngBus]
  simp [rowAssign, occW]

end

/-! ## Net weights of whole tables -/

/-- `T_range` (ZK) from its main cells: `val` (column `0`) and `mult` (column `1`). -/
def rngTblZk (n : ℕ) (main : ℕ → ℕ → Fp) : Soundness.V4.Model.RngTable :=
  ⟨n, fun j => main j 0, fun j => main j 1⟩

section
variable (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp)

theorem zkInput_copy (t : F × F × F × F) :
    airNet ZkInputAir.air n main pre pub 1 (enc4 t) = -(inputTbl n main pre).copyProvide t := by
  unfold airNet InputTable.copyProvide fcount
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zkInput_rowNet]
  simp only [true_and, enc4_iff, inputTbl, ite_neg_F, enc4_ne_one, and_false, ite_false,
    add_zero, show ¬ (0 = 1) from by decide]
  all_goals congr

theorem zkInput_mem (t : F × F × F × F) :
    airNet ZkInputAir.air n main pre pub 2 (enc4 t) = 0 := by
  unfold airNet
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zkInput_rowNet]; simp

theorem zkInput_rng (t : F) : airNet ZkInputAir.air n main pre pub 3 [t] = 0 := by
  unfold airNet
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zkInput_rowNet]; simp

theorem zkInput_anchor (x : F) :
    airNet ZkInputAir.air n main pre pub 0 [x] =
      ∑ j ∈ Finset.range n, if pre j 0 + 1 = x then -(3 * pre j 6) else 0 := by
  unfold airNet
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zkInput_rowNet]
  simp

variable (w : Bool)

theorem zkDerived_copy (t : F × F × F × F) :
    airNet (ZkDerivedAir.air w) n main pre pub 1 (enc4 t) =
      -fcount n (fun i => ((derivedTbl n main).id i, (derivedTbl n main).pos i,
        (derivedTbl n main).lit i, (derivedTbl n main).isLast i)) (derivedTbl n main).use t := by
  unfold airNet fcount
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zkDerived_rowNet]
  cases w <;>
  · simp only [true_and, enc4_iff, derivedTbl, ite_neg_F, enc4_ne_enc3', enc4_ne_one, and_false,
      ite_false, add_zero, show ¬ (2 = 1) from by decide, show ¬ (0 = 1) from by decide,
      false_and, Bool.false_eq_true, ↓reduceIte]
    all_goals congr

theorem zkDerived_mem (t : F × F × F × F) :
    airNet (ZkDerivedAir.air w) n main pre pub 2 (enc4 t) =
      -fcount n (fun i => ((derivedTbl n main).id i + pub.getD 1 0 * (1 - (derivedTbl n main).isReal i),
        (0 : F), (derivedTbl n main).lit i, (derivedTbl n main).isReal i))
        (derivedTbl n main).mult t := by
  unfold airNet fcount
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zkDerived_rowNet]
  have e : main j 0 + pub.getD 1 0 * (1 - main j 6) - 1 =
      main j 0 - 1 + pub.getD 1 0 * (1 - main j 6) := by ring
  cases w <;>
  · simp only [true_and, enc4_iff, derivedTbl, ite_neg_F, enc4_ne_one, and_false,
      ite_false, zero_add, add_zero, show ¬ (1 = 2) from by decide,
      show ¬ (0 = 2) from by decide, false_and, Bool.false_eq_true, ↓reduceIte, e]
    all_goals congr

theorem zkDerived_rng (t : F) : airNet (ZkDerivedAir.air w) n main pre pub 3 [t] = 0 := by
  unfold airNet
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zkDerived_rowNet]; cases w <;> simp

theorem zkDerived_anchor (x : F) :
    airNet (ZkDerivedAir.air w) n main pre pub 0 [x] =
      if w then ∑ j ∈ Finset.range n, (if main j 0 = x then main j 7 else 0) else 0 := by
  unfold airNet
  cases w
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [zkDerived_rowNet]; simp
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zkDerived_rowNet]; simp

theorem zkHint_copy (t : F × F × F × F) :
    airNet (ZkHintAir.air w) n main pre pub 1 (enc4 t) =
      fcount n (fun i => ((hintTbl n main).h i, (hintTbl n main).pos i,
        (hintTbl n main).lit i, (hintTbl n main).last i)) (hintTbl n main).isReal t := by
  unfold airNet fcount
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zkHint_rowNet]
  cases w <;>
  · simp only [true_and, enc4_iff, hintTbl, enc4_ne_enc3', enc4_ne_one, and_false, ite_false,
      add_zero, show ¬ (2 = 1) from by decide, show ¬ (3 = 1) from by decide,
      show ¬ (0 = 1) from by decide, false_and, Bool.false_eq_true, ↓reduceIte]
    all_goals congr

theorem zkHint_mem (t : F × F × F × F) :
    airNet (ZkHintAir.air w) n main pre pub 2 (enc4 t) =
      fcount n (fun i => ((hintTbl n main).line i, (hintTbl n main).sU i, (hintTbl n main).lit i,
          (hintTbl n main).isReal i))
        (fun i => 1 - (hintTbl n main).isUnit i) t -
      fcount n (fun i => ((hintTbl n main).line i, (hintTbl n main).hidx i,
        -(hintTbl n main).lit i, (hintTbl n main).isReal i)) (hintTbl n main).mult t := by
  unfold airNet fcount
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zkHint_rowNet]
  cases w <;>
  · simp only [true_and, enc4_iff, hintTbl, enc4_ne_one, and_false, ite_false,
      add_zero, zero_add, show ¬ (1 = 2) from by decide, show ¬ (3 = 2) from by decide,
      show ¬ (0 = 2) from by decide, false_and, ite_neg_F, Bool.false_eq_true, ↓reduceIte]
    ring_nf

theorem zkHint_rng (t : F) :
    airNet (ZkHintAir.air w) n main pre pub 3 [t] =
      fcount n (fun i => (hintTbl n main).hidx i - 1 - (hintTbl n main).sU i)
        (hintTbl n main).isReal t +
      fcount n (fun i => (hintTbl n main).line i - 1 - (hintTbl n main).h i -
          1048576 * ((hintTbl n main).hidx i - 1 - (hintTbl n main).sU i))
        (fun i => (hintTbl n main).isUnit i * (hintTbl n main).isReal i) t := by
  unfold airNet fcount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zkHint_rowNet]
  have e : main j 0 - 1 - 1 - (main j 1 - 1) - 1048576 * (main j 2 - 1 - main j 6) =
      main j 0 - 1 - main j 1 - 1048576 * (main j 2 - 1 - main j 6) := by ring
  cases w <;>
  · simp only [true_and, hintTbl, Verifier.Bridge.singleton_iff, ite_false,
      zero_add, add_zero, show ¬ (1 = 3) from by decide, show ¬ (2 = 3) from by decide,
      show ¬ (0 = 3) from by decide, false_and, e, Bool.false_eq_true, ↓reduceIte]
    all_goals congr

theorem zkHint_anchor (x : F) :
    airNet (ZkHintAir.air w) n main pre pub 0 [x] =
      if w then ∑ j ∈ Finset.range n, (if main j 0 = x then main j 11 else 0) else 0 := by
  unfold airNet
  cases w
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [zkHint_rowNet]; simp
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zkHint_rowNet]; simp

theorem zkConflict_copy (t : F × F × F × F) :
    airNet (ZkConflictAir.air w) n main pre pub 1 (enc4 t) =
      fcount n (fun i => ((conflictTbl n main).h i, (conflictTbl n main).pos i,
        (conflictTbl n main).lit i, (conflictTbl n main).last i))
        (conflictTbl n main).isReal t := by
  unfold airNet fcount
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zkConflict_rowNet]
  cases w <;>
  · simp only [true_and, enc4_iff, conflictTbl, enc4_ne_enc3', enc4_ne_one, and_false, ite_false,
      add_zero, show ¬ (2 = 1) from by decide, show ¬ (3 = 1) from by decide,
      show ¬ (0 = 1) from by decide, false_and, Bool.false_eq_true, ↓reduceIte]
    all_goals congr

theorem zkConflict_mem (t : F × F × F × F) :
    airNet (ZkConflictAir.air w) n main pre pub 2 (enc4 t) =
      fcount n (fun i => ((conflictTbl n main).line i, (conflictTbl n main).sU i,
        (conflictTbl n main).lit i, (conflictTbl n main).isReal i)) (fun _ => 1) t := by
  unfold airNet fcount
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zkConflict_rowNet]
  cases w <;>
  · simp only [true_and, enc4_iff, conflictTbl, enc4_ne_one, and_false, ite_false,
      add_zero, zero_add, show ¬ (1 = 2) from by decide, show ¬ (3 = 2) from by decide,
      show ¬ (0 = 2) from by decide, false_and, Bool.false_eq_true, ↓reduceIte]
    all_goals congr

theorem zkConflict_rng (t : F) :
    airNet (ZkConflictAir.air w) n main pre pub 3 [t] =
      fcount n (conflictTbl n main).hi (conflictTbl n main).last t +
      fcount n (fun i => (conflictTbl n main).line i - 1 - (conflictTbl n main).h i -
        1048576 * (conflictTbl n main).hi i) (conflictTbl n main).last t := by
  unfold airNet fcount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zkConflict_rowNet]
  have e : main j 0 - 1 - 1 - (main j 1 - 1) - 1048576 * main j 6 =
      main j 0 - 1 - main j 1 - 1048576 * main j 6 := by ring
  cases w <;>
  · simp only [true_and, conflictTbl, Verifier.Bridge.singleton_iff, ite_false,
      zero_add, add_zero, show ¬ (1 = 3) from by decide, show ¬ (2 = 3) from by decide,
      show ¬ (0 = 3) from by decide, false_and, e, Bool.false_eq_true, ↓reduceIte]
    all_goals congr

theorem zkConflict_anchor (x : F) :
    airNet (ZkConflictAir.air w) n main pre pub 0 [x] =
      if w then ∑ j ∈ Finset.range n, (if main j 0 = x then main j 8 else 0) else 0 := by
  unfold airNet
  cases w
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [zkConflict_rowNet]; simp
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zkConflict_rowNet]; simp

theorem zkRng_copy (t : F × F × F × F) : airNet ZkRangeAir.air n main pre pub 1 (enc4 t) = 0 := by
  unfold airNet
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zkRng_rowNet]; simp

theorem zkRng_mem (t : F × F × F × F) : airNet ZkRangeAir.air n main pre pub 2 (enc4 t) = 0 := by
  unfold airNet
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zkRng_rowNet]; simp

theorem zkRng_rng (t : F) :
    airNet ZkRangeAir.air n main pre pub 3 [t] = -fcount n (fun j => main j 0) (fun j => main j 1) t := by
  unfold airNet fcount
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zkRng_rowNet]
  simp only [true_and, Verifier.Bridge.singleton_iff, ite_neg_F]

theorem zkRng_anchor (x : F) : airNet ZkRangeAir.air n main pre pub 0 [x] = 0 := by
  unfold airNet
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zkRng_rowNet]; simp

end

/-! ## One shard -/

/-- The segment of the model built from one ZK shard's cells: as `segOf`, with `T_range`'s
`value` and multiplicity read from the main columns `val`, `mult` (`rngTblZk`); `st` is the
1-based `id_start`.  There is no `id_end` (the model does not read the field; it is `0`). -/
def segOfZk (w : Bool) (db : ℕ → ℕ) (main pre : ℕ → ℕ → ℕ → Fp) (st : ℕ) (fin : Bool) :
    Segment where
  input := if w then some (inputTbl (2 ^ db 0) (main 0) (pre 0)) else none
  derived := derivedTbl (2 ^ db (dOff w)) (main (dOff w))
  hint := hintTbl (2 ^ db (dOff w + 1)) (main (dOff w + 1))
  conflict := conflictTbl (2 ^ db (dOff w + 2)) (main (dOff w + 2))
  rng := rngTblZk (2 ^ db (dOff w + 3)) (main (dOff w + 3))
  idStart := (st : F) - 1
  idEnd := 0
  isFinal := if fin then 1 else 0

theorem zA_t0 : (zkShardAirs true).getD 0 default = ZkInputAir.air := rfl
theorem zA_t1 : (zkShardAirs true).getD 1 default = ZkDerivedAir.air true := rfl
theorem zA_t2 : (zkShardAirs true).getD 2 default = ZkHintAir.air true := rfl
theorem zA_t3 : (zkShardAirs true).getD 3 default = ZkConflictAir.air true := rfl
theorem zA_t4 : (zkShardAirs true).getD 4 default = ZkRangeAir.air := rfl
theorem zA_f0 : (zkShardAirs false).getD 0 default = ZkDerivedAir.air false := rfl
theorem zA_f1 : (zkShardAirs false).getD 1 default = ZkHintAir.air false := rfl
theorem zA_f2 : (zkShardAirs false).getD 2 default = ZkConflictAir.air false := rfl
theorem zA_f3 : (zkShardAirs false).getD 3 default = ZkRangeAir.air := rfl
theorem zA_tlen : (zkShardAirs true).length = 5 := rfl
theorem zA_flen : (zkShardAirs false).length = 4 := rfl
@[simp] theorem rngTblZk_height (n : ℕ) (M : ℕ → ℕ → Fp) : (rngTblZk n M).height = n := rfl

section
variable (S : ShardShape) (main pre : ℕ → ℕ → ℕ → Fp) (w : Bool)
  (hairs : S.airs = zkShardAirs w) (st : ℕ) (fin : Bool)
include hairs

theorem shardZk_copy (t : F × F × F × F) :
    netCount (shardOccsOf S main pre) 1 (enc4 t) =
      (segOfZk w S.db main pre st fin).copyConsume t -
        (segOfZk w S.db main pre st fin).copyProvide t := by
  rw [netCount_shardOccsOf]
  simp only [ShardShape.air, hairs]
  cases w
  · simp only [zA_flen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zA_f0, zA_f1,
      zA_f2, zA_f3, zkDerived_copy, zkHint_copy, zkConflict_copy, zkRng_copy]
    simp only [segOfZk, dOff, Soundness.V4.Model.Segment.copyConsume,
      Soundness.V4.Model.Segment.copyProvide, ite_false, Bool.false_eq_true, derivedTbl_height,
      hintTbl_height, conflictTbl_height]
    ring
  · simp only [zA_tlen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zA_t0, zA_t1,
      zA_t2, zA_t3, zA_t4, zkInput_copy, zkDerived_copy, zkHint_copy, zkConflict_copy,
      zkRng_copy]
    simp only [segOfZk, dOff, Soundness.V4.Model.Segment.copyConsume,
      Soundness.V4.Model.Segment.copyProvide, ite_true, derivedTbl_height,
      hintTbl_height, conflictTbl_height]
    ring

/-- MEM, with the four-element tuples, given that T_derived's public `is_final` is the
segment's. -/
theorem shardZk_mem (hpub : (S.pub (dOff w)).getD 1 0 = if fin then 1 else 0)
    (t : F × F × F × F) :
    netCount (shardOccsOf S main pre) 2 (enc4 t) =
      memConsumeP (segOfZk w S.db main pre st fin) t -
        memProvideP (segOfZk w S.db main pre st fin) t := by
  rw [netCount_shardOccsOf]
  simp only [ShardShape.air, hairs]
  cases w
  · have hp : (S.pub 0).getD 1 0 = if fin then 1 else 0 := hpub
    simp only [zA_flen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zA_f0, zA_f1,
      zA_f2, zA_f3, zkDerived_mem, zkHint_mem, zkConflict_mem, zkRng_mem, hp]
    simp only [segOfZk, dOff, memConsumeP, memProvideP, ite_false, Bool.false_eq_true,
      derivedTbl_height, hintTbl_height, conflictTbl_height]
    ring
  · have hp : (S.pub 1).getD 1 0 = if fin then 1 else 0 := hpub
    simp only [zA_tlen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zA_t0, zA_t1,
      zA_t2, zA_t3, zA_t4, zkInput_mem, zkDerived_mem, zkHint_mem, zkConflict_mem, zkRng_mem, hp]
    simp only [segOfZk, dOff, memConsumeP, memProvideP, ite_true, derivedTbl_height,
      hintTbl_height, conflictTbl_height]
    ring

/-- RANGE: the model's consumers (hint and conflict; `T_input` has no RANGE lookup) minus
`T_range`'s `val × mult`. -/
theorem shardZk_rng (t : F) :
    netCount (shardOccsOf S main pre) 3 [t] =
      (segOfZk w S.db main pre st fin).rngConsume t -
        (segOfZk w S.db main pre st fin).rngProvide t := by
  rw [netCount_shardOccsOf]
  simp only [ShardShape.air, hairs]
  cases w
  · simp only [zA_flen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zA_f0, zA_f1,
      zA_f2, zA_f3, zkDerived_rng, zkHint_rng, zkConflict_rng, zkRng_rng]
    simp only [segOfZk, dOff, Soundness.V4.Model.Segment.rngConsume,
      Soundness.V4.Model.Segment.rngProvide, rngTblZk, ite_false, Bool.false_eq_true,
      hintTbl_height, conflictTbl_height]
    ring
  · simp only [zA_tlen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zA_t0, zA_t1,
      zA_t2, zA_t3, zA_t4, zkInput_rng, zkDerived_rng, zkHint_rng, zkConflict_rng, zkRng_rng]
    simp only [segOfZk, dOff, Soundness.V4.Model.Segment.rngConsume,
      Soundness.V4.Model.Segment.rngProvide, rngTblZk, ite_true, hintTbl_height,
      conflictTbl_height]
    ring

/-- ANCHOR: nothing outside shard `0`; in shard `0`, the three anchored line tables' `id ×
is_first` and `T_input`'s `id + 1 × −3·is_final`. -/
theorem shardZk_anchor (x : F) :
    netCount (shardOccsOf S main pre) 0 [x] =
      if w then
        (∑ j ∈ Finset.range (2 ^ S.db 1), if main 1 j 0 = x then main 1 j 7 else 0) +
        (∑ j ∈ Finset.range (2 ^ S.db 2), if main 2 j 0 = x then main 2 j 11 else 0) +
        (∑ j ∈ Finset.range (2 ^ S.db 3), if main 3 j 0 = x then main 3 j 8 else 0) +
        (∑ j ∈ Finset.range (2 ^ S.db 0), if pre 0 j 0 + 1 = x then -(3 * pre 0 j 6) else 0)
      else 0 := by
  rw [netCount_shardOccsOf]
  simp only [ShardShape.air, hairs]
  cases w
  · simp only [zA_flen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zA_f0, zA_f1,
      zA_f2, zA_f3, zkDerived_anchor, zkHint_anchor, zkConflict_anchor, zkRng_anchor,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [zA_tlen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zA_t0, zA_t1,
      zA_t2, zA_t3, zA_t4, zkInput_anchor, zkDerived_anchor, zkHint_anchor, zkConflict_anchor,
      zkRng_anchor, ↓reduceIte]
    ring

end

/-! ## All shards -/

/-- The lookup occurrences of `n` shards given by their row shapes and cells (the cells are
those of the trace subgroup: the IOP half instantiates them with the oracles' values on `⟨ω_{db−1}⟩`). -/
def jointOccsOf (n : ℕ) (S : ℕ → ShardShape) (main pre : ℕ → ℕ → ℕ → ℕ → Fp) : List Occ :=
  (List.range n).flatMap fun k => shardOccsOf (S k) (main k) (pre k)

theorem netCount_jointOccsOf (n : ℕ) (S : ℕ → ShardShape) (main pre : ℕ → ℕ → ℕ → ℕ → Fp)
    (b : ℕ) (t : List Fp) :
    netCount (jointOccsOf n S main pre) b t =
      ∑ k ∈ Finset.range n, netCount (shardOccsOf (S k) (main k) (pre k)) b t := by
  rw [Bridge.netCount_eq, jointOccsOf, Bridge.sum_map_flatMap, Bridge.list_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Bridge.netCount_eq]

/-- The non-ZK `jointOccs` is `jointOccsOf` at the oracles' cells. -/
theorem jointOccs_eq_of (n : ℕ) (S : ℕ → ShardShape) (O : ℕ → Oracles) :
    jointOccs n S O = jointOccsOf n S (fun k => mainCell (O k) (S k)) (fun k => preCell (O k) (S k)) :=
  rfl

end Verifier.V4.Zk
