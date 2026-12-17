import Verifier.V4.Proof.BridgeShape
import Verifier.Proof.BridgeRows
import Soundness.V4.Model.Theorem

/-!
# The segment of the sharded model built from one shard's cells

A shard's batch has its instances in `shardAirs` order: `T_input` at position `0` in shard
`0` only, then `T_derived`, `T_hint`, `T_conflict`, `T_range` at positions `dOff w + 0, …,
dOff w + 3` (`dOff w = 1` with the input, `0` without).  Row `j`, column `c` of instance
`i`'s main (preprocessed) trace is `main i j c` (`pre i j c`).

The model's columns (`Soundness.V4.Model`) are total functions read only below the height,
so they are the cells themselves, with two adjustments that no model constraint or bus can
see:

* every id-valued column (`T_input.id`, `T_derived.id`, `T_hint.line`, `T_hint.h`,
  `T_conflict.line`, `T_conflict.h`) and the publics `id_start`, `id_end` are **shifted by
  `−1`**: the code numbers input clauses from `1` (DIMACS), the model from `0`; every
  constraint and every bus tuple is invariant under the uniform shift;
* `is_final` is the field element `0`/`1` of the `ShardSpec`'s flag (`F::from_bool`).
-/

namespace Verifier.V4

open Soundness.Model (F goldilocks)
open Soundness.V4.Model (InputTable DerivedTable HintTable ConflictTable RngTable Segment)

/-- The instance position of `T_derived` in a shard's batch. -/
def dOff (w : Bool) : ℕ := if w then 1 else 0

/-- `T_input` from its cells: preprocessed `(id, pos, lit, is_last)`, main `use`. -/
def inputTbl (n : ℕ) (main pre : ℕ → ℕ → Fp) : InputTable :=
  ⟨n, fun j => pre j 0 - 1, fun j => pre j 1, fun j => pre j 2, fun j => pre j 3,
    fun j => main j 0⟩

/-- `T_derived` from its cells (`id, pos, lit, is_last, use, mult, is_real`). -/
def derivedTbl (n : ℕ) (main : ℕ → ℕ → Fp) : DerivedTable :=
  ⟨n, fun j => main j 0 - 1, fun j => main j 1, fun j => main j 2, fun j => main j 3,
    fun j => main j 4, fun j => main j 5, fun j => main j 6⟩

/-- `T_hint` from its cells (`line, h, hidx, pos, lit, is_unit, s_u, seen, last, mult,
is_real`). -/
def hintTbl (n : ℕ) (main : ℕ → ℕ → Fp) : HintTable :=
  ⟨n, fun j => main j 0 - 1, fun j => main j 1 - 1, fun j => main j 2, fun j => main j 3,
    fun j => main j 4, fun j => main j 5, fun j => main j 6, fun j => main j 7,
    fun j => main j 8, fun j => main j 9, fun j => main j 10⟩

/-- `T_conflict` from its cells (`line, h, pos, lit, s_u, last, hi, is_real`). -/
def conflictTbl (n : ℕ) (main : ℕ → ℕ → Fp) : ConflictTable :=
  ⟨n, fun j => main j 0 - 1, fun j => main j 1 - 1, fun j => main j 2, fun j => main j 3,
    fun j => main j 4, fun j => main j 5, fun j => main j 6, fun j => main j 7⟩

/-- `T_range` from its cells: preprocessed `value`, main `mult` (the model's `m16`). -/
def rngTbl (n : ℕ) (main pre : ℕ → ℕ → Fp) : RngTable :=
  ⟨n, fun j => pre j 0, fun j => main j 0⟩

/-- The segment of one shard: `w` says whether it carries `T_input`, `db` its log-heights,
`main`/`pre` its cells, `st`/`en`/`fin` its `ShardSpec` publics. -/
def segOf (w : Bool) (db : ℕ → ℕ) (main pre : ℕ → ℕ → ℕ → Fp) (st en : ℕ) (fin : Bool) :
    Segment where
  input := if w then some (inputTbl (2 ^ db 0) (main 0) (pre 0)) else none
  derived := derivedTbl (2 ^ db (dOff w)) (main (dOff w))
  hint := hintTbl (2 ^ db (dOff w + 1)) (main (dOff w + 1))
  conflict := conflictTbl (2 ^ db (dOff w + 2)) (main (dOff w + 2))
  rng := rngTbl (2 ^ db (dOff w + 3)) (main (dOff w + 3)) (pre (dOff w + 3))
  idStart := (st : F) - 1
  idEnd := (en : F) - 1
  isFinal := if fin then 1 else 0

/-! ## The AIRs at the instance positions -/

theorem shardAirs_input : (shardAirs true).getD 0 default = InputAir.air := rfl

theorem shardAirs_derived (w : Bool) : (shardAirs w).getD (dOff w) default = DerivedAir.air := by
  cases w <;> rfl

theorem shardAirs_hint (w : Bool) : (shardAirs w).getD (dOff w + 1) default = HintAir.air := by
  cases w <;> rfl

theorem shardAirs_conflict (w : Bool) :
    (shardAirs w).getD (dOff w + 2) default = ConflictAir.air := by
  cases w <;> rfl

theorem shardAirs_rng (w : Bool) : (shardAirs w).getD (dOff w + 3) default = RangeAir.air := by
  cases w <;> rfl

theorem shardAirs_length' (w : Bool) : (shardAirs w).length = dOff w + 4 := by
  cases w <;> rfl

end Verifier.V4
