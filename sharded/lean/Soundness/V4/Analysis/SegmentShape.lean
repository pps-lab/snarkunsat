import Soundness.V4.Analysis.Layout
import Soundness.V4.Analysis.DerivedShape
import Soundness.V4.Analysis.ConflictShape
import Soundness.V4.Analysis.HintLine
import Soundness.V4.Analysis.AllRows
import Soundness.Analysis.StepCountMono

/-!
# Each shard's tables, under the publics `shard_specs` derives

`ValidShardedTrace` hands every shard its AIR constraints with field-valued publics; this
file casts them back to the naturals `(shardStart k, idEnds k, [k is last])` so that the
per-table shape theorems apply, and draws the consequence the cross-shard argument rests on:
**a real row of shard `k` carries an id/line in `[shardStart k, idEnds k]`** (minus `is_final`
for `T_derived`).  Together with `owner_unique`, a real row carrying line `j` lives in the
owner shard of `j` — so a pad row can never reach another shard's lines, and the global
read-off of a line is a single shard's.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F Formula goldilocks)
open Soundness.Analysis (stepCount stepCount_mono)
open Soundness.V4.Model

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- `T_derived` of shard `k`, with natural publics. -/
theorem seg_derivedOK (hv : ValidShardedTrace m n L Φ tr) {k : ℕ} (hk : k < tr.numSegs) :
    DerivedOK (tr.seg k).derived (shardStart n tr.idEnds k : F) (tr.idEnds k : F)
      (finalNat tr.numSegs k : F) := by
  have h := hv.derivedOK k hk
  rwa [hv.pub_idStart k hk, hv.pub_idEnd k hk, seg_isFinal hv hk] at h

/-- `T_hint` of shard `k`, with natural publics. -/
theorem seg_hintOK (hv : ValidShardedTrace m n L Φ tr) {k : ℕ} (hk : k < tr.numSegs) :
    HintOK (tr.seg k).hint (shardStart n tr.idEnds k : F) (tr.idEnds k : F) := by
  have h := hv.hintOK k hk
  rwa [hv.pub_idStart k hk, hv.pub_idEnd k hk] at h

/-- `T_conflict` of shard `k`, with natural publics. -/
theorem seg_conflictOK (hv : ValidShardedTrace m n L Φ tr) {k : ℕ} (hk : k < tr.numSegs) :
    ConflictOK (tr.seg k).conflict (shardStart n tr.idEnds k : F) (tr.idEnds k : F) := by
  have h := hv.conflictOK k hk
  rwa [hv.pub_idStart k hk, hv.pub_idEnd k hk] at h

/-- The real rows of shard `k`'s `T_derived` carry ids in `[shardStart k, idEnds k - f]`. -/
theorem derived_real_id (hv : ValidShardedTrace m n L Φ tr) {k r : ℕ} (hk : k < tr.numSegs)
    (hr : r < (tr.seg k).derived.height) (hreal : (tr.seg k).derived.isReal r = 1) :
    ∃ d : ℕ, (tr.seg k).derived.id r = (d : F) ∧ shardStart n tr.idEnds k ≤ d ∧
      d + finalNat tr.numSegs k ≤ tr.idEnds k := by
  obtain ⟨⟨hD1, hD⟩, -, -⟩ := hv.heightBound k hk
  obtain ⟨R, hR1, hRN, hre, hramp, -, hend⟩ := derived_shape (finalNat_le _ _)
    (seg_derivedOK hv hk) hD1 hD (hv.idEnds_ge k hk) (hv.idEnds_lt k hk)
  have hrR := (hre r hr).1.1 hreal
  have := stepCount_mono (tr.seg k).derived.isLast (show r ≤ R - 1 by omega)
  exact ⟨_, (hramp r hr).1, by omega, by omega⟩

/-- The real rows of shard `k`'s `T_hint` carry lines in `[shardStart k, idEnds k]`. -/
theorem hint_real_line (hv : ValidShardedTrace m n L Φ tr) {k r : ℕ} (hk : k < tr.numSegs)
    (hr : r < (tr.seg k).hint.height) (hreal : (tr.seg k).hint.isReal r = 1) :
    ∃ d : ℕ, (tr.seg k).hint.line r = (d : F) ∧ shardStart n tr.idEnds k ≤ d ∧
      d ≤ tr.idEnds k := by
  obtain ⟨-, ⟨hH1, hH⟩, -⟩ := hv.heightBound k hk
  obtain ⟨R, hR1, hRN, hre, hramp, -, hend⟩ := hint_shape (seg_hintOK hv hk) hH1 hH
    (hv.idEnds_ge k hk) (hv.idEnds_lt k hk)
  have hrR := (hre r hr).1.1 hreal
  have := stepCount_mono (hintDelta (tr.seg k).hint) (show r ≤ R - 1 by omega)
  exact ⟨_, (hramp r hr).1, by omega, by omega⟩

/-- The real rows of shard `k`'s `T_conflict` carry lines in `[shardStart k, idEnds k]`. -/
theorem conflict_real_line (hv : ValidShardedTrace m n L Φ tr) {k r : ℕ}
    (hk : k < tr.numSegs) (hr : r < (tr.seg k).conflict.height)
    (hreal : (tr.seg k).conflict.isReal r = 1) :
    ∃ d : ℕ, (tr.seg k).conflict.line r = (d : F) ∧ shardStart n tr.idEnds k ≤ d ∧
      d ≤ tr.idEnds k := by
  obtain ⟨-, -, ⟨hC1, hC⟩⟩ := hv.heightBound k hk
  obtain ⟨R, hR1, hRN, hre, hramp, -, hend⟩ := conflict_shape (seg_conflictOK hv hk) hC1 hC
    (hv.idEnds_ge k hk) (hv.idEnds_lt k hk)
  have hrR := (hre r hr).1.1 hreal
  have := stepCount_mono (tr.seg k).conflict.last (show r ≤ R - 1 by omega)
  exact ⟨_, (hramp r hr).1, by omega, by omega⟩

/-- Ids and lines on real rows are below `2^29`, so their casts are injective. -/
theorem id_cast_inj {d j : ℕ} (hd : d < 2 ^ 29) (hj : j < 2 ^ 29) (h : (d : F) = (j : F)) :
    d = j := by
  have := goldilocks_gt
  exact natCast_inj (by omega) (by omega) h

/-- **A line's hint rows live in its owner shard.** -/
theorem hint_line_owner (hv : ValidShardedTrace m n L Φ tr) {j k k' r : ℕ}
    (hk : k < tr.numSegs) (hj1 : shardStart n tr.idEnds k ≤ j) (hj2 : j ≤ tr.idEnds k)
    (hk' : k' < tr.numSegs) (hr : r < (tr.seg k').hint.height)
    (hreal : (tr.seg k').hint.isReal r = 1) (hline : (tr.seg k').hint.line r = (j : F)) :
    k' = k := by
  obtain ⟨d, hd, h1, h2⟩ := hint_real_line hv hk' hr hreal
  rw [hd] at hline
  have := id_cast_inj (lt_of_le_of_lt h2 (hv.idEnds_lt k' hk'))
    (lt_of_le_of_lt hj2 (hv.idEnds_lt k hk)) hline
  subst this
  exact owner_unique hv hk' hk h1 h2 hj1 hj2

/-- **A line's conflict rows live in its owner shard.** -/
theorem conflict_line_owner (hv : ValidShardedTrace m n L Φ tr) {j k k' r : ℕ}
    (hk : k < tr.numSegs) (hj1 : shardStart n tr.idEnds k ≤ j) (hj2 : j ≤ tr.idEnds k)
    (hk' : k' < tr.numSegs) (hr : r < (tr.seg k').conflict.height)
    (hreal : (tr.seg k').conflict.isReal r = 1)
    (hline : (tr.seg k').conflict.line r = (j : F)) : k' = k := by
  obtain ⟨d, hd, h1, h2⟩ := conflict_real_line hv hk' hr hreal
  rw [hd] at hline
  have := id_cast_inj (lt_of_le_of_lt h2 (hv.idEnds_lt k' hk'))
    (lt_of_le_of_lt hj2 (hv.idEnds_lt k hk)) hline
  subst this
  exact owner_unique hv hk' hk h1 h2 hj1 hj2

/-- **A clause's derived rows live in its owner shard.** -/
theorem derived_id_owner (hv : ValidShardedTrace m n L Φ tr) {j k k' r : ℕ}
    (hk : k < tr.numSegs) (hj1 : shardStart n tr.idEnds k ≤ j) (hj2 : j ≤ tr.idEnds k)
    (hk' : k' < tr.numSegs) (hr : r < (tr.seg k').derived.height)
    (hreal : (tr.seg k').derived.isReal r = 1) (hid : (tr.seg k').derived.id r = (j : F)) :
    k' = k := by
  obtain ⟨d, hd, h1, h2⟩ := derived_real_id hv hk' hr hreal
  rw [hd] at hid
  have := id_cast_inj (by have := hv.idEnds_lt k' hk'; omega)
    (lt_of_le_of_lt hj2 (hv.idEnds_lt k hk)) hid
  subst this
  exact owner_unique hv hk' hk h1 (by omega) hj1 hj2

end Soundness.V4.Analysis
