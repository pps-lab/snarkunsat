import Verifier.V4.Proof.BridgeRows

/-!
# The local constraints of the sharded model, from the AIR rows

`DerivedOK`, `HintOK`, `ConflictOK` (`Soundness/V4/Model/Constraints.lean`) for the tables
built from a shard's cells (`derivedTbl`, `hintTbl`, `conflictTbl`), each field from one
row equation of `Verifier/V4/Proof/BridgeRows.lean`.  The model's publics are the cells'
publics shifted by `−1` (ids) and `is_final` unchanged; the model's id-valued columns are
the cells shifted by `−1`, which every constraint absorbs (`linear_combination`).
-/

namespace Verifier.V4

open Soundness.Model (F)
open Soundness.V4.Model (DerivedOK HintOK ConflictOK)

section
variable {n : ℕ} {main pre : ℕ → ℕ → Fp} {pub : List Fp} {s e fin : Fp}

theorem derivedOK_of (hr : AirRowsOK DerivedAir.air n main pre pub) (hn : 0 < n)
    (hs : pub.getD 0 0 = s) (he : pub.getD 1 0 = e) (hf : pub.getD 2 0 = fin) :
    DerivedOK (derivedTbl n main) (s - 1) (e - 1) fin := by
  have R0 := derived_row0 hr hn
  have RL := derived_rowL hr hn
  rw [hs, he, hf] at R0 RL
  refine
    { bool_isLast := fun i hi => (derived_rowEqs hr hi).bL
      bool_isReal := fun i hi => (derived_rowEqs hr hi).bR
      first_isReal := by have := R0.fReal; simp only [derivedTbl]; linear_combination this
      first_id := by have := R0.fId; simp only [derivedTbl]; linear_combination this
      first_pos := by have := R0.fPos; simp only [derivedTbl]; linear_combination this
      d1 := fun i hi => by
        have := (derived_rowT hr hi).tId; simp only [derivedTbl]; linear_combination this
      d2step := fun i hi => by
        have := (derived_rowT hr hi).tPos; simp only [derivedTbl]; linear_combination this
      d2reset := fun i hi => by
        have := (derived_rowT hr hi).tPosR; simp only [derivedTbl]; linear_combination this
      d5mono := fun i hi => by
        have := (derived_rowT hr hi).tReal; simp only [derivedTbl]; linear_combination this
      d5use := fun i hi => (derived_rowEqs hr hi).gUse
      d5mult := fun i hi => (derived_rowEqs hr hi).gMult
      d6 := fun i hi => by
        have := (derived_rowT hr hi).t6; simp only [derivedTbl]; linear_combination this
      d6last := by have := RL.l6; simp only [derivedTbl]; linear_combination this
      d7 := fun i hi => by
        have := (derived_rowT hr hi).t7
        rw [he, hf] at this
        simp only [derivedTbl]; linear_combination this
      d7last := by have := RL.l7; simp only [derivedTbl]; linear_combination this }

theorem hintOK_of (hr : AirRowsOK HintAir.air n main pre pub) (hn : 0 < n)
    (hs : pub.getD 0 0 = s) (he : pub.getD 1 0 = e) :
    HintOK (hintTbl n main) (s - 1) (e - 1) := by
  have R0 := hint_row0 hr hn
  have RL := hint_rowL hr hn
  rw [hs, he] at R0 RL
  refine
    { bool_isUnit := fun i hi => (hint_rowEqs hr hi).bU
      bool_seen := fun i hi => (hint_rowEqs hr hi).bS
      bool_last := fun i hi => (hint_rowEqs hr hi).bL
      bool_isReal := fun i hi => (hint_rowEqs hr hi).bR
      first_pos := by have := R0.fPos; simp only [hintTbl]; linear_combination this
      first_seen := by have := R0.fSeen; simp only [hintTbl]; linear_combination this
      first_isReal := by have := R0.fReal; simp only [hintTbl]; linear_combination this
      first_hidx := by have := R0.fHidx; simp only [hintTbl]; linear_combination this
      first_line := by have := R0.fLine; simp only [hintTbl]; linear_combination this
      h1h := fun i hi => by
        have := (hint_rowT hr hi).tH; simp only [hintTbl]; linear_combination this
      h1hidx := fun i hi => by
        have := (hint_rowT hr hi).tHidx; simp only [hintTbl]; linear_combination this
      h2step := fun i hi => by
        have := (hint_rowT hr hi).tPos; simp only [hintTbl]; linear_combination this
      h2reset := fun i hi => by
        have := (hint_rowT hr hi).tPosR; simp only [hintTbl]; linear_combination this
      h4 := fun i hi => by
        have := (hint_rowT hr hi).tSeen; simp only [hintTbl]; linear_combination this
      h4last := fun i hi => (hint_rowEqs hr hi).h4last
      h6mono := fun i hi => by
        have := (hint_rowT hr hi).tReal; simp only [hintTbl]; linear_combination this
      h6unit := fun i hi => (hint_rowEqs hr hi).gUnit
      h6last := fun i hi => (hint_rowEqs hr hi).gLast
      h6mult := fun i hi => (hint_rowEqs hr hi).gMultR
      h7 := fun i hi => (hint_rowEqs hr hi).gMultU
      h8line := fun i hi => by
        have := (hint_rowT hr hi).tLine; simp only [hintTbl]; linear_combination this
      h8step := fun i hi => by
        have := (hint_rowT hr hi).tStep; simp only [hintTbl]; linear_combination this
      h8reset := fun i hi => by
        have := (hint_rowT hr hi).tReset; simp only [hintTbl]; linear_combination this
      h9 := fun i hi => by
        have := (hint_rowT hr hi).t9; simp only [hintTbl]; linear_combination this
      h9line := fun i hi => by
        have := (hint_rowT hr hi).t9line
        rw [he] at this
        simp only [hintTbl]; linear_combination this
      h9last := by have := RL.l9; simp only [hintTbl]; linear_combination this
      h9lineLast := by have := RL.l9line; simp only [hintTbl]; linear_combination this }

theorem conflictOK_of (hr : AirRowsOK ConflictAir.air n main pre pub) (hn : 0 < n)
    (hs : pub.getD 0 0 = s) (he : pub.getD 1 0 = e) :
    ConflictOK (conflictTbl n main) (s - 1) (e - 1) := by
  have R0 := conflict_row0 hr hn
  have RL := conflict_rowL hr hn
  rw [hs, he] at R0 RL
  refine
    { bool_last := fun i hi => (conflict_rowEqs hr hi).bL
      bool_isReal := fun i hi => (conflict_rowEqs hr hi).bR
      first_isReal := by have := R0.fReal; simp only [conflictTbl]; linear_combination this
      first_line := by have := R0.fLine; simp only [conflictTbl]; linear_combination this
      first_pos := by have := R0.fPos; simp only [conflictTbl]; linear_combination this
      c1 := fun i hi => by
        have := (conflict_rowT hr hi).tLine; simp only [conflictTbl]; linear_combination this
      c2 := fun i hi => by
        have := (conflict_rowT hr hi).tH; simp only [conflictTbl]; linear_combination this
      c3step := fun i hi => by
        have := (conflict_rowT hr hi).tPos; simp only [conflictTbl]; linear_combination this
      c3reset := fun i hi => by
        have := (conflict_rowT hr hi).tPosR; simp only [conflictTbl]; linear_combination this
      c6mono := fun i hi => by
        have := (conflict_rowT hr hi).tReal; simp only [conflictTbl]; linear_combination this
      c6last := fun i hi => (conflict_rowEqs hr hi).gLast
      c7 := fun i hi => by
        have := (conflict_rowT hr hi).t7; simp only [conflictTbl]; linear_combination this
      c7last := by have := RL.l7; simp only [conflictTbl]; linear_combination this
      c8 := fun i hi => by
        have := (conflict_rowT hr hi).t8
        rw [he] at this
        simp only [conflictTbl]; linear_combination this
      c8last := by have := RL.l8; simp only [conflictTbl]; linear_combination this }

end

end Verifier.V4
