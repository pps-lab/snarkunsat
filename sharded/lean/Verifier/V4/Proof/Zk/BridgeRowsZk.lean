import Verifier.V4.Proof.Zk.BridgeRunZk
import Soundness.V4.Private.Model


set_option autoImplicit false

/-!
# Unpacking the ZK AIR rows

The ZK analogue of `V4/Proof/BridgeRows.lean`: for each ZK AIR of `zkShardAirs`
(`V4/Exec/ZkAir.lean`, private shard boundaries), `AirRowsOK` on a row `j` is unpacked into
its base constraints in emission order (`*_rowEqsZk`), in the indicator vocabulary of
`BridgeRows.lean` (`f`, `t`, `l` the first/transition/last-row indicators).  The plain line
tables (shards `≥ 1`) give the `*RowZk` structures of `Zk/BridgeForms.lean`; the anchored line
tables (shard `0`) give `*RowZkA`, where the row-0 anchor `id = id_start` is replaced by
`is_first = 1` on the first row and `is_first' = 0` on transitions.

`derivedOKp_zk`, `hintOKp_zk`, `conflictOKp_zk` then give the private-boundary model's local
constraints (`Soundness.V4.Private`), with the anchored tables' `id_start` supplied by the
ANCHOR bus (row `0`'s id).  Ids are shifted by `−1` (`derivedTbl`, …), which every constraint
absorbs.
-/

namespace Verifier.V4.Zk

open Verifier Verifier.V4
open Verifier.Bridge (eval_add' eval_sub' eval_mul' eval_neg' eval_ofNat' eval_var')
open Soundness.V4.Private (DerivedOKp HintOKp ConflictOKp)

/-! ## Row structures of the ZK-only AIRs -/

/-- `ZkInputAir::eval` on one row, in emission order (I1'–I8'): `a` the skeleton row
(`id 0, pos 1, lit 2, is_last 3, is_real 4, inv 5, is_final 6`), `b` the next skeleton row,
`u` the main row (`use`).  I8' is the nonzero check `lit · inv = is_real`. -/
structure InputRowZk (a b u : ℕ → Fp) (f t l : Fp) : Prop where
  bL : a 3 * (a 3 - 1) = 0
  bR : a 4 * (a 4 - 1) = 0
  bF : a 6 * (a 6 - 1) = 0
  fId : f * (a 0 - 1) = 0
  fPos : f * (a 1 - 1) = 0
  fReal : f * (a 4 - 1) = 0
  tId : t * (b 4 * (b 0 - a 0 - a 3)) = 0
  tPos : t * ((1 - a 3) * (b 1 - a 1 - b 4)) = 0
  tPosR : t * (a 3 * (b 1 - b 4)) = 0
  tReal : t * ((1 - a 4) * b 4) = 0
  pId : (1 - a 4) * a 0 = 0
  pPos : (1 - a 4) * a 1 = 0
  pLit : (1 - a 4) * a 2 = 0
  pLast : (1 - a 4) * a 3 = 0
  pInv : (1 - a 4) * a 5 = 0
  pUse : (1 - a 4) * u 0 = 0
  t6 : t * ((a 4 - b 4) * (1 - a 3)) = 0
  lReal : l * a 4 = 0
  t7 : t * (a 6 - (a 4 - b 4)) = 0
  pFin : (1 - a 4) * a 6 = 0
  i8 : a 2 * a 5 - a 4 = 0

/-- `ZkRangeAir::eval` on one row: `val = 0` on the first row, `val' = val + 1`. -/
structure RangeRowZk (a b : ℕ → Fp) (f t : Fp) : Prop where
  fVal : f * a 0 = 0
  tVal : t * (b 0 - a 0 - 1) = 0

/-- The anchored `T_derived` row: `DerivedRowZk` with `fId` replaced by `is_first` (column `7`)
`= 1` on the first row and `= 0` on every next row. -/
structure DerivedRowZkA (a b : ℕ → Fp) (f t l : Fp) : Prop where
  bL : a 3 * (a 3 - 1) = 0
  bR : a 6 * (a 6 - 1) = 0
  fReal : f * (a 6 - 1) = 0
  fFirst : f * (a 7 - 1) = 0
  tFirst : t * b 7 = 0
  fPos : f * (a 1 - 1) = 0
  tId : t * (b 0 - a 0 - a 3) = 0
  tPos : t * ((a 3 - 1) * (a 1 - b 1 + 1)) = 0
  tPosR : t * (a 3 * (b 1 - 1)) = 0
  tReal : t * ((1 - a 6) * b 6) = 0
  gUse : (1 - a 6) * a 4 = 0
  t6 : t * ((a 6 - b 6) * (1 - a 3)) = 0
  lReal : l * a 6 = 0

/-- The anchored `T_hint` row: `HintRowZk` with `fLine` replaced by `is_first` (column `11`). -/
structure HintRowZkA (a b : ℕ → Fp) (f t l : Fp) : Prop where
  bU : a 5 * (a 5 - 1) = 0
  bS : a 7 * (a 7 - 1) = 0
  bL : a 8 * (a 8 - 1) = 0
  bR : a 10 * (a 10 - 1) = 0
  fPos : f * (a 3 - 1) = 0
  fSeen : f * (a 7 - a 5) = 0
  fReal : f * (a 10 - 1) = 0
  fHidx : f * (a 2 - 1) = 0
  fFirst : f * (a 11 - 1) = 0
  tFirst : t * b 11 = 0
  tH : t * ((1 - a 8) * (b 1 - a 1)) = 0
  tHidx : t * ((1 - a 8) * (b 2 - a 2)) = 0
  tPos : t * ((1 - a 8) * (b 3 - a 3 - 1)) = 0
  tPosR : t * (a 8 * (b 3 - 1)) = 0
  h4last : a 8 * (a 7 - 1) = 0
  tSeenZk : t * (b 10 * (b 7 - a 7 + a 8 - b 5)) = 0
  tReal : t * ((1 - a 10) * b 10) = 0
  gUnit : (1 - a 10) * (1 - a 5) = 0
  gLast : (1 - a 10) * a 8 = 0
  gMultR : (1 - a 10) * a 9 = 0
  gMultU : (1 - a 5) * a 9 = 0
  tLine : t * ((1 - a 8) * (b 0 - a 0)) = 0
  tStepZk : t * ((a 8 - (b 0 - a 0)) * (b 2 - a 2 - 1)) = 0
  tReset : t * ((b 0 - a 0) * (b 2 - 1)) = 0
  t9 : t * ((a 10 - b 10) * (1 - (b 0 - a 0))) = 0
  lReal : l * a 10 = 0

/-- The anchored `T_conflict` row: `ConflictRowZk` with `fLine` replaced by `is_first`
(column `8`). -/
structure ConflictRowZkA (a b : ℕ → Fp) (f t l : Fp) : Prop where
  bL : a 5 * (a 5 - 1) = 0
  bR : a 7 * (a 7 - 1) = 0
  fReal : f * (a 7 - 1) = 0
  fFirst : f * (a 8 - 1) = 0
  tFirst : t * b 8 = 0
  fPos : f * (a 2 - 1) = 0
  tLine : t * (b 0 - a 0 - a 5) = 0
  tH : t * ((1 - a 5) * (b 1 - a 1)) = 0
  tPos : t * ((1 - a 5) * (b 2 - a 2 - 1)) = 0
  tPosR : t * (a 5 * (b 2 - 1)) = 0
  tReal : t * ((1 - a 7) * b 7) = 0
  gLast : (1 - a 7) * a 5 = 0
  t7 : t * ((a 7 - b 7) * (1 - a 5)) = 0
  lReal : l * a 7 = 0

/-! ## Row equations, decided from the ZK AIR data -/

section
variable {n : ℕ} {main pre : ℕ → ℕ → Fp} {pub : List Fp}

theorem input_rowEqsZk (h : AirRowsOK ZkInputAir.air n main pre pub) {j : ℕ} (hj : j < n) :
    InputRowZk (pre j) (pre ((j + 1) % n)) (main j) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0) := by
  have hC := h j hj
  simp only [ZkInputAir.air, ZkInputAir.base, ZkInputAir.pad, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, boolC, m, p, pn, isFirst,
    isTrans, isLastRow, eval_add', eval_sub', eval_mul', eval_ofNat', eval_var', rowAssign,
    Int.cast_one, Nat.cast_one] at hC
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20⟩

theorem range_rowEqsZk (h : AirRowsOK ZkRangeAir.air n main pre pub) {j : ℕ} (hj : j < n) :
    RangeRowZk (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) := by
  have hC := h j hj
  simp only [ZkRangeAir.air, ZkRangeAir.base, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp, or_false, forall_eq, m, m', isFirst, isTrans, eval_sub', eval_mul',
    eval_ofNat', eval_var', rowAssign, Int.cast_one] at hC
  exact ⟨hC.1, hC.2⟩

theorem derived_rowEqsZk (h : AirRowsOK (ZkDerivedAir.air false) n main pre pub) {j : ℕ}
    (hj : j < n) :
    DerivedRowZk (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0) (pub.getD 0 0) := by
  have hC := h j hj
  simp only [ZkDerivedAir.air, ZkDerivedAir.base, ZkDerivedAir.anchor,
    Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, boolC, m, m', pv, isFirst,
    isTrans, isLastRow, eval_add', eval_sub', eval_mul', eval_ofNat', eval_var', rowAssign,
    Int.cast_one, Nat.cast_one] at hC
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem derived_rowEqsZkA (h : AirRowsOK (ZkDerivedAir.air true) n main pre pub) {j : ℕ}
    (hj : j < n) :
    DerivedRowZkA (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0) := by
  have hC := h j hj
  simp only [ZkDerivedAir.air, ZkDerivedAir.base, ZkDerivedAir.anchor,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, boolC, m, m', pv, isFirst,
    isTrans, isLastRow, eval_add', eval_sub', eval_mul', eval_ofNat', eval_var', rowAssign,
    Int.cast_one, Nat.cast_one] at hC
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem hint_rowEqsZk (h : AirRowsOK (ZkHintAir.air false) n main pre pub) {j : ℕ}
    (hj : j < n) :
    HintRowZk (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0) (pub.getD 0 0) := by
  have hC := h j hj
  simp only [ZkHintAir.air, ZkHintAir.base, ZkHintAir.anchor, HintAir.delta,
    Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, boolC, m, m', pv, isFirst,
    isTrans, isLastRow, eval_add', eval_sub', eval_mul', eval_ofNat', eval_var', rowAssign,
    Int.cast_one, Nat.cast_one] at hC
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩

theorem hint_rowEqsZkA (h : AirRowsOK (ZkHintAir.air true) n main pre pub) {j : ℕ}
    (hj : j < n) :
    HintRowZkA (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0) := by
  have hC := h j hj
  simp only [ZkHintAir.air, ZkHintAir.base, ZkHintAir.anchor, HintAir.delta,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, boolC, m, m', pv, isFirst,
    isTrans, isLastRow, eval_add', eval_sub', eval_mul', eval_ofNat', eval_var', rowAssign,
    Int.cast_one, Nat.cast_one] at hC
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩

theorem conflict_rowEqsZk (h : AirRowsOK (ZkConflictAir.air false) n main pre pub) {j : ℕ}
    (hj : j < n) :
    ConflictRowZk (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0) (pub.getD 0 0) := by
  have hC := h j hj
  simp only [ZkConflictAir.air, ZkConflictAir.base, ZkConflictAir.anchor,
    Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, boolC, m, m', pv, isFirst,
    isTrans, isLastRow, eval_add', eval_sub', eval_mul', eval_ofNat', eval_var', rowAssign,
    Int.cast_one, Nat.cast_one] at hC
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem conflict_rowEqsZkA (h : AirRowsOK (ZkConflictAir.air true) n main pre pub) {j : ℕ}
    (hj : j < n) :
    ConflictRowZkA (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0) := by
  have hC := h j hj
  simp only [ZkConflictAir.air, ZkConflictAir.base, ZkConflictAir.anchor,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, boolC, m, m', pv, isFirst,
    isTrans, isLastRow, eval_add', eval_sub', eval_mul', eval_ofNat', eval_var', rowAssign,
    Int.cast_one, Nat.cast_one] at hC
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end

/-! ## The indicators on transition and last rows -/

/-- A transition row, from the cyclic form. -/
theorem ind_T {n j : ℕ} (hj : j + 1 < n) :
    (j + 1) % n = j + 1 ∧ (if j + 1 = n then (0 : Fp) else 1) = 1 ∧
      (if j + 1 = n then (1 : Fp) else 0) = 0 := by
  refine ⟨Nat.mod_eq_of_lt hj, ?_, ?_⟩ <;> simp [show j + 1 ≠ n by omega]

/-- The last-row indicator on the last row. -/
theorem ind_L {n : ℕ} (hn : 0 < n) : (if n - 1 + 1 = n then (1 : Fp) else 0) = 1 := by
  simp [show n - 1 + 1 = n by omega]

/-- The first-row indicator on row `0`. -/
theorem ind_F : (if (0 : ℕ) = 0 then (1 : Fp) else 0) = 1 := by simp

/-- The first-row anchor of an anchored table, once the bus has fixed row `0`'s id. -/
theorem first_anchor {x : ℕ → Fp} {s : Fp} (h0 : x 0 = s) (j : ℕ) :
    (if j = 0 then (1 : Fp) else 0) * (x j - s) = 0 := by
  split_ifs with hj
  · subst hj; rw [h0, sub_self, mul_zero]
  · exact zero_mul _

/-! ## The local constraints of the private-boundary model, from the ZK rows -/

section
variable {n : ℕ} {main pre : ℕ → ℕ → Fp} {pub : List Fp} {s : Fp}

/-- The plain `T_derived` row equations for both kinds of table: plain (`w = false`,
`id_start` the public) or anchored (`w = true`, row `0`'s id `s`, fixed by ANCHOR). -/
theorem derived_rowsZk {w : Bool} (hr : AirRowsOK (ZkDerivedAir.air w) n main pre pub)
    (hs : if w then main 0 0 = s else pub.getD 0 0 = s) :
    ∀ j < n, DerivedRowZk (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0) s := by
  intro j hj
  cases w
  · have R := derived_rowEqsZk hr hj
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    rw [hs] at R; exact R
  · have R := derived_rowEqsZkA hr hj
    simp only [↓reduceIte] at hs
    exact
      { bL := R.bL, bR := R.bR, fReal := R.fReal,
        fId := first_anchor (x := fun j => main j 0) hs j, fPos := R.fPos, tId := R.tId,
        tPos := R.tPos, tPosR := R.tPosR, tReal := R.tReal, gUse := R.gUse, t6 := R.t6,
        lReal := R.lReal }

/-- The plain `T_hint` row equations for both kinds of table (see `derived_rowsZk`). -/
theorem hint_rowsZk {w : Bool} (hr : AirRowsOK (ZkHintAir.air w) n main pre pub)
    (hs : if w then main 0 0 = s else pub.getD 0 0 = s) :
    ∀ j < n, HintRowZk (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0) s := by
  intro j hj
  cases w
  · have R := hint_rowEqsZk hr hj
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    rw [hs] at R; exact R
  · have R := hint_rowEqsZkA hr hj
    simp only [↓reduceIte] at hs
    exact
      { bU := R.bU, bS := R.bS, bL := R.bL, bR := R.bR, fPos := R.fPos, fSeen := R.fSeen,
        fReal := R.fReal, fHidx := R.fHidx, fLine := first_anchor (x := fun j => main j 0) hs j,
        tH := R.tH, tHidx := R.tHidx, tPos := R.tPos, tPosR := R.tPosR, h4last := R.h4last,
        tSeenZk := R.tSeenZk, tReal := R.tReal, gUnit := R.gUnit, gLast := R.gLast,
        gMultR := R.gMultR, gMultU := R.gMultU, tLine := R.tLine, tStepZk := R.tStepZk,
        tReset := R.tReset, t9 := R.t9, lReal := R.lReal }

/-- The plain `T_conflict` row equations for both kinds of table (see `derived_rowsZk`). -/
theorem conflict_rowsZk {w : Bool} (hr : AirRowsOK (ZkConflictAir.air w) n main pre pub)
    (hs : if w then main 0 0 = s else pub.getD 0 0 = s) :
    ∀ j < n, ConflictRowZk (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0) s := by
  intro j hj
  cases w
  · have R := conflict_rowEqsZk hr hj
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    rw [hs] at R; exact R
  · have R := conflict_rowEqsZkA hr hj
    simp only [↓reduceIte] at hs
    exact
      { bL := R.bL, bR := R.bR, fReal := R.fReal,
        fLine := first_anchor (x := fun j => main j 0) hs j, fPos := R.fPos,
        tLine := R.tLine, tH := R.tH, tPos := R.tPos, tPosR := R.tPosR, tReal := R.tReal,
        gLast := R.gLast, t7 := R.t7, lReal := R.lReal }

/-- `DerivedOKp` from the ZK rows, with the model's `id_start = s − 1` (ids shifted by `−1`). -/
theorem derivedOKp_zk {w : Bool} (hr : AirRowsOK (ZkDerivedAir.air w) n main pre pub)
    (hn : 0 < n) (hs : if w then main 0 0 = s else pub.getD 0 0 = s) :
    DerivedOKp (derivedTbl n main) (s - 1) := by
  have R := derived_rowsZk hr hs
  have RT : ∀ i, i + 1 < n →
      DerivedRowZk (main i) (main (i + 1)) (if i = 0 then 1 else 0) 1 0 s := by
    intro i hi
    have R' := R i (by omega)
    obtain ⟨e1, e2, e3⟩ := ind_T (n := n) hi
    rw [e1, e2, e3] at R'; exact R'
  have R0 := R 0 hn
  have RL := R (n - 1) (by omega)
  rw [ind_F] at R0
  rw [ind_L hn] at RL
  refine
    { bool_isLast := fun i hi => (R i hi).bL
      bool_isReal := fun i hi => (R i hi).bR
      first_isReal := by have := R0.fReal; simp only [derivedTbl]; linear_combination this
      first_id := by have := R0.fId; simp only [derivedTbl]; linear_combination this
      first_pos := by have := R0.fPos; simp only [derivedTbl]; linear_combination this
      d1 := fun i hi => by
        have := (RT i hi).tId; simp only [derivedTbl]; linear_combination this
      d2step := fun i hi => by
        have := (RT i hi).tPos; simp only [derivedTbl]; linear_combination this
      d2reset := fun i hi => by
        have := (RT i hi).tPosR; simp only [derivedTbl]; linear_combination this
      d5mono := fun i hi => by
        have := (RT i hi).tReal; simp only [derivedTbl]; linear_combination this
      d5use := fun i hi => (R i hi).gUse
      d6 := fun i hi => by
        have := (RT i hi).t6; simp only [derivedTbl]; linear_combination this
      last_isReal := by have := RL.lReal; simp only [derivedTbl]; linear_combination this }

/-- `HintOKp` from the ZK rows (see `derivedOKp_zk`); H4 and H8 in the model's degree-3 forms
(`tSeen_of_zk`, `tStep_of_zk`). -/
theorem hintOKp_zk {w : Bool} (hr : AirRowsOK (ZkHintAir.air w) n main pre pub)
    (hn : 0 < n) (hs : if w then main 0 0 = s else pub.getD 0 0 = s) :
    HintOKp (hintTbl n main) (s - 1) := by
  have R := hint_rowsZk hr hs
  have RT : ∀ i, i + 1 < n →
      HintRowZk (main i) (main (i + 1)) (if i = 0 then 1 else 0) 1 0 s := by
    intro i hi
    have R' := R i (by omega)
    obtain ⟨e1, e2, e3⟩ := ind_T (n := n) hi
    rw [e1, e2, e3] at R'; exact R'
  have R0 := R 0 hn
  have RL := R (n - 1) (by omega)
  rw [ind_F] at R0
  rw [ind_L hn] at RL
  refine
    { bool_isUnit := fun i hi => (R i hi).bU
      bool_seen := fun i hi => (R i hi).bS
      bool_last := fun i hi => (R i hi).bL
      bool_isReal := fun i hi => (R i hi).bR
      first_pos := by have := R0.fPos; simp only [hintTbl]; linear_combination this
      first_seen := by have := R0.fSeen; simp only [hintTbl]; linear_combination this
      first_isReal := by have := R0.fReal; simp only [hintTbl]; linear_combination this
      first_hidx := by have := R0.fHidx; simp only [hintTbl]; linear_combination this
      first_line := by have := R0.fLine; simp only [hintTbl]; linear_combination this
      h1h := fun i hi => by
        have := (RT i hi).tH; simp only [hintTbl]; linear_combination this
      h1hidx := fun i hi => by
        have := (RT i hi).tHidx; simp only [hintTbl]; linear_combination this
      h2step := fun i hi => by
        have := (RT i hi).tPos; simp only [hintTbl]; linear_combination this
      h2reset := fun i hi => by
        have := (RT i hi).tPosR; simp only [hintTbl]; linear_combination this
      h4 := fun i hi => by
        have := tSeen_of_zk (RT i hi).tSeenZk (RT i hi).h4last
        simp only [hintTbl]; linear_combination this
      h4last := fun i hi => (R i hi).h4last
      h6mono := fun i hi => by
        have := (RT i hi).tReal; simp only [hintTbl]; linear_combination this
      h6unit := fun i hi => (R i hi).gUnit
      h6last := fun i hi => (R i hi).gLast
      h6mult := fun i hi => (R i hi).gMultR
      h7 := fun i hi => (R i hi).gMultU
      h8line := fun i hi => by
        have := (RT i hi).tLine; simp only [hintTbl]; linear_combination this
      h8step := fun i hi => by
        have := tStep_of_zk (RT i hi).tStepZk (RT i hi).tLine
        simp only [hintTbl]; linear_combination this
      h8reset := fun i hi => by
        have := (RT i hi).tReset; simp only [hintTbl]; linear_combination this
      h9 := fun i hi => by
        have := (RT i hi).t9; simp only [hintTbl]; linear_combination this
      last_isReal := by have := RL.lReal; simp only [hintTbl]; linear_combination this }

/-- `ConflictOKp` from the ZK rows (see `derivedOKp_zk`). -/
theorem conflictOKp_zk {w : Bool} (hr : AirRowsOK (ZkConflictAir.air w) n main pre pub)
    (hn : 0 < n) (hs : if w then main 0 0 = s else pub.getD 0 0 = s) :
    ConflictOKp (conflictTbl n main) (s - 1) := by
  have R := conflict_rowsZk hr hs
  have RT : ∀ i, i + 1 < n →
      ConflictRowZk (main i) (main (i + 1)) (if i = 0 then 1 else 0) 1 0 s := by
    intro i hi
    have R' := R i (by omega)
    obtain ⟨e1, e2, e3⟩ := ind_T (n := n) hi
    rw [e1, e2, e3] at R'; exact R'
  have R0 := R 0 hn
  have RL := R (n - 1) (by omega)
  rw [ind_F] at R0
  rw [ind_L hn] at RL
  refine
    { bool_last := fun i hi => (R i hi).bL
      bool_isReal := fun i hi => (R i hi).bR
      first_isReal := by have := R0.fReal; simp only [conflictTbl]; linear_combination this
      first_line := by have := R0.fLine; simp only [conflictTbl]; linear_combination this
      first_pos := by have := R0.fPos; simp only [conflictTbl]; linear_combination this
      c1 := fun i hi => by
        have := (RT i hi).tLine; simp only [conflictTbl]; linear_combination this
      c2 := fun i hi => by
        have := (RT i hi).tH; simp only [conflictTbl]; linear_combination this
      c3step := fun i hi => by
        have := (RT i hi).tPos; simp only [conflictTbl]; linear_combination this
      c3reset := fun i hi => by
        have := (RT i hi).tPosR; simp only [conflictTbl]; linear_combination this
      c6mono := fun i hi => by
        have := (RT i hi).tReal; simp only [conflictTbl]; linear_combination this
      c6last := fun i hi => (R i hi).gLast
      c7 := fun i hi => by
        have := (RT i hi).t7; simp only [conflictTbl]; linear_combination this
      last_isReal := by have := RL.lReal; simp only [conflictTbl]; linear_combination this }

end

/-! ## `is_first` is the first-row indicator -/

/-- From `is_first = 1` on row `0` and `is_first' = 0` on every transition. -/
theorem isFirst_eq {n : ℕ} {x : ℕ → Fp}
    (h0 : 0 < n → x 0 = 1) (hT : ∀ j, j + 1 < n → x (j + 1) = 0) :
    ∀ j < n, x j = if j = 0 then 1 else 0 := by
  intro j hj
  rcases j with _ | j
  · simp [h0 hj]
  · simp [hT j hj]

end Verifier.V4.Zk
