import Verifier.V4.Proof.BridgeTrace

/-!
# Unpacking the v4 AIR rows

For each of the three constrained v4 AIRs, `AirRowsOK` on a row `j` is unpacked into the
list of its base constraints evaluated on the row (`*_rowEqs`), in emission order, with the
selectors as `0/1` indicators (`f` first row, `t` transition, `l` last row) and the publics
`s = id_start`, `e = id_end`, `fin = is_final`.  The specializations `*_rowT`, `*_row0`,
`*_rowL` fix the indicators on a transition row, the first row and the last row.
-/

namespace Verifier.V4

open Verifier.Bridge (eval_add' eval_sub' eval_mul' eval_neg' eval_ofNat' eval_var')

/-! ## Row equations -/

/-- `DerivedAir::eval` on one row (`a` the row, `b` the next row). -/
structure DerivedRow (a b : ℕ → Fp) (f t l s e fin : Fp) : Prop where
  bL : a 3 * (a 3 - 1) = 0
  bR : a 6 * (a 6 - 1) = 0
  fReal : f * (a 6 - 1) = 0
  fId : f * (a 0 - s) = 0
  fPos : f * (a 1 - 1) = 0
  tId : t * (b 0 - a 0 - a 3) = 0
  tPos : t * ((a 3 - 1) * (a 1 - b 1 + 1)) = 0
  tPosR : t * (a 3 * (b 1 - 1)) = 0
  tReal : t * ((1 - a 6) * b 6) = 0
  gUse : (1 - a 6) * a 4 = 0
  gMult : (1 - a 6) * a 5 = 0
  t6 : t * ((a 6 - b 6) * (1 - a 3)) = 0
  l6 : l * (a 6 * (1 - a 3)) = 0
  t7 : t * ((a 6 - b 6) * (a 0 - (e - fin))) = 0
  l7 : l * (a 6 * (a 0 - (e - fin))) = 0

theorem derived_rowEqs {n : ℕ} {main pre : ℕ → ℕ → Fp} {pub : List Fp}
    (h : AirRowsOK DerivedAir.air n main pre pub) {j : ℕ} (hj : j < n) :
    DerivedRow (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0)
      (pub.getD 0 0) (pub.getD 1 0) (pub.getD 2 0) := by
  have hC := h j hj
  simp only [DerivedAir.air, DerivedAir.base, DerivedAir.idBound, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, boolC, m, m', pv, isFirst,
    isTrans, isLastRow, eval_add', eval_sub', eval_mul', eval_ofNat', eval_var', rowAssign,
    Int.cast_one, Nat.cast_one] at hC
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- `HintAir::eval` on one row. -/
structure HintRow (a b : ℕ → Fp) (f t l s e : Fp) : Prop where
  bU : a 5 * (a 5 - 1) = 0
  bS : a 7 * (a 7 - 1) = 0
  bL : a 8 * (a 8 - 1) = 0
  bR : a 10 * (a 10 - 1) = 0
  fPos : f * (a 3 - 1) = 0
  fSeen : f * (a 7 - a 5) = 0
  fReal : f * (a 10 - 1) = 0
  fHidx : f * (a 2 - 1) = 0
  fLine : f * (a 0 - s) = 0
  tH : t * ((1 - a 8) * (b 1 - a 1)) = 0
  tHidx : t * ((1 - a 8) * (b 2 - a 2)) = 0
  tPos : t * ((1 - a 8) * (b 3 - a 3 - 1)) = 0
  tPosR : t * (a 8 * (b 3 - 1)) = 0
  tSeen : t * (b 10 * (b 7 - (1 - a 8) * a 7 - b 5)) = 0
  h4last : a 8 * (a 7 - 1) = 0
  tReal : t * ((1 - a 10) * b 10) = 0
  gUnit : (1 - a 10) * (1 - a 5) = 0
  gLast : (1 - a 10) * a 8 = 0
  gMultR : (1 - a 10) * a 9 = 0
  gMultU : (1 - a 5) * a 9 = 0
  tLine : t * ((1 - a 8) * (b 0 - a 0)) = 0
  tStep : t * (a 8 * (1 - (b 0 - a 0)) * (b 2 - a 2 - 1)) = 0
  tReset : t * ((b 0 - a 0) * (b 2 - 1)) = 0
  t9 : t * ((a 10 - b 10) * (1 - (b 0 - a 0))) = 0
  t9line : t * ((a 10 - b 10) * (a 0 - e)) = 0
  l9 : l * (a 10 * (1 - a 8)) = 0
  l9line : l * (a 10 * (a 0 - e)) = 0

theorem hint_rowEqs {n : ℕ} {main pre : ℕ → ℕ → Fp} {pub : List Fp}
    (h : AirRowsOK HintAir.air n main pre pub) {j : ℕ} (hj : j < n) :
    HintRow (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0)
      (pub.getD 0 0) (pub.getD 1 0) := by
  have hC := h j hj
  simp only [HintAir.air, HintAir.base, HintAir.delta, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, boolC, m, m', pv, isFirst,
    isTrans, isLastRow, eval_sub', eval_mul', eval_ofNat', eval_var', rowAssign,
    Int.cast_one, Nat.cast_one] at hC
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩

/-- `ConflictAir::eval` on one row. -/
structure ConflictRow (a b : ℕ → Fp) (f t l s e : Fp) : Prop where
  bL : a 5 * (a 5 - 1) = 0
  bR : a 7 * (a 7 - 1) = 0
  fReal : f * (a 7 - 1) = 0
  fLine : f * (a 0 - s) = 0
  fPos : f * (a 2 - 1) = 0
  tLine : t * (b 0 - a 0 - a 5) = 0
  tH : t * ((1 - a 5) * (b 1 - a 1)) = 0
  tPos : t * ((1 - a 5) * (b 2 - a 2 - 1)) = 0
  tPosR : t * (a 5 * (b 2 - 1)) = 0
  tReal : t * ((1 - a 7) * b 7) = 0
  gLast : (1 - a 7) * a 5 = 0
  t7 : t * ((a 7 - b 7) * (1 - a 5)) = 0
  l7 : l * (a 7 * (1 - a 5)) = 0
  t8 : t * ((a 7 - b 7) * (a 0 - e)) = 0
  l8 : l * (a 7 * (a 0 - e)) = 0

theorem conflict_rowEqs {n : ℕ} {main pre : ℕ → ℕ → Fp} {pub : List Fp}
    (h : AirRowsOK ConflictAir.air n main pre pub) {j : ℕ} (hj : j < n) :
    ConflictRow (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0)
      (pub.getD 0 0) (pub.getD 1 0) := by
  have hC := h j hj
  simp only [ConflictAir.air, ConflictAir.base, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, boolC, m, m', pv, isFirst,
    isTrans, isLastRow, eval_sub', eval_mul', eval_ofNat', eval_var', rowAssign,
    Int.cast_one, Nat.cast_one] at hC
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-! ## Transition rows, the first row, the last row -/

section
variable {n : ℕ} {main pre : ℕ → ℕ → Fp} {pub : List Fp}

theorem derived_rowT (h : AirRowsOK DerivedAir.air n main pre pub) {j : ℕ} (hj : j + 1 < n) :
    DerivedRow (main j) (main (j + 1)) (if j = 0 then 1 else 0) 1 0
      (pub.getD 0 0) (pub.getD 1 0) (pub.getD 2 0) := by
  have R := derived_rowEqs h (show j < n by omega)
  simp only [Nat.mod_eq_of_lt hj, ite_eq_right (show ¬ j + 1 = n by omega)] at R
  exact R

theorem derived_row0 (h : AirRowsOK DerivedAir.air n main pre pub) (hn : 0 < n) :
    DerivedRow (main 0) (main ((0 + 1) % n)) 1 (if 0 + 1 = n then 0 else 1)
      (if 0 + 1 = n then 1 else 0) (pub.getD 0 0) (pub.getD 1 0) (pub.getD 2 0) :=
  derived_rowEqs h hn

theorem derived_rowL (h : AirRowsOK DerivedAir.air n main pre pub) (hn : 0 < n) :
    DerivedRow (main (n - 1)) (main ((n - 1 + 1) % n)) (if n - 1 = 0 then 1 else 0) 0 1
      (pub.getD 0 0) (pub.getD 1 0) (pub.getD 2 0) := by
  have R := derived_rowEqs h (show n - 1 < n by omega)
  simp only [ite_eq_left (show n - 1 + 1 = n by omega)] at R
  exact R

theorem hint_rowT (h : AirRowsOK HintAir.air n main pre pub) {j : ℕ} (hj : j + 1 < n) :
    HintRow (main j) (main (j + 1)) (if j = 0 then 1 else 0) 1 0
      (pub.getD 0 0) (pub.getD 1 0) := by
  have R := hint_rowEqs h (show j < n by omega)
  simp only [Nat.mod_eq_of_lt hj, ite_eq_right (show ¬ j + 1 = n by omega)] at R
  exact R

theorem hint_row0 (h : AirRowsOK HintAir.air n main pre pub) (hn : 0 < n) :
    HintRow (main 0) (main ((0 + 1) % n)) 1 (if 0 + 1 = n then 0 else 1)
      (if 0 + 1 = n then 1 else 0) (pub.getD 0 0) (pub.getD 1 0) :=
  hint_rowEqs h hn

theorem hint_rowL (h : AirRowsOK HintAir.air n main pre pub) (hn : 0 < n) :
    HintRow (main (n - 1)) (main ((n - 1 + 1) % n)) (if n - 1 = 0 then 1 else 0) 0 1
      (pub.getD 0 0) (pub.getD 1 0) := by
  have R := hint_rowEqs h (show n - 1 < n by omega)
  simp only [ite_eq_left (show n - 1 + 1 = n by omega)] at R
  exact R

theorem conflict_rowT (h : AirRowsOK ConflictAir.air n main pre pub) {j : ℕ}
    (hj : j + 1 < n) :
    ConflictRow (main j) (main (j + 1)) (if j = 0 then 1 else 0) 1 0
      (pub.getD 0 0) (pub.getD 1 0) := by
  have R := conflict_rowEqs h (show j < n by omega)
  simp only [Nat.mod_eq_of_lt hj, ite_eq_right (show ¬ j + 1 = n by omega)] at R
  exact R

theorem conflict_row0 (h : AirRowsOK ConflictAir.air n main pre pub) (hn : 0 < n) :
    ConflictRow (main 0) (main ((0 + 1) % n)) 1 (if 0 + 1 = n then 0 else 1)
      (if 0 + 1 = n then 1 else 0) (pub.getD 0 0) (pub.getD 1 0) :=
  conflict_rowEqs h hn

theorem conflict_rowL (h : AirRowsOK ConflictAir.air n main pre pub) (hn : 0 < n) :
    ConflictRow (main (n - 1)) (main ((n - 1 + 1) % n)) (if n - 1 = 0 then 1 else 0) 0 1
      (pub.getD 0 0) (pub.getD 1 0) := by
  have R := conflict_rowEqs h (show n - 1 < n by omega)
  simp only [ite_eq_left (show n - 1 + 1 = n by omega)] at R
  exact R

end

end Verifier.V4
