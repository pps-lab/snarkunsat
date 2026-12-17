import Verifier.Proof.Rows

/-!
# Unpacking the AIR rows

For each of the four constrained AIRs, `AirRowsOK` on a row `j` is unpacked into the list
of its base constraints, each evaluated on the row (`*_rowEqs`).  Further, for each AIR and
bus, the net weight a row contributes to a (bus, tuple) pair is computed explicitly
(`*_rowNet`).
-/

namespace Verifier.Bridge

open Soundness.Model Verifier

/-! ## Evaluating expressions -/

@[simp] theorem eval_add' {ρ : Var → Fp} (a b : Expr) : (a + b).eval ρ = a.eval ρ + b.eval ρ := rfl
@[simp] theorem eval_sub' {ρ : Var → Fp} (a b : Expr) : (a - b).eval ρ = a.eval ρ - b.eval ρ := rfl
@[simp] theorem eval_mul' {ρ : Var → Fp} (a b : Expr) : (a * b).eval ρ = a.eval ρ * b.eval ρ := rfl
@[simp] theorem eval_neg' {ρ : Var → Fp} (a : Expr) : (-a).eval ρ = -a.eval ρ := rfl
@[simp] theorem eval_ofNat' {ρ : Var → Fp} (k : ℕ) :
    (no_index (OfNat.ofNat k : Expr)).eval ρ = ((k : ℤ) : Fp) := rfl
@[simp] theorem eval_var' {ρ : Var → Fp} (v : Var) : (Expr.var v).eval ρ = ρ v := rfl

/-! ## Row equations -/

theorem input_rowEqs {n : ℕ} {main pre : ℕ → ℕ → Fp} {pub : List Fp}
    (h : AirRowsOK InputAir.air n main pre pub) {j : ℕ} (hj : j < n) :
    (if j + 1 = n then 0 else 1) * ((1 - pre j 4) * (main ((j + 1) % n) 0 - main j 0)) = 0 ∧
      (1 - pre j 5) * main j 0 = 0 := by
  have hC := h j hj
  simp only [InputAir.air, InputAir.base, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
    or_false, forall_eq, m, m', p, isTrans, eval_sub', eval_mul', eval_ofNat', eval_var',
    rowAssign, Int.cast_one, Nat.cast_one] at hC
  exact hC

structure DerivedRow (a b : ℕ → Fp) (f t l s e fin : Fp) : Prop where
  bL : a 4 * (a 4 - 1) = 0
  bR : a 7 * (a 7 - 1) = 0
  fReal : f * (a 7 - 1) = 0
  fId : f * (a 0 - s) = 0
  fPos : f * (a 1 - 1) = 0
  tId : t * (b 0 - a 0 - a 4) = 0
  tPos : t * ((a 4 - 1) * (a 1 - b 1 + 1)) = 0
  tPosR : t * (a 4 * (b 1 - 1)) = 0
  d3 : a 4 * (a 1 - a 3) = 0
  tLen : t * ((a 4 - 1) * (a 3 - b 3)) = 0
  tUse : t * ((a 4 - 1) * (a 5 - b 5)) = 0
  tReal : t * ((1 - a 7) * b 7) = 0
  gUse : (1 - a 7) * a 5 = 0
  gMult : (1 - a 7) * a 6 = 0
  t6 : t * ((a 7 - b 7) * (1 - a 4)) = 0
  l6 : l * (a 7 * (1 - a 4)) = 0
  t7 : t * ((a 7 - b 7) * (a 0 - (e - fin))) = 0
  l7 : l * (a 7 * (a 0 - (e - fin))) = 0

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
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

structure HintRow (a b : ℕ → Fp) (f t l s e : Fp) : Prop where
  bU : a 6 * (a 6 - 1) = 0
  bS : a 8 * (a 8 - 1) = 0
  bL : a 9 * (a 9 - 1) = 0
  bC : a 10 * (a 10 - 1) = 0
  bR : a 14 * (a 14 - 1) = 0
  fPos : f * (a 3 - 1) = 0
  fSeen : f * (a 8 - a 6) = 0
  fReal : f * (a 14 - 1) = 0
  fHidx : f * (a 2 - 1) = 0
  fLine : f * (a 0 - s) = 0
  tH : t * ((1 - a 9) * (b 1 - a 1)) = 0
  tHidx : t * ((1 - a 9) * (b 2 - a 2)) = 0
  tLen : t * ((1 - a 9) * (b 4 - a 4)) = 0
  tPos : t * ((1 - a 9) * (b 3 - a 3 - 1)) = 0
  tPosR : t * (a 9 * (b 3 - 1)) = 0
  h3 : a 9 * (a 3 - a 4) = 0
  tSeen : t * (b 14 * (b 8 - (1 - a 9) * a 8 - b 6)) = 0
  h4last : a 9 * (a 8 - 1) = 0
  h5 : a 9 * (a 0 - 1 - a 1 - a 12 - ((65536 : ℕ) : ℤ) * a 13) = 0
  tReal : t * ((1 - a 14) * b 14) = 0
  gUnit : (1 - a 14) * (1 - a 6) = 0
  gLast : (1 - a 14) * a 9 = 0
  gMultR : (1 - a 14) * a 11 = 0
  gMultU : (1 - a 6) * a 11 = 0
  gReset : (1 - a 9) * a 10 = 0
  tLine : t * (b 0 - a 0 - a 10) = 0
  tHidx2 : t * (a 9 * (a 10 - 1) * (b 2 - a 2 - 1)) = 0
  tHidx3 : t * (a 10 * (b 2 - 1)) = 0
  t9 : t * ((a 14 - b 14) * (1 - a 10)) = 0
  t9line : t * ((a 14 - b 14) * (a 0 - e)) = 0
  l9 : l * (a 14 * (1 - a 10)) = 0
  l9line : l * (a 14 * (a 0 - e)) = 0

theorem hint_rowEqs {n : ℕ} {main pre : ℕ → ℕ → Fp} {pub : List Fp}
    (h : AirRowsOK HintAir.air n main pre pub) {j : ℕ} (hj : j < n) :
    HintRow (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0)
      (pub.getD 0 0) (pub.getD 1 0) := by
  have hC := h j hj
  simp only [HintAir.air, HintAir.base, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
    or_false, forall_eq, boolC, m, m', pv, isFirst, isTrans, isLastRow, eval_sub', eval_mul',
    eval_ofNat', eval_var', rowAssign, Int.cast_one, Nat.cast_one] at hC
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩

structure ConflictRow (a b : ℕ → Fp) (f t l s e : Fp) : Prop where
  bL : a 6 * (a 6 - 1) = 0
  bR : a 9 * (a 9 - 1) = 0
  fReal : f * (a 9 - 1) = 0
  fLine : f * (a 0 - s) = 0
  fPos : f * (a 2 - 1) = 0
  tLine : t * (b 0 - a 0 - a 6) = 0
  tH : t * ((1 - a 6) * (b 1 - a 1)) = 0
  tLen : t * ((1 - a 6) * (b 3 - a 3)) = 0
  tPos : t * ((1 - a 6) * (b 2 - a 2 - 1)) = 0
  tPosR : t * (a 6 * (b 2 - 1)) = 0
  c4 : a 6 * (a 2 - a 3) = 0
  c5 : a 6 * (a 0 - 1 - a 1 - a 7 - ((32768 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) * a 8) = 0
  tReal : t * ((1 - a 9) * b 9) = 0
  gLast : (1 - a 9) * a 6 = 0
  t7 : t * ((a 9 - b 9) * (1 - a 6)) = 0
  l7 : l * (a 9 * (1 - a 6)) = 0
  t8 : t * ((a 9 - b 9) * (a 0 - e)) = 0
  l8 : l * (a 9 * (a 0 - e)) = 0

theorem conflict_rowEqs {n : ℕ} {main pre : ℕ → ℕ → Fp} {pub : List Fp}
    (h : AirRowsOK ConflictAir.air n main pre pub) {j : ℕ} (hj : j < n) :
    ConflictRow (main j) (main ((j + 1) % n)) (if j = 0 then 1 else 0)
      (if j + 1 = n then 0 else 1) (if j + 1 = n then 1 else 0)
      (pub.getD 0 0) (pub.getD 1 0) := by
  have hC := h j hj
  simp only [ConflictAir.air, ConflictAir.base, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp, or_false, forall_eq, boolC, m, m', pv, isFirst, isTrans, isLastRow,
    eval_sub', eval_mul', eval_ofNat', eval_var', rowAssign, Int.cast_one, Nat.cast_one] at hC
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hC
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

/-! ### Specializations: transition rows, the first row, the last row -/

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
      (if 0 + 1 = n then 1 else 0) (pub.getD 0 0) (pub.getD 1 0) (pub.getD 2 0) := by
  have R := derived_rowEqs h hn
  exact R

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
      (if 0 + 1 = n then 1 else 0) (pub.getD 0 0) (pub.getD 1 0) := by
  have R := hint_rowEqs h hn
  exact R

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
      (if 0 + 1 = n then 1 else 0) (pub.getD 0 0) (pub.getD 1 0) := by
  have R := conflict_rowEqs h hn
  exact R

theorem conflict_rowL (h : AirRowsOK ConflictAir.air n main pre pub) (hn : 0 < n) :
    ConflictRow (main (n - 1)) (main ((n - 1 + 1) % n)) (if n - 1 = 0 then 1 else 0) 0 1
      (pub.getD 0 0) (pub.getD 1 0) := by
  have R := conflict_rowEqs h (show n - 1 < n by omega)
  simp only [ite_eq_left (show n - 1 + 1 = n by omega)] at R
  exact R

end

/-! ## Row-gate indicators -/

theorem trans_one {n j : ℕ} (h : j + 1 < n) : (if j + 1 = n then (0 : Fp) else 1) = 1 :=
  ite_eq_right (by omega)

theorem next_eq {n j : ℕ} (h : j + 1 < n) : (j + 1) % n = j + 1 := Nat.mod_eq_of_lt h

theorem last_one {n : ℕ} (h : 0 < n) : (if n - 1 + 1 = n then (1 : Fp) else 0) = 1 :=
  ite_eq_left (by omega)

/-! ## Field facts -/

theorem bool_of {x : Fp} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

theorem one_of_gate {x y : Fp} (h : (1 - x) * y = 0) (hy : y ≠ 0) : x = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · exact (sub_eq_zero.mp h).symm
  · exact absurd h hy

/-! ## Lookup occurrences, row by row -/

/-- The weight an occurrence carries towards `(b, t)`. -/
def occW (b : ℕ) (t : List Fp) (o : Occ) : Fp := if o.bus = b ∧ o.tuple = t then o.mult else 0

/-- The net weight row `j` of a table contributes to `(b, t)`. -/
def rowNet (a : Air) (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j b : ℕ)
    (t : List Fp) : Fp :=
  ((rowOccs a n main pre pub j).map (occW b t)).sum

theorem input_rowNet (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j b : ℕ)
    (t : List Fp) :
    rowNet InputAir.air n main pre pub j b t =
      if 0 = b ∧ [pre j 0, pre j 1, pre j 2, pre j 3] = t then -main j 0 else 0 := by
  simp only [rowNet, rowOccs, InputAir.air, InputAir.lookups, m, p, copyBus]
  simp [rowAssign, occW]

theorem derived_rowNet (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j b : ℕ)
    (t : List Fp) :
    rowNet DerivedAir.air n main pre pub j b t =
      (if 0 = b ∧ [main j 0, main j 1, main j 2, main j 3] = t then -main j 5 else 0) +
      (if 1 = b ∧ [main j 0, 0, main j 2] = t then -main j 6 else 0) := by
  simp only [rowNet, rowOccs, DerivedAir.air, DerivedAir.lookups, m, copyBus, memBus]
  simp [rowAssign, occW]

theorem hint_rowNet (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j b : ℕ)
    (t : List Fp) :
    rowNet HintAir.air n main pre pub j b t =
      (if 0 = b ∧ [main j 1, main j 3, main j 5, main j 4] = t then main j 14 else 0) +
      ((if 1 = b ∧ [main j 0, main j 7, main j 5] = t then 1 - main j 6 else 0) +
        ((if 1 = b ∧ [main j 0, main j 2, -main j 5] = t then -main j 11 else 0) +
          ((if 2 = b ∧ [main j 2 - 1 - main j 7] = t then 1 - main j 6 else 0) +
            ((if 2 = b ∧ [main j 12] = t then main j 9 else 0) +
              if 2 = b ∧ [main j 13] = t then main j 9 else 0)))) := by
  simp only [rowNet, rowOccs, HintAir.air, HintAir.lookups, m, copyBus, memBus, rngBus]
  simp [rowAssign, occW]

theorem conflict_rowNet (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j b : ℕ)
    (t : List Fp) :
    rowNet ConflictAir.air n main pre pub j b t =
      (if 0 = b ∧ [main j 1, main j 2, main j 4, main j 3] = t then main j 9 else 0) +
      ((if 1 = b ∧ [main j 0, main j 5, main j 4] = t then main j 9 else 0) +
        ((if 2 = b ∧ [main j 7] = t then main j 6 else 0) +
          if 2 = b ∧ [main j 8] = t then main j 6 else 0)) := by
  simp only [rowNet, rowOccs, ConflictAir.air, ConflictAir.lookups, m, copyBus, memBus,
    rngBus]
  simp [rowAssign, occW]

theorem rng_rowNet (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j b : ℕ)
    (t : List Fp) :
    rowNet RangeAir.air n main pre pub j b t =
      if 2 = b ∧ [pre j 0] = t then -main j 0 else 0 := by
  simp only [rowNet, rowOccs, RangeAir.air, RangeAir.lookups, m, p, rngBus]
  simp [rowAssign, occW]

/-! ## Summing occurrences -/

theorem netCount_eq (occs : List Occ) (b : ℕ) (t : List Fp) :
    netCount occs b t = (occs.map (occW b t)).sum := by
  induction occs with
  | nil => rfl
  | cons o os ih =>
    simp only [netCount] at ih ⊢
    rw [List.filter_cons]
    by_cases h : o.bus = b ∧ o.tuple = t
    · rw [ite_eq_left (by simpa using h)]
      simp only [List.map_cons, List.sum_cons, ih, occW, ite_eq_left h]
    · rw [ite_eq_right (by simpa using h)]
      simp only [List.map_cons, List.sum_cons, ih, occW, ite_eq_right h, zero_add]

theorem sum_map_flatMap {α : Type} (l : List α) (f : α → List Occ) (g : Occ → Fp) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

theorem list_sum_range {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem netCount_allOccs (db : ℕ → ℕ) (main pre : ℕ → ℕ → ℕ → Fp) (s e b : ℕ)
    (t : List Fp) :
    netCount (allOccs db main pre s e) b t =
      ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range (2 ^ db i),
        rowNet (airs.getD i default) (2 ^ db i) (main i) (pre i) (pubsF s e i) j b t := by
  rw [netCount_eq, allOccs, sum_map_flatMap, list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tableOccs, sum_map_flatMap, list_sum_range]
  rfl

end Verifier.Bridge
