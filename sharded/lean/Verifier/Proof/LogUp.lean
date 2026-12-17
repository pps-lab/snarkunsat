import Verifier.Proof.Rowwise

/-!
# LogUp: from the permutation constraints to balanced buses

On every row the fraction pin of a packed lookup column says
`(Π terms)·f − Σᵢ mᵢ Π_{j≠i} terms_j = 0`; when no denominator vanishes this is
`f = Σᵢ mᵢ / termᵢ`.  The accumulator constraints make the terminal the sum of `f` over all
rows and columns.  Summed over the five AIRs, the terminals are therefore the LogUp sum of
all lookup occurrences; the verifier checks that the terminals sum to zero, and a good
`(α_L, β_L)` turns a vanishing LogUp sum into `NetZero`.
-/

namespace Verifier

open Polynomial Soundness.Model

/-! ## Evaluating the gadget's expression builders -/

@[simp] theorem Expr.eval_hsub {R : Type} [CommRing R] (ρ : Var → R) (a b : Expr) :
    (a - b).eval ρ = a.eval ρ - b.eval ρ := rfl
@[simp] theorem Expr.eval_hadd {R : Type} [CommRing R] (ρ : Var → R) (a b : Expr) :
    (a + b).eval ρ = a.eval ρ + b.eval ρ := rfl
@[simp] theorem Expr.eval_hmul {R : Type} [CommRing R] (ρ : Var → R) (a b : Expr) :
    (a * b).eval ρ = a.eval ρ * b.eval ρ := rfl
@[simp] theorem Expr.eval_hneg {R : Type} [CommRing R] (ρ : Var → R) (a : Expr) :
    (-a).eval ρ = -a.eval ρ := rfl
@[simp] theorem Expr.eval_ofNat {R : Type} [CommRing R] (ρ : Var → R) (n : ℕ) :
    (OfNat.ofNat n : Expr).eval ρ = (n : R) := by
  show ((n : ℤ) : R) = (n : R); simp
@[simp] theorem Expr.eval_one {R : Type} [CommRing R] (ρ : Var → R) :
    (1 : Expr).eval ρ = 1 := by
  show ((1 : ℤ) : R) = 1; simp
@[simp] theorem Expr.eval_zero {R : Type} [CommRing R] (ρ : Var → R) :
    (0 : Expr).eval ρ = 0 := by
  show ((0 : ℤ) : R) = 0; simp
@[simp] theorem Expr.eval_var {R : Type} [CommRing R] (ρ : Var → R) (v : Var) :
    (Expr.var v).eval ρ = ρ v := rfl

theorem Expr.eval_prod {R : Type} [CommRing R] (ρ : Var → R) (l : List Expr) :
    (Expr.prod l).eval ρ = (l.map (Expr.eval ρ)).prod := by
  induction l with
  | nil => simp [Expr.prod]
  | cons a as ih =>
    cases as with
    | nil => simp [Expr.prod]
    | cons b bs => simp [Expr.prod, ih]

theorem Expr.eval_sum {R : Type} [CommRing R] (ρ : Var → R) (l : List Expr) :
    (Expr.sum l).eval ρ = (l.map (Expr.eval ρ)).sum := by
  induction l with
  | nil => simp [Expr.sum]
  | cons a as ih =>
    cases as with
    | nil => simp [Expr.sum]
    | cons b bs => simp [Expr.sum, ih]

theorem Expr.eval_combine (ρ : Var → K) (es : List Expr) :
    (combine es).eval ρ = es.foldl (fun acc e => e.eval ρ + acc * ρ .beta) 0 := by
  unfold combine
  suffices h : ∀ acc : Expr, (es.foldl (fun acc e => e + acc * .var .beta) acc).eval ρ =
      es.foldl (fun acc e => e.eval ρ + acc * ρ .beta) (acc.eval ρ) by
    simpa [Expr.eval] using h 0
  induction es with
  | nil => intro acc; rfl
  | cons e es ih => intro acc; simp only [List.foldl]; rw [ih]; simp [Expr.eval]

/-! ## Solving a fraction pin -/

theorem list_prod_eq_range {R : Type} [CommRing R] (l : List R) :
    l.prod = ∏ j ∈ Finset.range l.length, l.getD j 0 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.prod_cons, List.length_cons, Finset.prod_range_succ', ih]; simp [mul_comm]

theorem list_sum_eq_range {R : Type} [CommRing R] (l : List R) :
    l.sum = ∑ j ∈ Finset.range l.length, l.getD j 0 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]; simp [add_comm]

theorem list_map_range_prod {R : Type} [CommRing R] (k : ℕ) (f : ℕ → R) :
    ((List.range k).map f).prod = ∏ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
      Finset.prod_range_succ]; simp

theorem list_map_range_sum {R : Type} [CommRing R] (k : ℕ) (f : ℕ → R) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem list_map_filter_prod {R : Type} [CommRing R] (k t : ℕ) (f : ℕ → R) :
    (((List.range k).filter (· ≠ t)).map f).prod = ∏ j ∈ (Finset.range k).erase t, f j := by
  rw [← List.prod_toFinset _ ((List.nodup_range).filter _)]
  congr 1; ext x; simp [and_comm]

theorem pin_solve {n : ℕ} (T M : ℕ → K) (f : K) (hT : ∀ j < n, T j ≠ 0)
    (h : (∏ j ∈ Finset.range n, T j) * f -
      ∑ i ∈ Finset.range n, M i * ∏ j ∈ (Finset.range n).erase i, T j = 0) :
    f = ∑ i ∈ Finset.range n, M i / T i := by
  have hP : (∏ j ∈ Finset.range n, T j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => hT j (Finset.mem_range.mp hj)
  rw [sub_eq_zero] at h
  apply mul_left_cancel₀ hP
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase _ _ hi]
  field_simp [hT i (Finset.mem_range.mp hi)]

/-! ## The terminal is the LogUp sum of its table -/

/-- The lookups of every AIR have as many multiplicities as tuples, and their tuples and
multiplicities mention only base variables. -/
theorem lookups_wf : ∀ i < 5, ∀ l ∈ (airs.getD i default).lookups,
    l.mults.length = l.tuples.length ∧ (∀ t ∈ l.tuples, ∀ e ∈ t, e.varsOK baseVar = true) ∧
      ∀ m ∈ l.mults, m.varsOK baseVar = true := by
  intro i hi
  interval_cases i <;> decide

theorem lookups_nonempty : ∀ i < 5, (airs.getD i default).lookups ≠ [] := by
  intro i hi
  interval_cases i <;> decide

variable (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK)

/-- Every packed lookup column of these AIRs has one or two tuples. -/
theorem lookups_small : ∀ i < 5, ∀ l ∈ (airs.getD i default).lookups,
    l.tuples.length = 1 ∨ l.tuples.length = 2 := by
  intro i hi
  interval_cases i <;> decide

/-- The AIR variables of instance `i` on row `j`, through the polynomials. -/
noncomputable def rowK (i j : ℕ) : Var → K := fun v =>
  (polyAssign O S τ ch i v).eval (ι (ωF (S.db i) ^ j))

/-- The same row over `Fp`. -/
noncomputable def rowF (i j : ℕ) : Var → Fp :=
  rowAssign (2 ^ S.db i) (mainCell O S i) (preCell O S i) (S.pub i) j

/-- The occurrences one packed lookup contributes on row `j`. -/
noncomputable def lookupOccs (i j : ℕ) (l : Lookup) : List Occ :=
  (l.tuples.zip l.mults).map fun (t, mu) =>
    ⟨l.bus, t.map (Expr.eval (rowF O S i j)), mu.eval (rowF O S i j)⟩

theorem rowOccs_eq (i j : ℕ) :
    rowOccs (airs.getD i default) (2 ^ S.db i) (mainCell O S i) (preCell O S i) (S.pub i) j =
      (airs.getD i default).lookups.flatMap (lookupOccs O S i j) := rfl

theorem rowK_base {i j : ℕ} (hdb : S.db i ≤ 32) (e : Expr) (he : e.varsOK baseVar = true) :
    e.eval (rowK O S τ ch i j) = ι (e.eval (rowF O S i j)) := by
  rw [Expr.eval_map]
  exact Expr.eval_congr baseVar _ _ (fun v hv => polyAssign_row_base O S τ ch hdb v hv) e he

theorem rowK_combine {i j : ℕ} (hdb : S.db i ≤ 32) (t : List Expr)
    (ht : ∀ e ∈ t, e.varsOK baseVar = true) :
    (combine t).eval (rowK O S τ ch i j) = combineK ch.betaL (t.map (Expr.eval (rowF O S i j))) := by
  rw [Expr.eval_combine, combineK]
  have hb : rowK O S τ ch i j .beta = ch.betaL := by simp [rowK, polyAssign]
  rw [hb, List.foldl_map]
  suffices h : ∀ a : K, t.foldl (fun acc e => e.eval (rowK O S τ ch i j) + acc * ch.betaL) a =
      t.foldl (fun acc e => ι (e.eval (rowF O S i j)) + acc * ch.betaL) a from h 0
  induction t with
  | nil => intro a; rfl
  | cons e t ih =>
    intro a
    simp only [List.foldl]
    rw [rowK_base O S τ ch hdb e (ht e (List.mem_cons_self))]
    exact ih (fun e' he' => ht e' (List.mem_cons_of_mem _ he')) _

theorem rowK_term {i j : ℕ} (hdb : S.db i ≤ 32) (b : ℕ) (t : List Expr)
    (ht : ∀ e ∈ t, e.varsOK baseVar = true) (mu : Fp) :
    (term b t).eval (rowK O S τ ch i j) = denom ch ⟨b, t.map (Expr.eval (rowF O S i j)), mu⟩ := by
  simp only [term, Expr.eval_hsub, Expr.eval_var]
  rw [rowK_combine O S τ ch hdb t ht]
  simp [rowK, polyAssign, denom]

/-- A fraction pin with one or two tuples, solved. -/
theorem pin_solved {i j : ℕ} (hdb : S.db i ≤ 32) (c : ℕ) (l : Lookup)
    (hlen : l.mults.length = l.tuples.length)
    (htup : ∀ t ∈ l.tuples, ∀ e ∈ t, e.varsOK baseVar = true)
    (hmul : ∀ m ∈ l.mults, m.varsOK baseVar = true)
    (hsmall : l.tuples.length = 1 ∨ l.tuples.length = 2)
    (hden : ∀ o ∈ lookupOccs O S i j l, denom ch o ≠ 0)
    (hpin : (fractionPin c l).eval (rowK O S τ ch i j) = 0) :
    rowK O S τ ch i j (.perm false (c + 1)) =
      ((lookupOccs O S i j l).map fun o => ι o.mult / denom ch o).sum := by
  obtain ⟨bus, tuples, mults⟩ := l
  simp only at hlen htup hmul hsmall
  rcases hsmall with h1 | h2
  · match tuples, mults, h1, hlen with
    | [t0], [m0], _, _ =>
      have hT := rowK_term O S τ ch (j := j) hdb bus t0 (htup t0 (by simp)) (m0.eval (rowF O S i j))
      have hM := rowK_base O S τ ch (j := j) hdb m0 (hmul m0 (by simp))
      have hd := hden ⟨bus, t0.map (Expr.eval (rowF O S i j)), m0.eval (rowF O S i j)⟩
        (by simp [lookupOccs])
      simp only [fractionPin, List.map, List.length, Expr.prod, Expr.sum, List.range_succ,
        List.range_zero, List.nil_append, List.filter, List.getD] at hpin
      simp only [decide_false, ne_eq,
        not_true_eq_false, List.map_nil, Expr.prod] at hpin
      simp only [Expr.eval_hsub, Expr.eval_hmul, Expr.eval_var, Expr.eval_one,
        List.getElem?_cons_zero, Option.getD_some, mul_one] at hpin
      rw [hT, hM] at hpin
      simp only [lookupOccs, List.zip, List.zipWith, List.map, List.sum_cons, List.sum_nil,
        add_zero]
      field_simp
      linear_combination hpin
  · match tuples, mults, h2, hlen with
    | [t0, t1], [m0, m1], _, _ =>
      have hT0 := rowK_term O S τ ch (j := j) hdb bus t0 (htup t0 (by simp)) (m0.eval (rowF O S i j))
      have hT1 := rowK_term O S τ ch (j := j) hdb bus t1 (htup t1 (by simp)) (m1.eval (rowF O S i j))
      have hM0 := rowK_base O S τ ch (j := j) hdb m0 (hmul m0 (by simp))
      have hM1 := rowK_base O S τ ch (j := j) hdb m1 (hmul m1 (by simp))
      have hd0 := hden ⟨bus, t0.map (Expr.eval (rowF O S i j)), m0.eval (rowF O S i j)⟩
        (by simp [lookupOccs])
      have hd1 := hden ⟨bus, t1.map (Expr.eval (rowF O S i j)), m1.eval (rowF O S i j)⟩
        (by simp [lookupOccs])
      simp only [fractionPin, List.map, List.length, Expr.prod, Expr.sum, List.range_succ,
        List.range_zero, List.nil_append, List.cons_append, List.filter,
        List.getD] at hpin
      simp only [decide_true, decide_false, ne_eq,
        not_true_eq_false, List.map_nil, List.map_cons, Expr.prod,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        zero_ne_one, one_ne_zero, not_false_eq_true] at hpin
      simp only [Expr.eval_hsub, Expr.eval_hmul, Expr.eval_hadd, Expr.eval_var] at hpin
      rw [hT0, hT1, hM0, hM1] at hpin
      simp only [lookupOccs, List.zip, List.zipWith, List.map, List.sum_cons, List.sum_nil,
        add_zero]
      field_simp
      linear_combination hpin

theorem list_map_sum_eq_range {α : Type} (ls : List α) (d : α) (g : α → K) :
    (ls.map g).sum = ∑ c ∈ Finset.range ls.length, g (ls.getD c d) := by
  induction ls with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]; simp [add_comm]

/-- Telescoping: an accumulator that starts at `0` and grows by `R j` on each step. -/
theorem telescope {n : ℕ} (A R : ℕ → K) (h0 : A 0 = 0)
    (hstep : ∀ j, j + 1 < n → A (j + 1) = A j + R j) :
    ∀ j < n, A j = ∑ k ∈ Finset.range j, R k := by
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih => rw [hstep j hj, ih (by omega), Finset.sum_range_succ]

/-- The terminal of instance `i` is the LogUp sum of its table's occurrences. -/
theorem terminal_eq_sum (i : ℕ) (hi : i < 5) (hdb : S.db i ≤ 32)
    (hvan : ∀ j < 2 ^ S.db i, ∀ C ∈ (airs.getD i default).constraints,
      (C.eval (polyAssign O S τ ch i)).eval (ι (ωF (S.db i) ^ j)) = 0)
    (hden : ∀ o ∈ tableOccs (airs.getD i default) (2 ^ S.db i) (mainCell O S i) (preCell O S i)
      (S.pub i), denom ch o ≠ 0) :
    τ i = ((tableOccs (airs.getD i default) (2 ^ S.db i) (mainCell O S i) (preCell O S i)
      (S.pub i)).map fun o => ι o.mult / denom ch o).sum := by
  have hls := lookups_nonempty i hi
  set a := airs.getD i default with ha
  set ls := a.lookups with hls_def
  set n := 2 ^ S.db i with hn
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hlog : logupConstraints ls = ((List.range ls.length).map fun c =>
      fractionPin c (ls.getD c default)) ++ accumulatorConstraints ls := by
    rw [logupConstraints, ite_eq_right]
    intro h; exact hls (List.isEmpty_iff.mp h)
  have hv : ∀ j < n, ∀ C ∈ logupConstraints ls, C.eval (rowK O S τ ch i j) = 0 := by
    intro j hj C hC
    have := hvan j hj C (List.mem_append_right _ hC)
    rwa [Expr.eval_polyEval] at this
  set P : ℕ → ℕ → K := fun c j => rowK O S τ ch i j (.perm false c) with hP
  set R : ℕ → K := fun j => ∑ c ∈ Finset.range ls.length, P (c + 1) j with hR
  set f : Occ → K := fun o => ι o.mult / denom ch o with hf_def
  -- the fraction columns, solved
  have hfrac : ∀ j < n, ∀ c < ls.length,
      P (c + 1) j = ((lookupOccs O S i j (ls.getD c default)).map f).sum := by
    intro j hj c hc
    have hl : ls.getD c default ∈ ls := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
      exact List.getElem_mem hc
    obtain ⟨h1, h2, h3⟩ := lookups_wf i hi _ hl
    refine pin_solved O S τ ch hdb c _ h1 h2 h3 (lookups_small i hi _ hl) ?_ ?_
    · intro o ho
      apply hden
      simp only [tableOccs, List.mem_flatMap, List.mem_range]
      exact ⟨j, hj, by rw [rowOccs_eq]; exact List.mem_flatMap.mpr ⟨_, hl, ho⟩⟩
    · exact hv j hj _ (by
        rw [hlog]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))
  -- each row's fraction sum is that row's LogUp sum
  have hrow : ∀ j < n, R j = ((rowOccs a n (mainCell O S i) (preCell O S i) (S.pub i) j).map f).sum := by
    intro j hj
    rw [rowOccs_eq, List.flatMap, List.map_flatten, List.sum_flatten]
    simp only [List.map_map]
    rw [list_map_sum_eq_range _ default]
    refine Finset.sum_congr rfl fun c hc => ?_
    exact hfrac j hj c (Finset.mem_range.mp hc)
  -- the accumulator
  have hsum_eval : ∀ j, (Expr.sum ((List.range ls.length).map fun c =>
      Expr.var (.perm false (c + 1)))).eval (rowK O S τ ch i j) = R j := by
    intro j
    rw [Expr.eval_sum, List.map_map]
    exact list_map_range_sum _ _
  have hacc_mem : ∀ C ∈ accumulatorConstraints ls, C ∈ logupConstraints ls := fun C hC => by
    rw [hlog]; exact List.mem_append_right _ hC
  set rowSumE := Expr.sum ((List.range ls.length).map fun c => Expr.var (.perm false (c + 1)))
  have hA : accumulatorConstraints ls =
      [isFirst * Expr.var (.perm false 0),
       isTrans * (Expr.var (.perm true 0) - Expr.var (.perm false 0) - rowSumE),
       isLastRow * (Expr.var .terminal - Expr.var (.perm false 0) - rowSumE)] := rfl
  have hnext : ∀ j c, rowK O S τ ch i j (.perm true c) = P c ((j + 1) % n) := by
    intro j c
    simp only [hP, rowK, polyAssign, shiftK_eval, shift_row hdb]
    rfl
  have h0 : P 0 0 = 0 := by
    have := hv 0 (by omega) _ (hacc_mem (isFirst * Expr.var (.perm false 0)) (by simp [hA]))
    simp only [isFirst, Expr.eval_hmul, Expr.eval_var] at this
    have hsel : rowK O S τ ch i 0 .isFirst = ((2 ^ S.db i : ℕ) : K) := by
      simp only [rowK, polyAssign]
      rw [isFirst_row hdb (by omega)]; simp
    rw [hsel] at this
    exact (mul_eq_zero.mp this).resolve_left (two_pow_ne_zero_K hdb)
  have hstep : ∀ j, j + 1 < n → P 0 (j + 1) = P 0 j + R j := by
    intro j hj
    have := hv j (by omega) _ (hacc_mem
      (isTrans * (Expr.var (.perm true 0) - Expr.var (.perm false 0) - rowSumE)) (by simp [hA]))
    simp only [isTrans, Expr.eval_hmul, Expr.eval_hsub, Expr.eval_var, hsum_eval, hnext,
      Nat.mod_eq_of_lt hj] at this
    have hsel : rowK O S τ ch i j .isTrans ≠ 0 := by
      simp only [rowK, polyAssign, eval_sub, eval_X, eval_C]
      rw [Ne, isTrans_row hdb (by omega)]; omega
    have := (mul_eq_zero.mp this).resolve_left hsel
    simp only [hP]; linear_combination this
  have hlast : τ i = P 0 (n - 1) + R (n - 1) := by
    have := hv (n - 1) (by omega) _ (hacc_mem
      (isLastRow * (Expr.var .terminal - Expr.var (.perm false 0) - rowSumE)) (by simp [hA]))
    simp only [isLastRow, Expr.eval_hmul, Expr.eval_hsub, Expr.eval_var, hsum_eval] at this
    have hsel : rowK O S τ ch i (n - 1) .isLast ≠ 0 := by
      simp only [rowK, polyAssign]
      rw [Ne, isLast_row hdb (by omega)]; omega
    have := (mul_eq_zero.mp this).resolve_left hsel
    have ht : rowK O S τ ch i (n - 1) .terminal = τ i := by simp [rowK, polyAssign]
    rw [ht] at this
    simp only [hP]; linear_combination this
  have hτ : τ i = ∑ j ∈ Finset.range n, R j := by
    rw [hlast, telescope (P 0) R h0 hstep (n - 1) (by omega)]
    conv_rhs => rw [← Nat.sub_add_cancel hn1, Finset.sum_range_succ]
  rw [hτ, tableOccs, List.flatMap, List.map_flatten, List.sum_flatten]
  simp only [List.map_map]
  rw [list_map_range_sum]
  exact Finset.sum_congr rfl fun j hj => hrow j (Finset.mem_range.mp hj)

/-- **LogUp.**  If every constraint vanishes on every row, the terminals sum to zero and
`(α_L, β_L)` are good, then every bus balances. -/
theorem netZero_of_vanish {idStart idEnd : ℕ} (hdb : ∀ i < 5, S.db i ≤ 32)
    (hpub : S.pub = pubsF idStart idEnd)
    (hvan : ∀ i < 5, ∀ j < 2 ^ S.db i, ∀ C ∈ (airs.getD i default).constraints,
      (C.eval (polyAssign O S τ ch i)).eval (ι (ωF (S.db i) ^ j)) = 0)
    (hL : GoodLogUp (oracleOccs O S idStart idEnd) ch)
    (hsum : ((List.range 5).map τ).sum = 0) :
    NetZero (oracleOccs O S idStart idEnd) := by
  apply hL.2
  have hocc : oracleOccs O S idStart idEnd = (List.range 5).flatMap fun i =>
      tableOccs (airs.getD i default) (2 ^ S.db i) (mainCell O S i) (preCell O S i)
        (S.pub i) := by
    simp [oracleOccs, allOccs, hpub]
  rw [← hsum, hocc, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [Function.comp_apply]
  refine (terminal_eq_sum O S τ ch i hi' (hdb i hi') (hvan i hi') fun o ho => ?_).symm
  exact hL.1 o (by rw [hocc]; exact List.mem_flatMap.mpr ⟨i, hi, ho⟩)

end Verifier
