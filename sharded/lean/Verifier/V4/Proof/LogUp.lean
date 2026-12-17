import Verifier.V4.Proof.Rowwise
import Verifier.Proof.LogUp

/-!
# LogUp across shards: from the permutation constraints to balanced buses

The v4 copy of `Verifier/Proof/LogUp.lean`, over `K3`.  In each shard, on every row the
fraction pin of a packed lookup column says `f = Σᵢ mᵢ / termᵢ` (when no denominator
vanishes) and the accumulator constraints make each instance's terminal the sum of its
fractions over all rows (`terminal_eq_sum`).  The verifier checks only that the terminals
of **all shards** add to zero; since every shard uses the same `(α_L, β_L)` and the same
bus prefixes `α_L + (b+1)·β_L^4`, this is the LogUp sum of the joint occurrence list, and a
good shared pair turns its vanishing into `NetZero` of all shards' occurrences together
(`netZero_joint`).
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

theorem Expr.eval_combine5 (ρ : Var → K3) (es : List Expr) :
    (combine es).eval ρ = es.foldl (fun acc e => e.eval ρ + acc * ρ .beta) 0 := by
  unfold combine
  suffices h : ∀ acc : Expr, (es.foldl (fun acc e => e + acc * .var .beta) acc).eval ρ =
      es.foldl (fun acc e => e.eval ρ + acc * ρ .beta) (acc.eval ρ) by
    simpa [Expr.eval] using h 0
  induction es with
  | nil => intro acc; rfl
  | cons e es ih => intro acc; simp only [List.foldl]; rw [ih]; simp [Expr.eval]

variable (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3)

/-- The AIR variables of instance `i` on row `j`, through the polynomials. -/
noncomputable def rowK (i j : ℕ) : Var → K3 := fun v =>
  (polyAssign O S τ ch i v).eval (ι3 (ωF (S.db i) ^ j))

/-- The same row over `Fp`. -/
noncomputable def rowF (i j : ℕ) : Var → Fp :=
  rowAssign (2 ^ S.db i) (mainCell O S i) (preCell O S i) (S.pub i) j

/-- The occurrences one packed lookup contributes on row `j`. -/
noncomputable def lookupOccs (i j : ℕ) (l : Lookup) : List Occ :=
  (l.tuples.zip l.mults).map fun (t, mu) =>
    ⟨l.bus, t.map (Expr.eval (rowF O S i j)), mu.eval (rowF O S i j)⟩

theorem rowOccs_eq (i j : ℕ) :
    rowOccs (S.air i) (2 ^ S.db i) (mainCell O S i) (preCell O S i) (S.pub i) j =
      (S.air i).lookups.flatMap (lookupOccs O S i j) := rfl

theorem rowK_base {i j : ℕ} (hdb : S.db i ≤ 32) (e : Expr) (he : e.varsOK baseVar = true) :
    e.eval (rowK O S τ ch i j) = ι3 (e.eval (rowF O S i j)) := by
  rw [Expr.eval_map]
  exact Expr.eval_congr baseVar _ _ (fun v hv => polyAssign_row_base O S τ ch hdb v hv) e he

theorem rowK_combine {i j : ℕ} (hdb : S.db i ≤ 32) (t : List Expr)
    (ht : ∀ e ∈ t, e.varsOK baseVar = true) :
    (combine t).eval (rowK O S τ ch i j) =
      combineK3 ch.betaL (t.map (Expr.eval (rowF O S i j))) := by
  rw [Expr.eval_combine5, combineK3]
  have hb : rowK O S τ ch i j .beta = ch.betaL := by simp [rowK, polyAssign]
  rw [hb, List.foldl_map]
  suffices h : ∀ a : K3, t.foldl (fun acc e => e.eval (rowK O S τ ch i j) + acc * ch.betaL) a =
      t.foldl (fun acc e => ι3 (e.eval (rowF O S i j)) + acc * ch.betaL) a from h 0
  induction t with
  | nil => intro a; rfl
  | cons e t ih =>
    intro a
    simp only [List.foldl]
    rw [rowK_base O S τ ch hdb e (ht e (List.mem_cons_self))]
    exact ih (fun e' he' => ht e' (List.mem_cons_of_mem _ he')) _

theorem rowK_term {i j : ℕ} (hdb : S.db i ≤ 32) (b : ℕ) (t : List Expr)
    (ht : ∀ e ∈ t, e.varsOK baseVar = true) (mu : Fp) :
    (term b t).eval (rowK O S τ ch i j) =
      denom ch.alphaL ch.betaL ⟨b, t.map (Expr.eval (rowF O S i j)), mu⟩ := by
  simp only [term, Expr.eval_hsub, Expr.eval_var]
  rw [rowK_combine O S τ ch hdb t ht]
  simp [rowK, polyAssign, denom]

/-- A fraction pin with one or two tuples, solved. -/
theorem pin_solved {i j : ℕ} (hdb : S.db i ≤ 32) (c : ℕ) (l : Lookup)
    (hlen : l.mults.length = l.tuples.length)
    (htup : ∀ t ∈ l.tuples, ∀ e ∈ t, e.varsOK baseVar = true)
    (hmul : ∀ m ∈ l.mults, m.varsOK baseVar = true)
    (hsmall : l.tuples.length = 1 ∨ l.tuples.length = 2)
    (hden : ∀ o ∈ lookupOccs O S i j l, denom ch.alphaL ch.betaL o ≠ 0)
    (hpin : (fractionPin c l).eval (rowK O S τ ch i j) = 0) :
    rowK O S τ ch i j (.perm false (c + 1)) =
      ((lookupOccs O S i j l).map fun o => ι3 o.mult / denom ch.alphaL ch.betaL o).sum := by
  obtain ⟨bus, tuples, mults⟩ := l
  simp only at hlen htup hmul hsmall
  rcases hsmall with h1 | h2
  · match tuples, mults, h1, hlen with
    | [t0], [m0], _, _ =>
      have hT := rowK_term O S τ ch (j := j) hdb bus t0 (htup t0 (by simp))
        (m0.eval (rowF O S i j))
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
      have hT0 := rowK_term O S τ ch (j := j) hdb bus t0 (htup t0 (by simp))
        (m0.eval (rowF O S i j))
      have hT1 := rowK_term O S τ ch (j := j) hdb bus t1 (htup t1 (by simp))
        (m1.eval (rowF O S i j))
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

theorem list_map_sum_eq_range5 {α : Type} (ls : List α) (d : α) (g : α → K3) :
    (ls.map g).sum = ∑ c ∈ Finset.range ls.length, g (ls.getD c d) := by
  induction ls with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [add_comm]

/-- Telescoping: an accumulator that starts at `0` and grows by `R j` on each step. -/
theorem telescope5 {n : ℕ} (A R : ℕ → K3) (h0 : A 0 = 0)
    (hstep : ∀ j, j + 1 < n → A (j + 1) = A j + R j) :
    ∀ j < n, A j = ∑ k ∈ Finset.range j, R k := by
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih => rw [hstep j hj, ih (by omega), Finset.sum_range_succ]

/-- The terminal of instance `i` is the LogUp sum of its table's occurrences. -/
theorem terminal_eq_sum {w : Bool} (hairs : S.airs = shardAirs w) (i : ℕ)
    (hi : i < S.airs.length) (hdb : S.db i ≤ 32)
    (hvan : ∀ j < 2 ^ S.db i, ∀ C ∈ (S.air i).constraints,
      (C.eval (polyAssign O S τ ch i)).eval (ι3 (ωF (S.db i) ^ j)) = 0)
    (hden : ∀ o ∈ tableOccs (S.air i) (2 ^ S.db i) (mainCell O S i) (preCell O S i) (S.pub i),
      denom ch.alphaL ch.betaL o ≠ 0) :
    τ i = ((tableOccs (S.air i) (2 ^ S.db i) (mainCell O S i) (preCell O S i)
      (S.pub i)).map fun o => ι3 o.mult / denom ch.alphaL ch.betaL o).sum := by
  have hi' : i < (shardAirs w).length := hairs ▸ hi
  have hSa : S.air i = (shardAirs w).getD i default := by simp only [ShardShape.air, hairs]
  have hls := lookups_nonempty hi'
  rw [← hSa] at hls
  set a := S.air i with ha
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
  set P : ℕ → ℕ → K3 := fun c j => rowK O S τ ch i j (.perm false c) with hP
  set R : ℕ → K3 := fun j => ∑ c ∈ Finset.range ls.length, P (c + 1) j with hR
  set f : Occ → K3 := fun o => ι3 o.mult / denom ch.alphaL ch.betaL o with hf_def
  have hfrac : ∀ j < n, ∀ c < ls.length,
      P (c + 1) j = ((lookupOccs O S i j (ls.getD c default)).map f).sum := by
    intro j hj c hc
    have hl : ls.getD c default ∈ ls := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
      exact List.getElem_mem hc
    have hl' : ls.getD c default ∈ ((shardAirs w).getD i default).lookups := by
      rw [← hSa]; exact hl
    obtain ⟨h1, h2, h3⟩ := lookups_wf hi' _ hl'
    refine pin_solved O S τ ch hdb c _ h1 h2 h3 (lookups_small hi' _ hl') ?_ ?_
    · intro o ho
      apply hden
      simp only [tableOccs, List.mem_flatMap, List.mem_range]
      exact ⟨j, hj, by rw [rowOccs_eq]; exact List.mem_flatMap.mpr ⟨_, hl, ho⟩⟩
    · exact hv j hj _ (by
        rw [hlog]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))
  have hrow : ∀ j < n,
      R j = ((rowOccs a n (mainCell O S i) (preCell O S i) (S.pub i) j).map f).sum := by
    intro j hj
    rw [rowOccs_eq, List.flatMap, List.map_flatten, List.sum_flatten]
    simp only [List.map_map]
    rw [list_map_sum_eq_range5 _ default]
    refine Finset.sum_congr rfl fun c hc => ?_
    exact hfrac j hj c (Finset.mem_range.mp hc)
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
    simp only [hP, rowK, polyAssign, shiftK3_eval, shift_row3 hdb]
    rfl
  have h0 : P 0 0 = 0 := by
    have := hv 0 (by omega) _ (hacc_mem (isFirst * Expr.var (.perm false 0)) (by simp [hA]))
    simp only [isFirst, Expr.eval_hmul, Expr.eval_var] at this
    have hsel : rowK O S τ ch i 0 .isFirst = ((2 ^ S.db i : ℕ) : K3) := by
      simp only [rowK, polyAssign]
      rw [isFirst_row3 hdb (by omega)]; simp
    rw [hsel] at this
    exact (mul_eq_zero.mp this).resolve_left (two_pow_ne_zero_K3 hdb)
  have hstep : ∀ j, j + 1 < n → P 0 (j + 1) = P 0 j + R j := by
    intro j hj
    have := hv j (by omega) _ (hacc_mem
      (isTrans * (Expr.var (.perm true 0) - Expr.var (.perm false 0) - rowSumE)) (by simp [hA]))
    simp only [isTrans, Expr.eval_hmul, Expr.eval_hsub, Expr.eval_var, hsum_eval, hnext,
      Nat.mod_eq_of_lt hj] at this
    have hsel : rowK O S τ ch i j .isTrans ≠ 0 := by
      simp only [rowK, polyAssign, eval_sub, eval_X, eval_C]
      rw [Ne, isTrans_row3 hdb (by omega)]; omega
    have := (mul_eq_zero.mp this).resolve_left hsel
    simp only [hP]; linear_combination this
  have hlast : τ i = P 0 (n - 1) + R (n - 1) := by
    have := hv (n - 1) (by omega) _ (hacc_mem
      (isLastRow * (Expr.var .terminal - Expr.var (.perm false 0) - rowSumE)) (by simp [hA]))
    simp only [isLastRow, Expr.eval_hmul, Expr.eval_hsub, Expr.eval_var, hsum_eval] at this
    have hsel : rowK O S τ ch i (n - 1) .isLast ≠ 0 := by
      simp only [rowK, polyAssign]
      rw [Ne, isLast_row3 hdb (by omega)]; omega
    have := (mul_eq_zero.mp this).resolve_left hsel
    have ht : rowK O S τ ch i (n - 1) .terminal = τ i := by simp [rowK, polyAssign]
    rw [ht] at this
    simp only [hP]; linear_combination this
  have hτ : τ i = ∑ j ∈ Finset.range n, R j := by
    rw [hlast, telescope5 (P 0) R h0 hstep (n - 1) (by omega)]
    conv_rhs => rw [← Nat.sub_add_cancel hn1, Finset.sum_range_succ]
  rw [hτ, tableOccs, List.flatMap, List.map_flatten, List.sum_flatten]
  simp only [List.map_map]
  rw [list_map_range_sum]
  exact Finset.sum_congr rfl fun j hj => hrow j (Finset.mem_range.mp hj)

/-- The terminals of a shard add up to the LogUp sum of its occurrences. -/
theorem terminals_eq_shardSum {w : Bool} (hairs : S.airs = shardAirs w)
    (hdb : ∀ i < S.airs.length, S.db i ≤ 32)
    (hvan : ∀ i < S.airs.length, ∀ j < 2 ^ S.db i, ∀ C ∈ (S.air i).constraints,
      (C.eval (polyAssign O S τ ch i)).eval (ι3 (ωF (S.db i) ^ j)) = 0)
    (hden : ∀ o ∈ shardOccs S O, denom ch.alphaL ch.betaL o ≠ 0) :
    ((List.range S.airs.length).map τ).sum =
      ((shardOccs S O).map fun o => ι3 o.mult / denom ch.alphaL ch.betaL o).sum := by
  rw [shardOccs, shardOccsOf, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [Function.comp_apply]
  exact terminal_eq_sum O S τ ch hairs i hi' (hdb i hi') (hvan i hi') fun o ho =>
    hden o (List.mem_flatMap.mpr ⟨i, hi, ho⟩)

/-- **LogUp across shards.**  If in every shard every constraint vanishes on every row, every
shard uses the shared pair `(α_L, β_L)`, the terminals of all shards add to zero and the
shared pair is good for the joint occurrences, then every bus balances over all shards. -/
theorem netZero_joint (n : ℕ) (Sh : ℕ → ShardShape) (Ob : ℕ → Oracles) (τs : ℕ → ℕ → K3)
    (chs : ℕ → ChallengesK3) (aL bL : K3) (w : ℕ → Bool)
    (hairs : ∀ k < n, (Sh k).airs = shardAirs (w k))
    (hdb : ∀ k < n, ∀ i < (Sh k).airs.length, (Sh k).db i ≤ 32)
    (hch : ∀ k < n, (chs k).alphaL = aL ∧ (chs k).betaL = bL)
    (hvan : ∀ k < n, ∀ i < (Sh k).airs.length, ∀ j < 2 ^ (Sh k).db i,
      ∀ C ∈ ((Sh k).air i).constraints,
      (C.eval (polyAssign (Ob k) (Sh k) (τs k) (chs k) i)).eval
        (ι3 (ωF ((Sh k).db i) ^ j)) = 0)
    (hL : GoodLogUp (jointOccs n Sh Ob) aL bL)
    (hsum : ((List.range n).map fun k =>
      ((List.range (Sh k).airs.length).map (τs k)).sum).sum = 0) :
    NetZero (jointOccs n Sh Ob) := by
  apply hL.2
  rw [← hsum, jointOccs, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.mp hk
  simp only [Function.comp_apply]
  obtain ⟨ha, hb⟩ := hch k hk'
  have := terminals_eq_shardSum (Ob k) (Sh k) (τs k) (chs k) (hairs k hk') (hdb k hk')
    (hvan k hk') (fun o ho => by
      rw [ha, hb]; exact hL.1 o (List.mem_flatMap.mpr ⟨k, hk, ho⟩))
  rw [this, ha, hb]

end Verifier.V4
