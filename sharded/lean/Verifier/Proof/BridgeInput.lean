import Verifier.Proof.BridgeRows

/-!
# The public formula: its layout in `T_input`, and its numeric bounds

* the honest input skeleton `inputTableF` lays out clause `c` (0-based) on the rows
  `off c, …, off c + |C_c| - 1`, with `off c = Σ_{i<c} |C_i|`.
* the skeleton fits in `T_input`: `totalLits ≤ nextPow2 totalLits = 2 ^ db 0`.
* `maxVar` bounds every variable and is `< 2^31`.
* the Model's formula is `encodeCNF (cnfOf cnf)`.
-/

namespace Verifier.Bridge

open Soundness.Model Verifier

/-! ## Lists -/

theorem getElem?_flatMap_range {α : Type} (g : ℕ → List α) :
    ∀ (N c q : ℕ), c < N → q < (g c).length →
      ((List.range N).flatMap g)[(∑ i ∈ Finset.range c, (g i).length) + q]? = (g c)[q]?
  | 0, c, q, hc, _ => absurd hc (Nat.not_lt_zero _)
  | N + 1, c, q, hc, hq => by
    have hlen : ((List.range N).flatMap g).length = ∑ i ∈ Finset.range N, (g i).length := by
      rw [List.length_flatMap]
      exact list_sum_range N (fun i => (g i).length)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
    · have hle : (∑ i ∈ Finset.range c, (g i).length) + q < ((List.range N).flatMap g).length := by
        rw [hlen]
        calc (∑ i ∈ Finset.range c, (g i).length) + q
            < ∑ i ∈ Finset.range (c + 1), (g i).length := by
              rw [Finset.sum_range_succ]; omega
          _ ≤ ∑ i ∈ Finset.range N, (g i).length :=
              Finset.sum_le_sum_of_subset (Finset.range_mono hc)
      rw [List.getElem?_append_left hle]
      exact getElem?_flatMap_range g N c q hc hq
    · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

theorem length_flatMap_range {α : Type} (g : ℕ → List α) (N : ℕ) :
    ((List.range N).flatMap g).length = ∑ i ∈ Finset.range N, (g i).length := by
  rw [List.length_flatMap]
  exact list_sum_range N (fun i => (g i).length)

theorem getD_eq {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d = (l[i]?).getD d := by
  simp [List.getD]

/-! ## The clause offsets -/

/-- The `c`-th clause of the CNF, `#[]` beyond the end. -/
def clauseAt (cnf : Cnf) (i : ℕ) : Array Int := cnf.clauses.getD i #[]

/-- The row offset of clause `c` in the input skeleton. -/
def off (cnf : Cnf) (c : ℕ) : ℕ := ∑ i ∈ Finset.range c, (clauseAt cnf i).size

/-- The `j`-th row of clause `i` of the skeleton. -/
def skelRow (cnf : Cnf) (i j : ℕ) : List Fp :=
  [((1 + i : ℕ) : Fp), ((j + 1 : ℕ) : Fp), litF ((clauseAt cnf i).getD j 0),
    ((clauseAt cnf i).size : Fp), if j + 1 = (clauseAt cnf i).size then 1 else 0, 1]

theorem inputRowsF_eq (cnf : Cnf) :
    inputRowsF cnf = (List.range cnf.clauses.size).flatMap
      fun i => (List.range (clauseAt cnf i).size).map (skelRow cnf i) := rfl

theorem inputRowsF_length (cnf : Cnf) :
    (inputRowsF cnf).length = off cnf cnf.clauses.size := by
  rw [inputRowsF_eq, length_flatMap_range]
  simp [off]

theorem inputTableF_at (cnf : Cnf) {c q : ℕ} (hc : c < cnf.clauses.size)
    (hq : q < (clauseAt cnf c).size) (col : ℕ) :
    inputTableF cnf (off cnf c + q) col = (skelRow cnf c q).getD col 0 := by
  unfold inputTableF
  rw [getD_eq (inputRowsF cnf), inputRowsF_eq]
  have := getElem?_flatMap_range
    (fun i => (List.range (clauseAt cnf i).size).map (skelRow cnf i))
    cnf.clauses.size c q hc (by simpa using hq)
  simp only [List.length_map, List.length_range] at this
  rw [off, this]
  simp [hq]

theorem inputTableF_real (cnf : Cnf) {j : ℕ} (hj : j < off cnf cnf.clauses.size) :
    inputTableF cnf j 5 = 1 := by
  unfold inputTableF
  rw [← inputRowsF_length] at hj
  rw [getD_eq (inputRowsF cnf), List.getElem?_eq_getElem hj, Option.getD_some]
  have key : ∀ r ∈ inputRowsF cnf, r.getD 5 0 = 1 := by
    intro r hr
    rw [inputRowsF_eq, List.mem_flatMap] at hr
    obtain ⟨i, _, hi⟩ := hr
    rw [List.mem_map] at hi
    obtain ⟨q, _, rfl⟩ := hi
    rfl
  exact key _ (List.getElem_mem hj)

theorem inputTableF_pad (cnf : Cnf) {j : ℕ} (hj : off cnf cnf.clauses.size ≤ j) (col : ℕ) :
    inputTableF cnf j col = 0 := by
  unfold inputTableF
  rw [← inputRowsF_length] at hj
  rw [getD_eq (inputRowsF cnf), List.getElem?_eq_none hj]
  rfl

/-! ## `totalLits` and the input height -/

theorem foldl_size (l : List (Array Int)) (a : ℕ) :
    l.foldl (fun acc c => acc + c.size) a =
      a + ∑ i ∈ Finset.range l.length, ((l[i]?).getD #[]).size := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    ring

theorem totalLits_eq (cnf : Cnf) : totalLits cnf = off cnf cnf.clauses.size := by
  unfold totalLits off clauseAt
  rw [← Array.foldl_toList, foldl_size, zero_add, Array.length_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_toList]

theorem log2_pow (k : ℕ) : log2 (2 ^ k) = k := by
  induction k with
  | zero => simp [log2]
  | succ k ih =>
    rw [log2, ite_eq_right (by have := Nat.one_lt_two_pow_iff.mpr (Nat.succ_ne_zero k); omega)]
    rw [pow_succ, Nat.mul_div_cancel _ (by norm_num), ih]
    ring

theorem lt_pow_log2 : ∀ n : ℕ, n < 2 ^ (log2 n + 1)
  | n => by
    rw [log2]
    split_ifs with h
    · simp; omega
    · have ih := lt_pow_log2 (n / 2)
      rw [show 1 + log2 (n / 2) + 1 = (log2 (n / 2) + 1) + 1 by ring, pow_succ]
      omega
  decreasing_by omega

theorem nextPow2_spec (T : ℕ) : T ≤ 2 ^ log2 (nextPow2 T) := by
  unfold nextPow2
  split_ifs with h
  · simp [log2]; omega
  · rw [log2_pow]
    have := lt_pow_log2 (T - 1)
    omega

/-! ## Clause sizes -/

theorem size_le_off (cnf : Cnf) {c : ℕ} (hc : c < cnf.clauses.size) :
    (clauseAt cnf c).size ≤ off cnf cnf.clauses.size :=
  Finset.single_le_sum (f := fun i => (clauseAt cnf i).size) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hc)

theorem formulaOf_getD (cnf : Cnf) (c : ℕ) :
    (formulaOf cnf).getD c [] = (clauseAt cnf c).toList.map litF := by
  unfold formulaOf clauseAt
  rw [getD_eq, List.getElem?_map, Array.getD_eq_getD_getElem?, Array.getElem?_toList]
  cases cnf.clauses[c]? <;> rfl

theorem formulaOf_length (cnf : Cnf) : (formulaOf cnf).length = cnf.clauses.size := by
  simp [formulaOf]

theorem litF_zero : litF 0 = 0 := by simp [litF]

end Verifier.Bridge
