import Verifier.V4.Proof.BridgeTrace
import Verifier.Proof.BridgeInput

/-!
# The v4 input skeleton encodes the formula

The v4 `T_input` skeleton `inputTableV4F` lays out clause `c` (0-based) on the rows
`off c, …, off c + |C_c| − 1` with `(id, pos, lit, is_last) = (1 + c, q + 1, C_c[q],
[q + 1 = |C_c|])`, and zero rows beyond; after the id shift this is the model's
`EncodesFormula` (`encodes_of`), whose pad rows need only `pos = 0`.  The offsets and the
fit `totalLits ≤ 2^{inputDb}` are in `Verifier/Proof/BridgeInput.lean`.
-/

namespace Verifier.V4

open Soundness.Model (F)
open Verifier.Bridge (off getD_eq getElem?_flatMap_range length_flatMap_range)

/-- The `q`-th row of clause `c` of the v4 skeleton. -/
def skelRow4 (cnf : Cnf) (c q : ℕ) : List Fp :=
  [((1 + c : ℕ) : Fp), ((q + 1 : ℕ) : Fp), litF ((Bridge.clauseAt cnf c).getD q 0),
    if q + 1 = (Bridge.clauseAt cnf c).size then 1 else 0]

theorem inputRowsV4F_eq (cnf : Cnf) :
    inputRowsV4F cnf = (List.range cnf.clauses.size).flatMap
      fun i => (List.range (Bridge.clauseAt cnf i).size).map (skelRow4 cnf i) := rfl

theorem inputRowsV4F_length (cnf : Cnf) :
    (inputRowsV4F cnf).length = off cnf cnf.clauses.size := by
  rw [inputRowsV4F_eq, length_flatMap_range]
  simp [off]

theorem inputTableV4F_at (cnf : Cnf) {c q : ℕ} (hc : c < cnf.clauses.size)
    (hq : q < (Bridge.clauseAt cnf c).size) (col : ℕ) :
    inputTableV4F cnf (off cnf c + q) col = (skelRow4 cnf c q).getD col 0 := by
  unfold inputTableV4F
  rw [getD_eq (inputRowsV4F cnf), inputRowsV4F_eq]
  have := getElem?_flatMap_range
    (fun i => (List.range (Bridge.clauseAt cnf i).size).map (skelRow4 cnf i))
    cnf.clauses.size c q hc (by simpa using hq)
  simp only [List.length_map, List.length_range] at this
  rw [off, this]
  simp [hq]

theorem inputTableV4F_pad (cnf : Cnf) {j : ℕ} (hj : off cnf cnf.clauses.size ≤ j) (col : ℕ) :
    inputTableV4F cnf j col = 0 := by
  unfold inputTableV4F
  rw [← inputRowsV4F_length] at hj
  rw [getD_eq (inputRowsV4F cnf), List.getElem?_eq_none hj]
  rfl

/-- **The input table encodes the formula.** -/
theorem encodes_of {cnf : Cnf} {n : ℕ} {main pre : ℕ → ℕ → Fp}
    (hpre : ∀ j < n, ∀ c < 4, pre j c = inputTableV4F cnf j c)
    (hfit : off cnf cnf.clauses.size ≤ n) :
    Soundness.V4.Model.EncodesFormula (inputTbl n main pre) (formulaOf cnf) := by
  refine ⟨off cnf, rfl, fun c _ => ?_, ?_, fun i hi hi' => ?_, fun c hc q hq => ?_⟩
  · rw [off, Finset.sum_range_succ, Bridge.formulaOf_getD]
    simp [off]
  · rw [Bridge.formulaOf_length]; exact hfit
  · rw [Bridge.formulaOf_length] at hi
    show pre i 1 = 0
    rw [hpre i hi' 1 (by norm_num), inputTableV4F_pad cnf hi]
  · rw [Bridge.formulaOf_length] at hc
    rw [Bridge.formulaOf_getD, List.length_map, Array.length_toList] at hq ⊢
    have hlt : off cnf c + q < off cnf cnf.clauses.size := by
      have h1 : off cnf c + (Bridge.clauseAt cnf c).size ≤ off cnf cnf.clauses.size := by
        rw [off, ← Finset.sum_range_succ]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono hc)
      omega
    have hj : off cnf c + q < n := lt_of_lt_of_le hlt hfit
    have e : ∀ col < 4, pre (off cnf c + q) col = (skelRow4 cnf c q).getD col 0 :=
      fun col hcol => by rw [hpre _ hj col hcol, inputTableV4F_at cnf hc hq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show pre (off cnf c + q) 0 - 1 = (c : F)
      rw [e 0 (by norm_num)]
      simp [skelRow4]
    · show pre (off cnf c + q) 1 = _
      rw [e 1 (by norm_num)]; simp [skelRow4]
    · show pre (off cnf c + q) 2 = _
      rw [e 2 (by norm_num)]
      rw [getD_eq (List.map _ _), List.getElem?_map, List.getElem?_eq_getElem (by simpa using hq)]
      simp [skelRow4, Array.getD_eq_getD_getElem?, hq]
    · show pre (off cnf c + q) 3 = _
      rw [e 3 (by norm_num)]; simp [skelRow4]

end Verifier.V4
