import Verifier.V4.Proof.Rows
import Verifier.Proof.Ood
import Verifier.Proof.CountingLogUp

/-!
# Syntactic facts about the five v4 AIRs

Every fact the proof needs about the constraint data of `Verifier/V4/Exec/Air.lean`, each
decided once per AIR of `allAirs`, and transported to a shard's instance positions by
`shardAirs_getD` (shard `0` carries all five AIRs, every other shard the last four).
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

/-- The position in `allAirs` of instance `i` of a shard (`withInput = w`). -/
def airIdx (w : Bool) (i : ℕ) : ℕ := if w then i else i + 1

theorem shardAirs_length (w : Bool) : (shardAirs w).length = if w then 5 else 4 := by
  cases w <;> rfl

theorem shardAirs_getD (w : Bool) (i : ℕ) :
    (shardAirs w).getD i default = allAirs.getD (airIdx w i) default := by
  cases w
  · simp only [shardAirs, airIdx, Bool.false_eq_true, ite_false, List.getD_eq_getElem?_getD,
      List.getElem?_drop]
    congr 2; omega
  · rfl

theorem airIdx_lt {w : Bool} {i : ℕ} (hi : i < (shardAirs w).length) : airIdx w i < 5 := by
  rw [shardAirs_length] at hi
  cases w <;> simp_all [airIdx]; omega

/-! ## Decided facts, per AIR of `allAirs` -/

theorem all_base_gated : ∀ i < 5, ∀ C ∈ (allAirs.getD i default).base, gatedOK C = true := by
  intro i hi
  interval_cases i <;> decide

theorem all_constraints_valid : ∀ i < 5, ∀ C ∈ (allAirs.getD i default).constraints,
    C.varsOK (validVar (allAirs.getD i default)) = true := by
  intro i hi
  interval_cases i <;> decide

theorem all_lookups_wf : ∀ i < 5, ∀ l ∈ (allAirs.getD i default).lookups,
    l.mults.length = l.tuples.length ∧ (∀ t ∈ l.tuples, ∀ e ∈ t, e.varsOK baseVar = true) ∧
      ∀ m ∈ l.mults, m.varsOK baseVar = true := by
  intro i hi
  interval_cases i <;> decide

theorem all_lookups_nonempty : ∀ i < 5, (allAirs.getD i default).lookups ≠ [] := by
  intro i hi
  interval_cases i <;> decide

theorem all_lookups_small : ∀ i < 5, ∀ l ∈ (allAirs.getD i default).lookups,
    l.tuples.length = 1 ∨ l.tuples.length = 2 := by
  intro i hi
  interval_cases i <;> decide

theorem all_lookups_tupleWidth : ∀ i < 5, ∀ l ∈ (allAirs.getD i default).lookups,
    ∀ t ∈ l.tuples, l.bus ≤ 2 ∧ t.length = busLen l.bus := by
  intro i hi
  interval_cases i <;> decide

theorem all_degMul_le_four : ∀ i < 5, ∀ e ∈ (allAirs.getD i default).constraints,
    e.degMul ≤ 4 := by
  intro i hi
  interval_cases i <;> decide

theorem all_logChunks_le_one : ∀ i < 5, (allAirs.getD i default).logChunks ≤ 1 := by
  intro i hi
  interval_cases i <;> decide

/-! ## The same facts at a shard's instance positions -/

section
variable {w : Bool} {i : ℕ} (hi : i < (shardAirs w).length)
include hi

theorem base_gated : ∀ C ∈ ((shardAirs w).getD i default).base, gatedOK C = true := by
  rw [shardAirs_getD]; exact all_base_gated _ (airIdx_lt hi)

theorem constraints_valid : ∀ C ∈ ((shardAirs w).getD i default).constraints,
    C.varsOK (validVar ((shardAirs w).getD i default)) = true := by
  rw [shardAirs_getD]; exact all_constraints_valid _ (airIdx_lt hi)

theorem lookups_wf : ∀ l ∈ ((shardAirs w).getD i default).lookups,
    l.mults.length = l.tuples.length ∧ (∀ t ∈ l.tuples, ∀ e ∈ t, e.varsOK baseVar = true) ∧
      ∀ m ∈ l.mults, m.varsOK baseVar = true := by
  rw [shardAirs_getD]; exact all_lookups_wf _ (airIdx_lt hi)

theorem lookups_nonempty : ((shardAirs w).getD i default).lookups ≠ [] := by
  rw [shardAirs_getD]; exact all_lookups_nonempty _ (airIdx_lt hi)

theorem lookups_small : ∀ l ∈ ((shardAirs w).getD i default).lookups,
    l.tuples.length = 1 ∨ l.tuples.length = 2 := by
  rw [shardAirs_getD]; exact all_lookups_small _ (airIdx_lt hi)

theorem lookups_tupleWidth : ∀ l ∈ ((shardAirs w).getD i default).lookups,
    ∀ t ∈ l.tuples, l.bus ≤ 2 ∧ t.length = busLen l.bus := by
  rw [shardAirs_getD]; exact all_lookups_tupleWidth _ (airIdx_lt hi)

theorem degMul_le_four : ∀ e ∈ ((shardAirs w).getD i default).constraints, e.degMul ≤ 4 := by
  rw [shardAirs_getD]; exact all_degMul_le_four _ (airIdx_lt hi)

theorem logChunks_le_one : ((shardAirs w).getD i default).logChunks ≤ 1 := by
  rw [shardAirs_getD]; exact all_logChunks_le_one _ (airIdx_lt hi)

end

end Verifier.V4
