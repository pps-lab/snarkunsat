import Verifier.V4.Proof.Pcs.ColPoly
import Verifier.V4.Proof.Model

/-!
# The v4 public preprocessed skeletons, row by row

The v4 verifier commits to `inputPreprocessed cnf` (one row `(id, pos, lit, is_last)` per
literal, then zero rows) and `rngPreprocessed` (`0, …, 2^rangeBits − 1`, `rangeBits = 20`).  Over `Fp` these are
`inputTableV4F` (`inputPreprocessed_entry`) and the identity column (`rngPreprocessed_entry`).
-/

namespace Verifier.V4.Pcs

open Soundness.Model

/-- A loop in `Id` whose body appends `G a` to an array. -/
theorem forIn_id_append {α β : Type} (l : List α) (init : Array β)
    (body : α → Array β → Id (ForInStep (Array β))) (G : α → List β)
    (hb : ∀ a s, ∃ s', body a s = pure (.yield s') ∧ s'.toList = s.toList ++ G a) :
    (Id.run (forIn l init body)).toList = init.toList ++ l.flatMap G := by
  induction l generalizing init with
  | nil => simp [Id.run]; rfl
  | cons a l ih =>
    obtain ⟨s', hs', hl⟩ := hb a init
    rw [List.forIn_cons, hs', pure_bind]
    dsimp only
    rw [ih, hl, List.flatMap_cons, List.append_assoc]

theorem forIn_range_id_append {β : Type} (r : Std.Legacy.Range) (init : Array β)
    (body : ℕ → Array β → Id (ForInStep (Array β))) (G : ℕ → List β)
    (hb : ∀ a s, ∃ s', body a s = pure (.yield s') ∧ s'.toList = s.toList ++ G a) :
    (Id.run (forIn r init body)).toList =
      init.toList ++ (List.range' r.start r.size r.step).flatMap G := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_id_append _ init body G hb

/-- The literal rows of the v4 input skeleton, as words. -/
def inRowFE (cnf : Cnf) (i j : ℕ) : Array FE :=
  #[FE.ofNat (inputIdStart + i), FE.ofNat (j + 1), litGL (cnf.clauses[i]!)[j]!,
    if (j + 1 == cnf.clauses[i]!.size) = true then FE.one else FE.zero]

/-- All literal rows. -/
def inRowsFE (cnf : Cnf) : List (Array FE) :=
  (List.range cnf.clauses.size).flatMap fun i =>
    (List.range cnf.clauses[i]!.size).map fun j => inRowFE cnf i j

/-- The zero row. -/
def zeroRow : Array FE := #[FE.zero, FE.zero, FE.zero, FE.zero]

theorem flatMap_single {α β : Type} (l : List α) (f : α → β) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem inputPreprocessed_toList (cnf : Cnf) :
    ∃ k, (inputPreprocessed cnf).toList = inRowsFE cnf ++ List.replicate k zeroRow := by
  unfold inputPreprocessed
  dsimp only
  rw [Id.run_bind, Id.run_bind, Id.run_pure]
  rw [forIn_range_id_append _ _ _ (fun _ => [zeroRow]) (fun j s => ⟨_, rfl, by simp [zeroRow]⟩)]
  rw [forIn_range_id_append _ _ _
    (fun i => (List.range cnf.clauses[i]!.size).map fun j => inRowFE cnf i j) ?_]
  · have hA : ∀ r : Std.Legacy.Range, r = [:cnf.clauses.size] →
        (#[] : Array (Array FE)).toList ++ (List.range' r.start r.size r.step).flatMap
          (fun i => (List.range cnf.clauses[i]!.size).map fun j => inRowFE cnf i j) =
          inRowsFE cnf := by
      rintro r rfl; simp [inRowsFE, List.range_eq_range']
    rw [flatMap_single, List.map_const', hA _ rfl]
    exact ⟨_, rfl⟩
  · intro i s
    refine ⟨_, rfl, ?_⟩
    refine (forIn_range_id_append _ _ _ (fun j => [inRowFE cnf i j])
      (fun j s => ⟨_, rfl, by simp [inRowFE]⟩)).trans ?_
    simp [List.range_eq_range', flatMap_single]

theorem litGL_toF (l : ℤ) : (litGL l).toF = litF l := by
  unfold litGL litF
  split_ifs <;> simp [FE.toF_neg, FE.toF_ofNat]

theorem getElem!_eq_getD_int (c : Array ℤ) (j : ℕ) : c[j]! = c.getD j 0 := by
  by_cases hj : j < c.size
  · rw [getElem!_pos c j hj, getD_eq_getElem_arr hj]
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    simp [hj]

theorem getElem!_eq_getD_arr (c : Array (Array ℤ)) (i : ℕ) : c[i]! = c.getD i #[] := by
  by_cases hi : i < c.size
  · rw [getElem!_pos c i hi, getD_eq_getElem_arr hi]
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    simp [hi]; rfl

/-- The v4 input skeleton over `Fp` is the word skeleton read through `FE.toF`. -/
theorem inputRowsV4F_eq (cnf : Cnf) :
    inputRowsV4F cnf = (inRowsFE cnf).map fun r => r.toList.map FE.toF := by
  unfold inputRowsV4F inRowsFE
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  rw [List.map_map]
  simp only [getElem!_eq_getD_arr]
  apply List.map_congr_left
  intro j hj
  have e : ∀ p : Prop, ∀ [Decidable p], (if p then FE.one else FE.zero).toF = if p then 1 else 0 := by
    intro p _; split_ifs <;> simp [FE.toF_one, FE.toF_zero]
  simp only [Function.comp, inRowFE, getElem!_eq_getD_arr, getElem!_eq_getD_int, inputIdStart,
    List.map_cons, List.map_nil, FE.toF_ofNat, litGL_toF, beq_iff_eq]
  rw [e]

theorem arr_getD_toList {α : Type} (a : Array α) (j : ℕ) (d : α) : a.getD j d = a.toList.getD j d := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- **The committed input skeleton is the v4 input table.** -/
theorem inputPreprocessed_entry (cnf : Cnf) (j : ℕ) {c : ℕ} (hc : c < 4) :
    (((inputPreprocessed cnf).getD j #[]).getD c FE.zero).toF = inputTableV4F cnf j c := by
  obtain ⟨k, hk⟩ := inputPreprocessed_toList cnf
  rw [inputTableV4F, inputRowsV4F_eq cnf, arr_getD_toList (inputPreprocessed cnf), hk]
  by_cases hj : j < (inRowsFE cnf).length
  · have e1 : (inRowsFE cnf ++ List.replicate k zeroRow).getD j #[] = (inRowsFE cnf)[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, List.getElem?_eq_getElem hj,
        Option.getD_some]
    have e2 : ((inRowsFE cnf).map fun r => r.toList.map FE.toF).getD j [] =
        (inRowsFE cnf)[j].toList.map FE.toF := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some]
    rw [e1, e2]; exact (rowF_getD _ _).symm
  · have e2 : ((inRowsFE cnf).map fun r => r.toList.map FE.toF).getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    rw [e2, List.getD_nil]
    have e1 : ∀ d ∈ [zeroRow, #[]], (d.getD c FE.zero).toF = 0 := by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · interval_cases c <;> exact FE.toF_zero
      · exact FE.toF_zero
    apply e1
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    by_cases hk' : j - (inRowsFE cnf).length < k
    · rw [List.getElem?_replicate, ite_eq_left hk', Option.getD_some]; simp
    · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]; simp

/-- **The committed range column is the identity.** -/
theorem rngPreprocessed_entry {j : ℕ} (hj : j < 2 ^ rangeBits) :
    ((rngPreprocessed.getD j #[]).getD 0 FE.zero).toF = (j : Fp) := by
  have hs : j < ((Array.range (2 ^ rangeBits)).map fun i => #[FE.ofNat i]).size := by
    rw [Array.size_map, Array.size_range]; exact hj
  rw [rngPreprocessed, getD_eq_getElem_arr hs, Array.getElem_map, Array.getElem_range]
  exact FE.toF_ofNat j

end Verifier.V4.Pcs
