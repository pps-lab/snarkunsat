import Verifier.V4.Proof.Ipm.ClaimVals
import Verifier.V4.Proof.Ipm.ExtractRow

/-!
# Geometry of the committed matrices, and agreement of input openings

`widthAt_pos`, `maxH_dimsOf` (the tallest LDE height of a commitment is `2^maxLhOf`),
`dims_pow`; `agrees_input`: an accepted opening of an input commitment reads the rows `leafRow`
extracts from the trace at the root's creation.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.V4.Pcs
open Verifier.Hash (mgeom widthAt mem_tallestFirst)

theorem foldl_max_ge (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => exact le_trans (le_max_left a x) (ih _)

theorem foldl_max_mem (l : List ℕ) (a : ℕ) : l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => left; rfl
  | cons x l ih =>
    rcases ih (max a x) with h | h
    · rw [List.foldl_cons, h]
      rcases le_total a x with hax | hax
      · right; rw [max_eq_right hax]; exact List.mem_cons_self ..
      · left; exact max_eq_left hax
    · right; rw [List.foldl_cons]; exact List.mem_cons_of_mem _ h

theorem widthAt_pos {dims : List (ℕ × ℕ)} (hne : dims ≠ []) (hw : ∀ d ∈ dims, 0 < d.1) :
    0 < widthAt dims (mgeom dims).2.1 := by
  have hmax : ∃ i, ∃ hi : i < dims.length, (dims[i]'hi).2 = (mgeom dims).2.1 := by
    show ∃ i, ∃ hi : i < dims.length, (dims[i]'hi).2 = (dims.map (·.2)).foldl max 0
    rcases foldl_max_mem (dims.map (·.2)) 0 with h | h
    · obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hne
      refine ⟨0, by simp, ?_⟩
      rw [h]
      have := (foldl_max_ge ((d :: ds).map (·.2)) 0)
      have hd : d.2 ≤ ((d :: ds).map (·.2)).foldl max 0 := by
        rw [List.map_cons, List.foldl_cons]
        exact le_trans (le_max_right 0 d.2) (foldl_max_ge _ _)
      rw [h] at hd
      simp only [List.getElem_cons_zero]; omega
    · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
      exact ⟨i, by simpa using hi, by simpa using he⟩
  obtain ⟨i, hi, he⟩ := hmax
  unfold widthAt
  have hmem : (i, (mgeom dims).2.1) ∈ ((mgeom dims).2.2.2.filter (·.2 == (mgeom dims).2.1)) := by
    rw [List.mem_filter]
    refine ⟨?_, by simp⟩
    show (i, (mgeom dims).2.1) ∈ tallestFirst (dims.map (·.2))
    rw [mem_tallestFirst]
    refine ⟨by simpa using hi, ?_⟩
    simp [List.getElem?_eq_getElem hi, he]
  have hpos : 0 < (dims.getD i (0, 0)).1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hw _ (List.getElem_mem hi)
  calc 0 < (dims.getD i (0, 0)).1 := hpos
    _ ≤ _ := List.le_sum_of_mem (List.mem_map.2 ⟨_, hmem, rfl⟩)

theorem foldl_max_pow_aux : ∀ (l : List ℕ) (b : ℕ),
    (l.map (2 ^ ·)).foldl max (2 ^ b) = 2 ^ (l.foldl max b)
  | [], b => rfl
  | x :: l, b => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    rw [show max (2 ^ b) (2 ^ x) = 2 ^ (max b x) by
      rcases le_total b x with h | h
      · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_right (by norm_num) h)]
      · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_right (by norm_num) h)]]
    exact foldl_max_pow_aux l _

theorem foldl_max_pow {l : List ℕ} (hne : l ≠ []) :
    (l.map (2 ^ ·)).foldl max 0 = 2 ^ (l.foldl max 0) := by
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.map_cons, List.foldl_cons, List.foldl_cons, Nat.zero_max, Nat.zero_max]
  exact foldl_max_pow_aux l x

theorem maxH_dimsOf {rnd : RoundClaim} (hne : rnd.mats ≠ []) :
    (mgeom (dimsOf rnd)).2.1 = 2 ^ maxLhOf rnd := by
  show ((dimsOf rnd).map (·.2)).foldl max 0 = _
  unfold dimsOf maxLhOf
  rw [List.map_map]
  have := foldl_max_pow (l := rnd.mats.map (·.logSize + logBlowup)) (by simpa using hne)
  rw [List.map_map] at this
  exact this

theorem dimsOf_length (rnd : RoundClaim) : (dimsOf rnd).length = rnd.mats.length := by
  simp [dimsOf]

theorem dimsOf_getD (rnd : RoundClaim) {b : ℕ} (hb : b < rnd.mats.length) :
    ((dimsOf rnd).getD b (0, 0)).2 = 2 ^ lhOf (rnd.mats.getD b default) := by
  unfold dimsOf lhOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hb,
    List.getD_eq_getElem?_getD (l := rnd.mats), List.getElem?_eq_getElem hb]
  rfl

/-- The matrix-row geometry of a commitment's claims. -/
theorem dims_pow {rnd : RoundClaim} {b : ℕ} (hb : b < rnd.mats.length) :
    ((dimsOf rnd).getD b (0, 0)).2 * 2 ^ (maxLhOf rnd - lhOf (rnd.mats.getD b default)) =
      (mgeom (dimsOf rnd)).2.1 := by
  have hne : rnd.mats ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hle : lhOf (rnd.mats.getD b default) ≤ maxLhOf rnd := by
    apply lh_le_maxLhOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
    exact List.getElem_mem hb
  rw [dimsOf_getD rnd hb, maxH_dimsOf hne, ← pow_add, Nat.add_sub_cancel' hle]

theorem dims_log {rnd : RoundClaim} (hne : rnd.mats ≠ []) (b : ℕ) :
    maxLhOf rnd - lhOf (rnd.mats.getD b default) ≤ log2 (mgeom (dimsOf rnd)).2.1 := by
  rw [maxH_dimsOf hne, Verifier.Hash.log2_pow']; omega

theorem rowsF_getD (rows : Array (Array FE)) (b : ℕ) :
    (Verifier.Hash.rowsF rows).getD b [] = Pcs.rowF (rows.getD b #[]) := by
  unfold Verifier.Hash.rowsF Pcs.rowF
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getD_eq_getD_getElem?]
  cases rows[b]? <;> rfl

section Trace

open Verifier.HashW Verifier.V4.Hash OracleComp

variable {t : Hist 6} {π : Equiv.Perm St12} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **An accepted input opening reads the extracted rows.** -/
theorem agrees_input {rnd : RoundClaim} {root : Digest} (hroot : rnd.commit[0]? = some root)
    (hw : ∀ d ∈ dimsOf rnd, 0 < d.1) (hne : rnd.mats ≠ []) {idx : ℕ} {rows : Array (Array FE)}
    {path : Array Digest}
    (hacc : (merkleVerify rnd.commit (dimsOf rnd) idx rows path).eval (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (merkleVerify rnd.commit (dimsOf rnd) idx rows path).log (liftPerm12 π),
      logEntry12 e ∈ t) {b : ℕ} (hb : b < rows.size) :
    Pcs.rowF (rows.getD b #[]) = leafRow t (digestBlk root) (dimsOf rnd)
      (maxLhOf rnd - lhOf (rnd.mats.getD b default)) b
      (idx >>> (maxLhOf rnd - lhOf (rnd.mats.getD b default))) := by
  obtain ⟨hlen, -⟩ := merkleVerify_true π hacc
  have hbm : b < rnd.mats.length := by rw [← dimsOf_length, hlen]; exact hb
  have hdne : dimsOf rnd ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  obtain ⟨-, he⟩ := extractC_merkleVerify ht hnc hacc hlog hroot (widthAt_pos hdne hw)
  rw [leafRow_eq he (by rw [dimsOf_length]; exact hbm) (dims_pow hbm) (dims_log hne b),
    rowsF_getD]

end Trace

end Verifier.V4.Ipm
