import Soundness.V4.Analysis.CopyReplica
import Soundness.V4.Analysis.HintCopies
import Soundness.V4.Analysis.ConflictCopies

/-!
# Each copy of a line replicates an earlier clause

For a line `j` and a chain index `i ∈ [1, k_j + 1]` — a hint copy for `i ≤ k_j`, the conflict
copy for `i = k_j + 1` — the copy's citation is the cast of a natural `c < j`, and the copy is
exactly `clauseAt tr Φ c`:

* **replica** (COPY with the end-of-clause flag): every row of the copy consumes its tuple
  with count `is_real = 1`, so each tuple is a clause position (`copy_provider`,
  `clauseTuple_of_provided` — the copy's positions are `≥ 1`, which keeps `T_input`'s pad
  rows out), and `replica_of_tuples` assembles them;
* **`c < j`** (P1): the two RANGE limbs of the id gap — on the hint copy's unique unit row
  (`hi` read through `s_u`, R_ord, and `lo` = R_gap), on the conflict copy's last row (`hi`
  and `lo` columns) — make `line - 1 - h = lo + 2^20 · hi` with both limbs `< 2^20`, and ids
  are `< 2^29` (`lt_of_gap`).  H4's exactly-one unit row is what guarantees every hint copy
  is gap-checked.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F Formula goldilocks)
open Soundness.V4.Model

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- The head of a list read along a block. -/
theorem headD_map_range {α : Type} {P : ℕ} (hP : 1 ≤ P) (f : ℕ → α) (d : α) :
    ((List.range P).map f).headD d = f 0 := by
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.headD_cons]

/-- `ZMod.val` of a small cast. -/
theorem val_natCast_small {c : ℕ} (hc : c < 2 ^ 29) : ((c : F)).val = c := by
  have := goldilocks_gt
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- **The copies of a line.**  Copy `i ∈ [1, k_j + 1]` of line `j` cites an id `c < j` and
replicates `clauseAt tr Φ c` exactly. -/
theorem copy_cites (hv : ValidShardedTrace m n L Φ tr) {j i : ℕ} (hj1 : n ≤ j)
    (hj2 : j ≤ n + L) (hi1 : 1 ≤ i) (hi2 : i ≤ chainLen tr j + 1) :
    ∃ c : ℕ, c < j ∧ cite tr j i = (c : F) ∧ copyLits tr j i = clauseAt tr Φ c := by
  have hp := goldilocks_gt
  have hnL := nL_lt hv
  obtain ⟨k, hk, hk1, hk2⟩ := owner_exists hv hj1 hj2
  obtain ⟨-, ⟨hH1, hH⟩, ⟨hC1, hC⟩⟩ := hv.heightBound k hk
  obtain ⟨K, hK, -, hcl, -, hcopies⟩ := hint_line_structure hv hk hk1 hk2
  rcases Nat.lt_or_ge (chainLen tr j) i with hlt | hle
  · -- the conflict copy
    obtain ⟨s, P, hc⟩ := conflict_line_structure hv hk hk1 hk2
    have hcite : cite tr j i = (tr.seg k).conflict.h s := by
      rw [cite, ite_eq_right (by omega), conflictCite, hc.rows, List.map_map,
        headD_map_range hc.pos_P]
      rfl
    have hlits : copyLits tr j i = (List.range P).map fun q => (tr.seg k).conflict.lit (s + q) := by
      rw [copyLits, ite_eq_right (by omega), conflictLits, hc.rows, List.map_map]; rfl
    obtain ⟨c, hcL, hcc, hrep⟩ := replica_of_tuples hv (P := P) (hc := (tr.seg k).conflict.h s)
      (lit := fun q => (tr.seg k).conflict.lit (s + q))
      (lastF := fun q => (tr.seg k).conflict.last (s + q)) hc.pos_P
      (by have := hc.fits; omega) hc.last fun q hq => by
        refine clauseTuple_of_provided hv (natCast_ne_zero (by omega) (by have := hc.fits; omega))
          (copy_provider hv hk (Or.inr ⟨s + q, by have := hc.fits; omega, hc.real q hq, ?_⟩))
        rw [hc.pos q hq, hc.h q hq]
    refine ⟨c, ?_, by rw [hcite, hcc], by rw [hlits, hrep]⟩
    -- the gap check on the copy's last row
    have hlastrow := hc.last (P - 1) (by have := hc.pos_P; omega)
    rw [ite_eq_left rfl] at hlastrow
    have hfit := hc.fits
    have hPpos := hc.pos_P
    obtain ⟨hi', hhi, hhi'⟩ := rng_provider hv hk (Or.inr (Or.inr (Or.inl
      ⟨s + (P - 1), by omega, hlastrow, rfl⟩)))
    obtain ⟨lo, hlo, hlo'⟩ := rng_provider hv hk (Or.inr (Or.inr (Or.inr
      ⟨s + (P - 1), by omega, hlastrow, rfl⟩)))
    rw [hc.line (P - 1) (by omega), hc.h (P - 1) (by omega), hcc, hhi'] at hlo'
    exact lt_of_gap (by omega) (by omega) hlo hhi hlo'
  · -- a hint copy
    rw [hcl] at hle
    obtain ⟨s, P, hc⟩ := hcopies i hi1 hle
    have hle' : i ≤ chainLen tr j := by rw [hcl]; exact hle
    have hcite : cite tr j i = (tr.seg k).hint.h s := by
      rw [cite, ite_eq_left hle', hintCite, hc.rows, List.map_map, headD_map_range hc.pos_P]
      rfl
    have hlits : copyLits tr j i = (List.range P).map fun q => (tr.seg k).hint.lit (s + q) := by
      rw [copyLits, ite_eq_left hle', hintCopyLits, hc.rows, List.map_map]; rfl
    obtain ⟨c, hcL, hcc, hrep⟩ := replica_of_tuples hv (P := P) (hc := (tr.seg k).hint.h s)
      (lit := fun q => (tr.seg k).hint.lit (s + q))
      (lastF := fun q => (tr.seg k).hint.last (s + q)) hc.pos_P
      (by have := hc.fits; omega) hc.last fun q hq => by
        refine clauseTuple_of_provided hv (natCast_ne_zero (by omega) (by have := hc.fits; omega))
          (copy_provider hv hk (Or.inl ⟨s + q, by have := hc.fits; omega, hc.real q hq, ?_⟩))
        rw [hc.pos q hq, hc.h q hq]
    refine ⟨c, ?_, by rw [hcite, hcc], by rw [hlits, hrep]⟩
    -- the gap check on the copy's unit row
    obtain ⟨qu, hqu, huu, -⟩ := hc.unit
    have hfit := hc.fits
    have hreal := hc.real qu hqu
    obtain ⟨hi', hhi, hhi'⟩ := rng_provider hv hk (Or.inl ⟨s + qu, by omega, hreal, rfl⟩)
    obtain ⟨lo, hlo, hlo'⟩ := rng_provider hv hk (Or.inr (Or.inl
      ⟨s + qu, by omega, by rw [huu, hreal, one_mul], rfl⟩))
    rw [hc.line qu hqu, hc.h qu hqu, hcc, hhi'] at hlo'
    exact lt_of_gap (by omega) (by omega) hlo hhi hlo'

end Soundness.V4.Analysis
