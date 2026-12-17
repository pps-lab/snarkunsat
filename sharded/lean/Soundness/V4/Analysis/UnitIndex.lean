import Soundness.V4.Analysis.HintCopies
import Soundness.V4.Analysis.BusProvider

/-!
# The designated unit of a copy, and what a MEM provider certifies

* `unit_index`: on a hint copy with its unique `is_unit` row at offset `qu`, the read-off's
  `unitPos` is `qu` and `unitLit` is that row's literal (H4's exactly-one unit row makes
  "the first flagged row" the only one).
* `mem_base`: a MEM tuple `(j, s_u, ℓ)` provided by a real row is either a clause literal of
  `C_j` (a `T_derived` row, `s_u = 0`) or the negation of the designated unit of copy
  `t ∈ [1, k_j]` of line `j` with `s_u = t` (a real unit row of `T_hint` — the only `T_hint`
  rows H6/H7 let provide).  These are the two namespaces of `Falsified`; since `hidx ≥ 1`
  they never overlap at index `0`.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F Formula goldilocks)
open Soundness.V4.Model

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- **The designated unit of a copy.** -/
theorem unit_index {k j i s P : ℕ} (hc : HintCopy tr k j i s P) {qu : ℕ} (hqu : qu < P)
    (huu : (tr.seg k).hint.isUnit (s + qu) = 1)
    (hother : ∀ q, q < P → q ≠ qu → (tr.seg k).hint.isUnit (s + q) = 0) :
    unitPos tr j i = qu ∧ unitLit tr j i = (tr.seg k).hint.lit (s + qu) := by
  constructor
  · rw [unitPos, hc.rows, List.findIdx_eq (by rw [List.length_map, List.length_range]; exact hqu)]
    refine ⟨?_, fun q hq => ?_⟩
    · simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq]; exact huu
    · simp only [List.getElem_map, List.getElem_range, decide_eq_false_iff_not]
      rw [hother q (by omega) (by omega)]; exact zero_ne_one
  · have hfilt := filter_range_block (N := P)
      (p := fun q => decide ((tr.seg k).hint.isUnit (s + q) = 1)) (le_refl qu) hqu
      fun r hr => by
        rw [decide_eq_true_iff]
        constructor
        · intro h
          by_contra hne
          rw [hother r hr (by omega)] at h; exact zero_ne_one h
        · intro h; rw [show r = qu by omega]; exact huu
    rw [Nat.sub_self, zero_add] at hfilt
    rw [unitLit, hc.rows, List.filter_map]
    have : ((List.range P).filter ((fun x : ℕ × ℕ => decide ((tr.seg x.1).hint.isUnit x.2 = 1)) ∘
        fun q => (k, s + q))) = List.range' qu 1 := hfilt
    rw [this, List.range'_one, List.map_cons, List.map_cons, List.headD_cons]

/-- **What a MEM provider of line `j` certifies.** -/
theorem mem_base (hv : ValidShardedTrace m n L Φ tr) {j : ℕ} (hj1 : n ≤ j) (hj2 : j ≤ n + L)
    {sU ℓ : F}
    (hprov : (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).derived.height ∧
      (tr.seg k).derived.isReal i = 1 ∧
      ((tr.seg k).derived.id i, (0 : F), (tr.seg k).derived.lit i) = ((j : F), sU, ℓ)) ∨
    (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).hint.height ∧
      (tr.seg k).hint.isReal i = 1 ∧ (tr.seg k).hint.isUnit i = 1 ∧
      ((tr.seg k).hint.line i, (tr.seg k).hint.hidx i, -(tr.seg k).hint.lit i) =
        ((j : F), sU, ℓ))) :
    ℓ ∈ derivedClause tr j ∨
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ chainLen tr j ∧ t ≤ 2 ^ 32 ∧ sU = (t : F) ∧
        ℓ = -(unitLit tr j t) := by
  rcases hprov with ⟨k, hk, i, hi, hreal, htup⟩ | ⟨k', hk', i, hi, hreal, hunit, htup⟩
  · left
    simp only [Prod.mk.injEq] at htup
    obtain ⟨hid, -, hlit⟩ := htup
    rw [derivedClause, List.mem_map]
    refine ⟨(k, i), ?_, hlit⟩
    rw [derivedRows, List.mem_filter, mem_allRows, decide_eq_true_iff]
    exact ⟨⟨hk, hi⟩, hreal, hid⟩
  · right
    simp only [Prod.mk.injEq] at htup
    obtain ⟨hline, hhidx, hlit⟩ := htup
    obtain ⟨k, hk, hk1, hk2⟩ := owner_exists hv hj1 hj2
    obtain ⟨K, hK, hKH, hcl, hrows, hcopies⟩ := hint_line_structure hv hk hk1 hk2
    obtain ⟨rfl, ht1, ht2⟩ := hrows k' i hk' hi hreal hline
    set t := ((tr.seg k').hint.hidx i).val
    obtain ⟨s, P, hc⟩ := hcopies t ht1 ht2
    have hxt : (tr.seg k').hint.hidx i = (t : F) := (ZMod.natCast_zmod_val _).symm
    -- the provider row is a row of copy `t`
    have hmem : (k', i) ∈ hintCopyRows tr j t := by
      rw [hintCopyRows, List.mem_filter, mem_allRows, decide_eq_true_iff]
      exact ⟨⟨hk', hi⟩, hreal, hline, hxt⟩
    rw [hc.rows, List.mem_map] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    simp only [Prod.mk.injEq] at hqe
    obtain ⟨-, rfl⟩ := hqe
    have hqP := List.mem_range.mp hq
    obtain ⟨qu, hqu, huu, hother⟩ := hc.unit
    have hqq : q = qu := by
      by_contra hne; rw [hother q hqP hne] at hunit; exact zero_ne_one hunit
    subst hqq
    obtain ⟨-, hul⟩ := unit_index hc hqu huu hother
    have hH := (hv.heightBound k' hk').2.1.2
    refine ⟨t, ht1, by rw [hcl]; exact ht2, by omega, by rw [← hhidx, hxt], ?_⟩
    rw [hul, ← hlit]

end Soundness.V4.Analysis
