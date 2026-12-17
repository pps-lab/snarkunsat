import Soundness.V4.Analysis.ChainCopies
import Soundness.V4.Analysis.UnitIndex

/-!
# The chain of a line is a RUP derivation of that line (MEM + R_ord)

`LRUPValid.rup` for the sharded read-off, spec §6's inner induction in its syntactic form
(the semantic half is `satClause_of_rupChain`, `Soundness/Analysis/RupSound.lean`):

* `unit_mem` — copy `i ≤ k_j` has its unique unit row at `unitPos`, carrying `unitLit` (H4);
* `others` — every other row of copy `i` is non-unit, so it consumes `(j, s_u, ℓ)` on MEM
  with count `1 - is_unit = 1`; the provider is a clause literal of `C_j` (`s_u = 0`) or the
  unit of copy `t` with `s_u = t` (`mem_base`); and R_ord on the consuming row,
  `hidx - 1 - s_u ∈ [0, 2^20)`, gives `t < i` (P2, `lt_of_ord`);
* `conflict` — every row of the conflict copy consumes on MEM with count `is_real = 1`; any
  index `t ≤ k_j` is allowed, and `mem_base` bounds it by `chainLen`.

`copy_cites` identifies the chain's clauses `clauseAt (citeNat j i)` with the copies.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F Formula goldilocks RupChain Falsified)
open Soundness.V4.Model

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- The chain's clauses are the copies. -/
theorem clause_eq_copy (hv : ValidShardedTrace m n L Φ tr) {j i : ℕ} (hj1 : n ≤ j)
    (hj2 : j ≤ n + L) (hi1 : 1 ≤ i) (hi2 : i ≤ chainLen tr j + 1) :
    clauseAt tr Φ (citeNat tr j i) = copyLits tr j i := by
  obtain ⟨c, hcj, hcite, hcopy⟩ := copy_cites hv hj1 hj2 hi1 hi2
  have := nL_lt hv
  rw [citeNat, hcite, val_natCast_small (by omega), hcopy]

/-- **MEM / H4 / RANGE unit order.** -/
theorem rup_readOff (hv : ValidShardedTrace m n L Φ tr) :
    ∀ j, n ≤ j → j ≤ n + L →
      RupChain (derivedClause tr j) (chainLen tr j)
        (fun i => clauseAt tr Φ (citeNat tr j i)) (unitLit tr j) (unitPos tr j) := by
  intro j hj1 hj2
  have hp := goldilocks_gt
  obtain ⟨k, hk, hk1, hk2⟩ := owner_exists hv hj1 hj2
  obtain ⟨-, ⟨hH1, hH⟩, -⟩ := hv.heightBound k hk
  obtain ⟨K, hK, hKH, hcl, -, hcopies⟩ := hint_line_structure hv hk hk1 hk2
  have hlits : ∀ i s P, 1 ≤ i → i ≤ chainLen tr j → HintCopy tr k j i s P →
      copyLits tr j i = (List.range P).map fun q => (tr.seg k).hint.lit (s + q) := by
    intro i s P _ hi hc
    rw [copyLits, ite_eq_left hi, hintCopyLits, hc.rows, List.map_map]; rfl
  refine ⟨?_, ?_, ?_⟩
  · -- `unit_mem`
    intro i hi1 hi2
    show (clauseAt tr Φ (citeNat tr j i))[unitPos tr j i]? = some (unitLit tr j i)
    obtain ⟨s, P, hc⟩ := hcopies i hi1 (by omega)
    obtain ⟨qu, hqu, huu, hother⟩ := hc.unit
    obtain ⟨hpos, hlit⟩ := unit_index hc hqu huu hother
    rw [clause_eq_copy hv hj1 hj2 hi1 (by omega), hlits i s P hi1 hi2 hc, hpos, hlit,
      List.getElem?_map, List.getElem?_range hqu, Option.map_some]
  · -- `others`
    intro i hi1 hi2 q ℓ hq hget
    obtain ⟨s, P, hc⟩ := hcopies i hi1 (by omega)
    obtain ⟨qu, hqu, huu, hother⟩ := hc.unit
    obtain ⟨hpos, -⟩ := unit_index hc hqu huu hother
    rw [clause_eq_copy hv hj1 hj2 hi1 (by omega), hlits i s P hi1 hi2 hc, List.getElem?_map]
      at hget
    have hqP : q < P := by
      by_contra h
      rw [List.getElem?_eq_none (by rw [List.length_range]; omega)] at hget
      exact absurd hget (by simp)
    rw [List.getElem?_range hqP] at hget
    have hℓ : (tr.seg k).hint.lit (s + q) = ℓ := Option.some.inj hget
    have hunit0 := hother q hqP (by rw [← hpos]; exact hq)
    have hfit := hc.fits
    have hprov := mem_provider hv hk (Or.inl ⟨s + q, by omega, hunit0, rfl⟩)
    rw [hc.line q hqP, hℓ] at hprov
    rcases mem_base hv hj1 hj2 hprov with h | ⟨t, ht1, ht2, ht3, hsu, hneg⟩
    · exact Or.inl h
    · refine Or.inr ⟨t, ht1, ?_, hneg⟩
      obtain ⟨v, hvr, hvx⟩ := rng_provider hv hk (Or.inl ⟨s + q, by omega, hc.real q hqP, rfl⟩)
      rw [hc.hidx q hqP, hsu] at hvx
      exact lt_of_ord (by omega) ht3 hvr hvx
  · -- `conflict`
    intro ℓ hmem
    obtain ⟨s, P, hc⟩ := conflict_line_structure hv hk hk1 hk2
    rw [clause_eq_copy hv hj1 hj2 (by omega) le_rfl, copyLits, ite_eq_right (by omega), conflictLits,
      hc.rows, List.map_map, List.mem_map] at hmem
    obtain ⟨q, hq, hℓ⟩ := hmem
    have hqP := List.mem_range.mp hq
    have hfit := hc.fits
    have hprov := mem_provider hv hk (Or.inr ⟨s + q, by omega, hc.real q hqP, rfl⟩)
    have hℓ' : (tr.seg k).conflict.lit (s + q) = ℓ := hℓ
    rw [hc.line q hqP, hℓ'] at hprov
    rcases mem_base hv hj1 hj2 hprov with h | ⟨t, ht1, ht2, -, -, hneg⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht1, by omega, hneg⟩

end Soundness.V4.Analysis
