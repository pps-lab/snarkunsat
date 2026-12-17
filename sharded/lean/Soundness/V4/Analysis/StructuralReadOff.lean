import Soundness.V4.Analysis.CopyReplica
import Soundness.V4.Analysis.HintCopies
import Soundness.Analysis.StepCountHits

/-!
# The three structural fields of `LRUPValid`, across shards

* `terminal_readOff` — D7 with `is_final = 1` in the last shard stops its real `T_derived`
  region at `idEnds - 1 = n + L - 1`, and every other shard ends before the last one starts,
  so no real row of any shard carries the terminal id: `C_{n+L} = ⊥`.
* `nonempty_readOff` — a line `j < n + L` lies in its owner shard's derived range
  `[shardStart, idEnds - is_final]` (for the last shard because `j < n + L = idEnds`), the
  D1 ramp passes through it on a real row, and that row's block is a non-empty clause.
* `chainPos_readOff` — every line has `k_j ≥ 1` hint copies (`hint_line_structure`).
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F Formula goldilocks)
open Soundness.Analysis (stepCount stepCount_hits)
open Soundness.V4.Model

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- A real derived row's id is below the terminal line. -/
theorem derived_id_lt (hv : ValidShardedTrace m n L Φ tr) {k d : ℕ} (hk : k < tr.numSegs)
    (h2 : d + finalNat tr.numSegs k ≤ tr.idEnds k) : d < n + L := by
  unfold finalNat at h2
  split_ifs at h2 with hlast
  · have := hv.idEnds_last
    rw [show k = tr.numSegs - 1 by omega] at h2; omega
  · have := end_lt_start hv (tr.numSegs - 1) (show k < tr.numSegs - 1 by omega) (by omega)
    have := hv.idEnds_ge (tr.numSegs - 1) (by omega)
    have := hv.idEnds_last
    omega

/-- **D7 / `is_final`.**  The terminal line owns no clause literals in any shard. -/
theorem terminal_readOff (hv : ValidShardedTrace m n L Φ tr) :
    derivedClause tr (n + L) = [] := by
  have hnL := nL_lt hv
  rw [derivedClause, derivedRows, filter_allRows_nil, List.map_nil]
  intro k hk r hr
  simp only [decide_eq_false_iff_not, not_and]
  intro hreal hid
  obtain ⟨d, hd, h1, h2⟩ := derived_real_id hv hk hr hreal
  have hlt := derived_id_lt hv hk h2
  rw [hd] at hid
  have := id_cast_inj (by omega) hnL hid
  omega

/-- **The D1 ramp is onto.**  Every non-terminal line derives a non-empty clause. -/
theorem nonempty_readOff (hv : ValidShardedTrace m n L Φ tr) :
    ∀ j, n ≤ j → j < n + L → derivedClause tr j ≠ [] := by
  intro j hj1 hj2
  obtain ⟨k, hk, hk1, hk2⟩ := owner_exists hv hj1 (by omega)
  obtain ⟨⟨hD1, hD⟩, -, -⟩ := hv.heightBound k hk
  obtain ⟨R, hR1, hRN, hre, hramp, -, hend⟩ := derived_shape (finalNat_le _ _)
    (seg_derivedOK hv hk) hD1 hD (hv.idEnds_ge k hk) (hv.idEnds_lt k hk)
  -- `j` is in the shard's derived range
  have hjf : j + finalNat tr.numSegs k ≤ tr.idEnds k := by
    unfold finalNat; split_ifs with hl
    · have := hv.idEnds_last; rw [show k = tr.numSegs - 1 by omega]; omega
    · omega
  set a := shardStart n tr.idEnds k
  obtain ⟨r0, hr0, hsc0⟩ : ∃ r0, r0 < R ∧ stepCount (tr.seg k).derived.isLast r0 = j - a := by
    rcases Nat.lt_or_ge (j - a) (stepCount (tr.seg k).derived.isLast (R - 1)) with h | h
    · obtain ⟨r, hr, hrc, -⟩ := stepCount_hits _ _ _ h
      exact ⟨r, by omega, hrc⟩
    · exact ⟨R - 1, by omega, by omega⟩
  have hid : (tr.seg k).derived.id r0 = (j : F) := by
    rw [(hramp r0 (by omega)).1, hsc0, show a + (j - a) = j by omega]
  obtain ⟨s, P, hs, hsP, -, hcl, -⟩ :=
    derivedClause_block hv hk (by omega) ((hre r0 (by omega)).1.2 hr0) hid
  rw [hcl]
  intro h
  rw [List.map_eq_nil_iff, List.range_eq_nil] at h
  omega

/-- **H8 / H9.**  Every line has at least one hint copy. -/
theorem chainPos_readOff (hv : ValidShardedTrace m n L Φ tr) :
    ∀ j, n ≤ j → j ≤ n + L → 1 ≤ chainLen tr j := by
  intro j hj1 hj2
  obtain ⟨k, hk, hk1, hk2⟩ := owner_exists hv hj1 hj2
  obtain ⟨K, hK, -, hcl, -⟩ := hint_line_structure hv hk hk1 hk2
  rw [hcl]; exact hK

end Soundness.V4.Analysis
