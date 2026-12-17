import Soundness.V4.Analysis.SegmentShape

/-!
# A derived clause is one block of its owner shard

`derivedClause tr d` filters the real rows carrying id `d` across all shards.  For a real row
of shard `k` with that id, the selection lives in shard `k` (`derived_id_owner`) and is the
block of that row (`derived_block`), so the clause is the literal column read along a block
`[s, s + P)`, whose rows carry `pos = q + 1` and `is_last = [q + 1 = P]`.  This is the
provider-side description that COPY's replica argument matches copies against.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F Formula goldilocks)
open Soundness.V4.Model

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- **The derived clause of a real row's id.** -/
theorem derivedClause_block (hv : ValidShardedTrace m n L Φ tr) {k r0 d : ℕ}
    (hk : k < tr.numSegs) (hr0 : r0 < (tr.seg k).derived.height)
    (hreal : (tr.seg k).derived.isReal r0 = 1) (hid : (tr.seg k).derived.id r0 = (d : F)) :
    ∃ s P, s ≤ r0 ∧ r0 < s + P ∧ s + P ≤ (tr.seg k).derived.height ∧
      derivedClause tr d = (List.range P).map (fun q => (tr.seg k).derived.lit (s + q)) ∧
      ∀ q, q < P → (tr.seg k).derived.pos (s + q) = ((q + 1 : ℕ) : F) ∧
        (tr.seg k).derived.isLast (s + q) = if q + 1 = P then 1 else 0 := by
  obtain ⟨⟨hD1, hD⟩, -, -⟩ := hv.heightBound k hk
  have hok := seg_derivedOK hv hk
  obtain ⟨R, hR1, hRN, hre, hramp, hlast, hend⟩ := derived_shape (finalNat_le _ _) hok hD1 hD
    (hv.idEnds_ge k hk) (hv.idEnds_lt k hk)
  have hr0R := (hre r0 hr0).1.1 hreal
  obtain ⟨s, t, hs, ht, htR, hiff, hpos, hlst⟩ := derived_block hok hD1 hD (hv.idEnds_ge k hk)
    (hv.idEnds_lt k hk) hR1 hRN hre hramp hlast hr0R
  obtain ⟨d', hd', h1, h2⟩ := derived_real_id hv hk hr0 hreal
  have hb := hv.idEnds_lt k hk
  -- the selection lives in shard `k`
  have hsel := filter_allRows_single (tr := tr) (height := fun s => s.derived.height)
    (p := fun x => decide ((tr.seg x.1).derived.isReal x.2 = 1 ∧
      (tr.seg x.1).derived.id x.2 = (d : F))) hk (fun k' hk' hne r hr => by
        simp only [decide_eq_false_iff_not, not_and]
        intro hre hi
        rw [← hid, hd'] at hi
        exact hne (derived_id_owner hv hk h1 (by omega) hk' hr hre hi))
  have hloc : ((List.range (tr.seg k).derived.height).filter fun r =>
      decide ((tr.seg k).derived.isReal r = 1 ∧ (tr.seg k).derived.id r = (d : F))) =
      List.range' s (t - s + 1) :=
    filter_range_block (by omega) (by omega) fun r hr => by
      rw [decide_eq_true_iff, ← hid]; exact hiff r hr
  refine ⟨s, t - s + 1, hs, by omega, by omega, ?_, fun q hq => ⟨hpos q (by omega), ?_⟩⟩
  · rw [derivedClause, derivedRows, hsel, hloc, List.map_map, List.range'_eq_map_range,
      List.map_map]
    rfl
  · rw [hlst q (by omega)]
    by_cases h : q = t - s
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

end Soundness.V4.Analysis
