import Soundness.V4.Analysis.DerivedClause
import Soundness.V4.Analysis.BusProvider

/-!
# What a COPY provider says

Every tuple that some row provides on COPY with a non-zero `use` — and that is consumed at a
non-zero position, as every consumer's is — is the tuple of a genuine clause position:
`(c, q + 1, D_c[q], [q + 1 = |D_c|])` for an id `c < n + L` and a position `q < |D_c|`, where
`D_c = clauseAt tr Φ c`.

* A `T_input` row below the encoded region is clause `c < n` at position `q`
  (`EncodesFormula`); a row above it sits at position `0`, which the hypothesis rules out.
  (`T_input` has no `is_real` column; spec v4.1 §2.)
* A real `T_derived` row is position `q` of the block of its id `d` (`derivedClause_block`),
  and `n ≤ d < n + L`: `d ≥ shardStart k ≥ n`, and `d ≤ idEnds k - is_final` is below the
  terminal line — in the last shard because `is_final = 1` (D7), in the others because they
  end before the last shard starts.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F Formula goldilocks)
open Soundness.V4.Model

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- `getD` below the length is indexing. -/
theorem getD_eq_get {α : Type} (l : List α) (i : ℕ) (h : i < l.length) (d : α) :
    l.getD i d = l[i] := (List.getElem_eq_getD d).symm

/-- Rows below the encoded region of `T_input` are clause positions. -/
theorem input_row_decomp {off : ℕ → ℕ} (hoff0 : off 0 = 0)
    (hoff : ∀ c, c < Φ.length → off (c + 1) = off c + (Φ.getD c []).length) :
    ∀ c, c ≤ Φ.length → ∀ i, i < off c →
      ∃ c' q, c' < c ∧ q < (Φ.getD c' []).length ∧ i = off c' + q := by
  intro c
  induction c with
  | zero => intro _ i hi; omega
  | succ c ih =>
      intro hc i hi
      rw [hoff c (by omega)] at hi
      rcases Nat.lt_or_ge i (off c) with h | h
      · obtain ⟨c', q, h1, h2, h3⟩ := ih (by omega) i h
        exact ⟨c', q, by omega, h2, h3⟩
      · exact ⟨c, i - off c, by omega, by omega, by omega⟩

/-- The tuple of a clause position. -/
def ClauseTuple (tr : ShardedTrace) (Φ : Formula) (n L : ℕ) (t : F × F × F × F) : Prop :=
  ∃ c : ℕ, c < n + L ∧ (clauseAt tr Φ c).length ≤ goldilocks - 1 ∧ t.1 = (c : F) ∧
    ∃ q, q < (clauseAt tr Φ c).length ∧ t.2.1 = ((q + 1 : ℕ) : F) ∧
      t.2.2.1 = (clauseAt tr Φ c).getD q 0 ∧
      t.2.2.2 = if q + 1 = (clauseAt tr Φ c).length then 1 else 0

/-- **A COPY-provided tuple at a non-zero position is a clause position.** -/
theorem clauseTuple_of_provided (hv : ValidShardedTrace m n L Φ tr) {t : F × F × F × F}
    (hpos : t.2.1 ≠ 0)
    (hprov : (∃ k, k < tr.numSegs ∧ ∃ T, (tr.seg k).input = some T ∧
      ∃ i, i < T.height ∧ (T.id i, T.pos i, T.lit i, T.isLast i) = t ∧ T.use i ≠ 0) ∨
    (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).derived.height ∧
      (tr.seg k).derived.isReal i = 1 ∧
      ((tr.seg k).derived.id i, (tr.seg k).derived.pos i, (tr.seg k).derived.lit i,
        (tr.seg k).derived.isLast i) = t)) :
    ClauseTuple tr Φ n L t := by
  have hp := goldilocks_gt
  rcases hprov with ⟨k, hk, T, hT, i, hi, rfl, -⟩ | ⟨k, hk, i, hi, hreal, rfl⟩
  · -- a `T_input` row
    obtain ⟨off, hoff0, hoff, hfit, hpad, henc⟩ := hv.encodes k hk T hT
    rcases Nat.lt_or_ge i (off Φ.length) with h | h
    · obtain ⟨c, q, hc, hq, rfl⟩ := input_row_decomp hoff0 hoff Φ.length le_rfl i h
      obtain ⟨h1, h2, h3, h4⟩ := henc c hc q hq
      have hcn : c < n := by rw [← hv.clauseCount]; exact hc
      have hca : clauseAt tr Φ c = Φ.getD c [] := by rw [clauseAt, ite_eq_left hc]
      have hlen : (Φ.getD c []).length < goldilocks := hv.formulaBound _ (by
        rw [getD_eq_get _ _ hc]; exact List.getElem_mem hc)
      refine ⟨c, by omega, by rw [hca]; omega, h1, q, by rw [hca]; exact hq, h2, ?_, ?_⟩
      · rw [h3, hca]
      · rw [h4, hca]
    · exact absurd (hpad i h hi) hpos
  · -- a real `T_derived` row
    obtain ⟨d, hd, h1, h2⟩ := derived_real_id hv hk hi hreal
    obtain ⟨s, P, hs, hsP, hPN, hcl, hrows⟩ := derivedClause_block hv hk hi hreal hd
    obtain ⟨⟨hD1, hD⟩, -, -⟩ := hv.heightBound k hk
    have hnd : n ≤ d := le_trans (n_le_start hv k hk) h1
    have hdL : d < n + L := by
      unfold finalNat at h2
      split_ifs at h2 with hlast
      · have := hv.idEnds_last
        rw [show k = tr.numSegs - 1 by omega] at h2; omega
      · have := end_lt_start hv (tr.numSegs - 1) (show k < tr.numSegs - 1 by omega)
          (by omega)
        have := hv.idEnds_ge (tr.numSegs - 1) (by omega)
        have := hv.idEnds_last
        omega
    have hca : clauseAt tr Φ d = derivedClause tr d := by
      rw [clauseAt, ite_eq_right (by rw [hv.clauseCount]; omega)]
    obtain ⟨q, rfl⟩ : ∃ q, i = s + q := ⟨i - s, by omega⟩
    obtain ⟨hpq, hlq⟩ := hrows q (by omega)
    refine ⟨d, hdL, ?_, hd, q, ?_, hpq, ?_, ?_⟩
    · rw [hca, hcl, List.length_map, List.length_range]; omega
    · rw [hca, hcl, List.length_map, List.length_range]; omega
    · rw [hca, hcl, getD_eq_get _ _ (by rw [List.length_map, List.length_range]; omega),
        List.getElem_map, List.getElem_range]
    · rw [hlq, hca, hcl, List.length_map, List.length_range]

end Soundness.V4.Analysis
