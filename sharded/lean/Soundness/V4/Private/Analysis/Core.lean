import Soundness.V4.Private.Analysis.CopyGood
import Soundness.Analysis.LiteralSemantics

/-!
# A conflict copy of a line forces a σ-true clause literal on that line

Fix `σ` and a line `j < 2^40` whose earlier ids are all `CopyGood`, and suppose no real
`T_derived` row of id `j` is σ-true (`hB`).  Then:

* `hint_false`, by strong induction on the unit index: every real unit row of `T_hint` on
  line `j` provides on MEM a σ-false element (its negated literal).  Its copy cites `c < j`
  (the R_gap limbs, `lt_of_gap40`), so by `CopyGood c` some row of the copy is σ-true; every
  other row of the copy is a non-unit row (one unit row per copy, H4), whose MEM lookup
  `(j, s_u, lit, 1)` is answered by a σ-false clause literal of `j` or by the negated unit of
  a strictly earlier unit index (R_ord, `lt_of_ord`) — σ-false by induction.  So the σ-true
  row is the unit row itself.  No hint block is assumed to exist or to be complete.
* `core`: a real `T_conflict` row on line `j` contradicts this: its copy also cites `c < j`
  (the two RANGE limbs on its closing row), has a σ-true row, and that row's MEM lookup is
  answered by a σ-false element.
-/

namespace Soundness.V4.Private.Analysis

open Soundness.Model (F goldilocks Formula SatLit)
open Soundness.V4.Model
open Soundness.V4.Private
open Soundness.V4.Analysis (lt_of_ord)
open Soundness.Analysis (not_satLit_neg_of_satLit)

variable {m n : ℕ} {Φ : Formula} {tr : PrivTrace}

/-- **Every unit of line `j` is σ-true** (its MEM provide `-lit` is σ-false). -/
theorem hint_false (hv : ValidPrivTrace m n Φ tr) {σ : ℕ → Bool} {j : ℕ} (hj : j ≤ 2 ^ 40)
    (hA : ∀ c, c < j → CopyGood m σ tr c)
    (hB : ∀ k, k < tr.numSegs → ∀ i, i < (tr.seg k).derived.height →
      (tr.seg k).derived.isReal i = 1 → (tr.seg k).derived.id i = (j : F) →
      ¬ SatLit m σ ((tr.seg k).derived.lit i)) :
    ∀ a : ℕ, ∀ k, k < tr.numSegs → ∀ r, r < (tr.seg k).hint.height →
      (tr.seg k).hint.isReal r = 1 → (tr.seg k).hint.isUnit r = 1 →
      (tr.seg k).hint.line r = (j : F) → (tr.seg k).hint.hidx r = (a : F) → a ≤ 2 ^ 32 →
      ¬ SatLit m σ (-(tr.seg k).hint.lit r) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro k hk r hr hre hu hline hidx ha
  obtain ⟨-, ⟨hH1, hH⟩, -⟩ := hv.heightBound k hk
  obtain ⟨u, v, hur, hrv, hvN, hrows, huniq⟩ := hint_copy (seg_hintOKp hv hk) hH1 hr hre
  have hcp : ∀ q, q ≤ v - u → CopyProv tr ((tr.seg k).hint.h u, ((q + 1 : ℕ) : F),
      (tr.seg k).hint.lit (u + q), (tr.seg k).hint.last (u + q)) := by
    intro q hq
    obtain ⟨h1, h2, -, h4, -, -⟩ := hrows q (by omega)
    exact copy_provider hv hk (Or.inl ⟨u + q, by omega, h1, by rw [h2, h4]⟩)
  obtain ⟨c, hc40, hcu⟩ := copyProv_id hv (q := 0) (by norm_num) (hcp 0 (Nat.zero_le _))
  -- the id gap of the unit row
  obtain ⟨b, hb, hbr⟩ := rng_provider hv hk (Or.inl ⟨r, hr, hre, rfl⟩)
  obtain ⟨a', ha', har⟩ := rng_provider hv hk
    (Or.inr (Or.inl ⟨r, hr, by rw [hu, hre, one_mul], rfl⟩))
  have hhr : (tr.seg k).hint.h r = (tr.seg k).hint.h u := by
    have := (hrows (r - u) (by omega)).2.2.2.1
    rwa [show u + (r - u) = r by omega] at this
  rw [hbr, hline, hhr, hcu] at har
  have hcj := lt_of_gap40 hj hc40 ha' hb har
  -- the copy has a σ-true row
  obtain ⟨q, hq, hsat⟩ := hA c hcj (v - u) (fun q => (tr.seg k).hint.lit (u + q))
    (fun q => (tr.seg k).hint.last (u + q)) (by omega) (fun q hq => by rw [← hcu]; exact hcp q hq)
    (by rw [(hrows (v - u) (by omega)).2.2.1]; simp)
  by_cases hqr : u + q = r
  · rw [hqr] at hsat
    exact not_satLit_neg_of_satLit hv.varBound hsat
  · exfalso
    obtain ⟨h1, -, -, -, hl, hx⟩ := hrows q (by omega)
    have hu0 : (tr.seg k).hint.isUnit (u + q) = 0 := by
      rcases Soundness.V4.Analysis.bit_of_bool
        ((seg_hintOKp hv hk).bool_isUnit (u + q) (by omega)) with h | h
      · exact h
      · rcases Nat.lt_or_gt_of_ne hqr with h' | h'
        · exact (huniq (u + q) r (by omega) h' hrv h hu).elim
        · exact (huniq r (u + q) hur h' (by omega) hu h).elim
    rcases mem_real hv (j := (j : F)) (s := (tr.seg k).hint.sU (u + q))
        (x := (tr.seg k).hint.lit (u + q)) hk
        (Or.inl ⟨u + q, by omega, hu0, h1, hl.trans hline, rfl, rfl⟩) with
      ⟨k', hk', i, hi, hre', hid', hlit'⟩ | ⟨k', hk', i, hi, hre', hu', hl', hx', hneg⟩
    · exact hB k' hk' i hi hre' hid' (by rw [hlit']; exact hsat)
    · obtain ⟨-, ⟨hH1', hH'⟩, -⟩ := hv.heightBound k' hk'
      obtain ⟨a'', ha'', hai⟩ := hint_hidx (seg_hintOKp hv hk') i hi
      obtain ⟨b'', hb'', hbq⟩ := rng_provider hv hk (Or.inl ⟨u + q, by omega, h1, rfl⟩)
      rw [hx, hidx, ← hx', hai] at hbq
      have hlt := lt_of_ord ha (by omega) hb'' hbq
      exact ih a'' hlt k' hk' i hi hre' hu' hl' hai (by omega) (by rw [hneg]; exact hsat)

/-- **A real conflict line has a σ-true clause literal.** -/
theorem core (hv : ValidPrivTrace m n Φ tr) {σ : ℕ → Bool} {j : ℕ} (hj : j ≤ 2 ^ 40)
    (hA : ∀ c, c < j → CopyGood m σ tr c) {k r0 : ℕ} (hk : k < tr.numSegs)
    (hr0 : r0 < (tr.seg k).conflict.height) (hre0 : (tr.seg k).conflict.isReal r0 = 1)
    (hline0 : (tr.seg k).conflict.line r0 = (j : F)) :
    ∃ k', k' < tr.numSegs ∧ ∃ i, i < (tr.seg k').derived.height ∧
      (tr.seg k').derived.isReal i = 1 ∧ (tr.seg k').derived.id i = (j : F) ∧
      SatLit m σ ((tr.seg k').derived.lit i) := by
  by_contra hneg
  have hB : ∀ k, k < tr.numSegs → ∀ i, i < (tr.seg k).derived.height →
      (tr.seg k).derived.isReal i = 1 → (tr.seg k).derived.id i = (j : F) →
      ¬ SatLit m σ ((tr.seg k).derived.lit i) :=
    fun k hk i hi hre hid hs => hneg ⟨k, hk, i, hi, hre, hid, hs⟩
  obtain ⟨-, -, ⟨hC1, hC⟩⟩ := hv.heightBound k hk
  obtain ⟨u, v, hur, hrv, hvN, hrows⟩ := conflict_copy (seg_conflictOKp hv hk) hC1 hr0 hre0
  have hcp : ∀ q, q ≤ v - u → CopyProv tr ((tr.seg k).conflict.h u, ((q + 1 : ℕ) : F),
      (tr.seg k).conflict.lit (u + q), (tr.seg k).conflict.last (u + q)) := by
    intro q hq
    obtain ⟨h1, h2, -, h4, -⟩ := hrows q (by omega)
    exact copy_provider hv hk (Or.inr ⟨u + q, by omega, h1, by rw [h2, h4]⟩)
  obtain ⟨c, hc40, hcu⟩ := copyProv_id hv (q := 0) (by norm_num) (hcp 0 (Nat.zero_le _))
  -- the id gap, on the closing row
  obtain ⟨-, -, hlv, hhv, hlinev⟩ := hrows (v - u) (by omega)
  rw [show u + (v - u) = v by omega] at hlv hhv hlinev
  rw [ite_eq_left rfl] at hlv
  obtain ⟨b, hb, hbv⟩ := rng_provider hv hk (Or.inr (Or.inr (Or.inl ⟨v, hvN, hlv, rfl⟩)))
  obtain ⟨a', ha', hav⟩ := rng_provider hv hk
    (Or.inr (Or.inr (Or.inr ⟨v, hvN, hlv, rfl⟩)))
  rw [hbv, hlinev, hline0, hhv, hcu] at hav
  have hcj := lt_of_gap40 hj hc40 ha' hb hav
  obtain ⟨q, hq, hsat⟩ := hA c hcj (v - u) (fun q => (tr.seg k).conflict.lit (u + q))
    (fun q => (tr.seg k).conflict.last (u + q)) (by omega)
    (fun q hq => by rw [← hcu]; exact hcp q hq)
    (by rw [show u + (v - u) = v by omega]; exact hlv)
  obtain ⟨h1, -, -, -, hl⟩ := hrows q (by omega)
  rcases mem_real hv (j := (j : F)) (s := (tr.seg k).conflict.sU (u + q))
      (x := (tr.seg k).conflict.lit (u + q)) hk
      (Or.inr ⟨u + q, by omega, h1, hl.trans hline0, rfl, rfl⟩) with
    ⟨k', hk', i, hi, hre', hid', hlit'⟩ | ⟨k', hk', i, hi, hre', hu', hl', hx', hneg'⟩
  · exact hB k' hk' i hi hre' hid' (by rw [hlit']; exact hsat)
  · obtain ⟨-, ⟨hH1', hH'⟩, -⟩ := hv.heightBound k' hk'
    obtain ⟨a'', ha'', hai⟩ := hint_hidx (seg_hintOKp hv hk') i hi
    exact hint_false hv hj hA hB a'' k' hk' i hi hre' hu' hl' hai (by omega)
      (by rw [hneg']; exact hsat)

end Soundness.V4.Private.Analysis
