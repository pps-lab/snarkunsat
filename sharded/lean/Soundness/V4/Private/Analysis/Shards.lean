import Soundness.V4.Private.Analysis.Bus
import Soundness.V4.Private.Analysis.Hint

/-!
# Each shard's tables under the derived publics, and the end binding

`seg_*OKp` cast the publics back to `starts k`.  `derived_off` places every `T_derived` row
of shard `k` (real or padding) in the shard's id range.

`end_binding` is the private replacement of D7/C8: shard `k`'s first `T_conflict` padding row
(line `e_c + 1`) looks up a MEM tuple with `is_real = 0`, answered only by a `T_derived`
padding row with `id + is_final = e_c + 1`; that row's shard is `k` (ranges are disjoint, and
`id + 1 ≤ starts + step` in the final shard), and its id is at least `e_d + 1`.  So
`e_d + is_final ≤ e_c`.
-/

namespace Soundness.V4.Private.Analysis

open Soundness.Model (F goldilocks Formula)
open Soundness.V4.Model
open Soundness.V4.Private

variable {m n : ℕ} {Φ : Formula} {tr : PrivTrace}

theorem seg_derivedOKp (hv : ValidPrivTrace m n Φ tr) {k : ℕ} (hk : k < tr.numSegs) :
    DerivedOKp (tr.seg k).derived (tr.starts k : F) := by
  have h := hv.derivedOK k hk; rwa [hv.pub_idStart k hk] at h

theorem seg_hintOKp (hv : ValidPrivTrace m n Φ tr) {k : ℕ} (hk : k < tr.numSegs) :
    HintOKp (tr.seg k).hint (tr.starts k : F) := by
  have h := hv.hintOK k hk; rwa [hv.pub_idStart k hk] at h

theorem seg_conflictOKp (hv : ValidPrivTrace m n Φ tr) {k : ℕ} (hk : k < tr.numSegs) :
    ConflictOKp (tr.seg k).conflict (tr.starts k : F) := by
  have h := hv.conflictOK k hk; rwa [hv.pub_idStart k hk] at h

/-- Every `T_derived` row of shard `k` carries an id of the shard's range. -/
theorem derived_off (hv : ValidPrivTrace m n Φ tr) {k i : ℕ} (hk : k < tr.numSegs)
    (hi : i < (tr.seg k).derived.height) :
    ∃ d, d < step (tr.seg k) ∧ (tr.seg k).derived.id i = ((tr.starts k + d : ℕ) : F) := by
  obtain ⟨⟨hD1, -⟩, -, -⟩ := hv.heightBound k hk
  obtain ⟨R, -, -, -, hid, -⟩ := derived_shape (seg_derivedOKp hv hk) hD1
  have := derived_le_step (tr.seg k)
  exact ⟨_, by have := (hid i hi).2; omega, (hid i hi).1⟩

/-- A real `T_derived` row whose id is `starts k + d` (in range) lives in shard `k`. -/
theorem derived_shard (hv : ValidPrivTrace m n Φ tr) {k k' i d : ℕ} (hk : k < tr.numSegs)
    (hd : d < step (tr.seg k)) (hk' : k' < tr.numSegs) (hi : i < (tr.seg k').derived.height)
    (hid : (tr.seg k').derived.id i = ((tr.starts k + d : ℕ) : F)) : k' = k := by
  obtain ⟨d', hd', hid'⟩ := derived_off hv hk' hi
  rw [hid'] at hid
  exact (shard_of_cast hv hk' hk hd' hd hid).1

/-- **The end binding.** -/
theorem end_binding (hv : ValidPrivTrace m n Φ tr) {k : ℕ} (hk : k < tr.numSegs) :
    ∃ ed ec : ℕ,
      (∀ i, i < (tr.seg k).derived.height → (tr.seg k).derived.isReal i = 1 →
        ∃ d, d ≤ ed ∧ (tr.seg k).derived.id i = ((tr.starts k + d : ℕ) : F)) ∧
      ec < step (tr.seg k) ∧
      (∀ d, d ≤ ec → ∃ r, r < (tr.seg k).conflict.height ∧ (tr.seg k).conflict.isReal r = 1 ∧
        (tr.seg k).conflict.line r = ((tr.starts k + d : ℕ) : F)) ∧
      ed + finalNat tr.numSegs k ≤ ec := by
  obtain ⟨-, -, ⟨hC1, -⟩⟩ := hv.heightBound k hk
  obtain ⟨ec, R, hR, hRe, hlineR, hecR, hcov⟩ := conflict_ends (seg_conflictOKp hv hk) hC1
  obtain ⟨k', hk', i, hi, hre', hid'⟩ := mem_pad hv hk hR hRe
  obtain ⟨⟨hD1', -⟩, -, -⟩ := hv.heightBound k' hk'
  obtain ⟨ed, hreal, hpad⟩ := derived_ends (seg_derivedOKp hv hk') hD1'
  obtain ⟨d, hd1, hd2, hdid⟩ := hpad i hi hre'
  rw [hdid, seg_isFinal hv hk', hlineR, ← Nat.cast_add] at hid'
  have hst := conflict_le_step (tr.seg k)
  have hst' := derived_le_step (tr.seg k')
  have hr := range_le hv hk
  have hr' := range_le hv hk'
  have hf := finalNat_le tr.numSegs k'
  have heq := cast_inj40 (by omega) (by omega) hid'
  have hkk : k' = k := by
    rcases Nat.lt_trichotomy k' k with h | h | h
    · have := starts_mono hv k h hk
      have hf0 : finalNat tr.numSegs k' = 0 := by
        unfold finalNat; rw [ite_eq_right (by omega)]
      omega
    · exact h
    · have := starts_mono hv k' h hk'
      omega
  subst hkk
  refine ⟨ed, ec, fun i hi hr => ?_, by omega, hcov, by omega⟩
  obtain ⟨d, h1, -, h3⟩ := hreal i hi hr
  exact ⟨d, h1, h3⟩

end Soundness.V4.Private.Analysis
