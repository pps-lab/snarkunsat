import Soundness.V4.Analysis.HintShape
import Soundness.Analysis.FilterRangeLength

/-!
# The copies of one line of `T_hint` are labelled `1 … k_j`

Inside one shard: the real rows of a line form a block `[u, w]` under the key `#Δ`
(`block_of_key`); along it `hidx` starts at `1` (row-0 anchor, or H8's reset after the
previous line's `Δ = 1`), steps by one exactly after each copy-final row (H1, H8), and the
block's last row closes a copy (`Δ = 1` there by H8's first conjunct, or it is the real
region's last row).  Hence, writing `K` for the `hidx` of that last row:

* every real row of the line has `hidx ∈ [1, K]`, and every value in `[1, K]` occurs;
* the number of copy-closing real rows of the line — `chainLen` — is `K`.

The counting runs over the chain step `Δ := line[i+1] - line[i]`.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F goldilocks)
open Soundness.Analysis (stepCount stepCount_succ filterRange_length_succ)
open Soundness.V4.Model

variable {T : HintTable} {a b : ℕ}

/-- **The line block of `T_hint`.** -/
theorem hint_line_block (hok : HintOK T (a : F) (b : F))
    (hN : T.height ≤ 2 ^ 32) (hab : a ≤ b) (hb : b < 2 ^ 29)
    {R : ℕ} (hRN : R ≤ T.height)
    (hre : ∀ i, i < T.height → ((T.isReal i = 1 ↔ i < R) ∧ (R ≤ i → T.isReal i = 0)))
    (hramp : ∀ i, i < T.height → T.line i = ((a + stepCount (hintDelta T) i : ℕ) : F) ∧
        stepCount (hintDelta T) i ≤ i)
    (hlast : T.last (R - 1) = 1) {r0 : ℕ} (hr0 : r0 < R) :
    ∃ u w, u ≤ r0 ∧ r0 ≤ w ∧ w < R ∧
      (∀ r, r < T.height → ((T.isReal r = 1 ∧ T.line r = T.line r0) ↔ u ≤ r ∧ r ≤ w)) ∧
      ((T.hidx w).val = ((List.range T.height).filter fun r =>
        decide (T.isReal r = 1 ∧ T.line r = T.line r0 ∧ T.last r = 1)).length) ∧
      (∀ r, u ≤ r → r ≤ w → 1 ≤ (T.hidx r).val ∧ (T.hidx r).val ≤ (T.hidx w).val) ∧
      (∀ i, 1 ≤ i → i ≤ (T.hidx w).val → ∃ r, u ≤ r ∧ r ≤ w ∧ (T.hidx r).val = i) := by
  have hp := goldilocks_gt
  have hΔ := hint_delta_bit hok hN
  have hhidx := hint_hidx hok hN
  obtain ⟨u, w, hu, hw, hwR, hiff, hwc, hzero, huc⟩ :=
    block_of_key (e := hintDelta T) (κ := stepCount (hintDelta T))
      (fun i hi => (hΔ i (by omega)).1)
      (fun i _ h => by rw [stepCount_succ, ite_eq_right (by rw [h]; exact zero_ne_one)]; rfl)
      (fun i _ h => by rw [stepCount_succ, ite_eq_left h]; omega) hr0
  -- the selection by line is the block
  have hsel : ∀ r, r < T.height → ((T.isReal r = 1 ∧ T.line r = T.line r0) ↔
      u ≤ r ∧ r ≤ w) := by
    intro r hr
    obtain ⟨hc, hle⟩ := hramp r hr
    obtain ⟨hc0, hle0⟩ := hramp r0 (by omega)
    constructor
    · rintro ⟨hreal, hl⟩
      have hrR := (hre r hr).1.1 hreal
      rw [hc, hc0] at hl
      exact (hiff r hrR).1 (by have := natCast_inj (by omega) (by omega) hl; omega)
    · rintro ⟨h1, h2⟩
      have hrR : r < R := by omega
      refine ⟨(hre r hr).1.2 hrR, ?_⟩
      rw [hc, hc0, (hiff r hrR).2 ⟨h1, h2⟩]
  -- the last row of the line closes a copy
  have hlw : T.last w = 1 := by
    rcases Nat.lt_or_ge (w + 1) R with h | h
    · exact (hΔ w (by omega)).2 (by rw [hwc h]; exact one_ne_zero)
    · rw [show w = R - 1 by omega]; exact hlast
  -- `hidx` starts at `1`
  have hu1 : (T.hidx u).val = 1 := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, sub_eq_zero.mp hok.first_hidx, val_one']
    · have hr := hok.h8reset (u - 1) (by omega)
      have hd : T.line (u - 1 + 1) - T.line (u - 1) = 1 := huc h
      rw [hd, one_mul, sub_eq_zero, show u - 1 + 1 = u by omega] at hr
      rw [hr, val_one']
  -- and steps by one exactly after a copy-final row
  have hstep : ∀ r, u ≤ r → r < w →
      (T.hidx (r + 1)).val = (T.hidx r).val + (if T.last r = 1 then 1 else 0) := by
    intro r h1 h2
    have hd : T.line (r + 1) - T.line r = 0 := hzero r h1 h2
    rcases hint_last_bit hok r (by omega) with hl | hl
    · have := hok.h1hidx r (by omega)
      rw [hl, sub_zero, one_mul, sub_eq_zero] at this
      rw [this, ite_eq_right (by rw [hl]; exact zero_ne_one), add_zero]
    · have hs := hok.h8step r (by omega)
      rw [hl, hd, one_mul, sub_zero, one_mul, sub_sub, sub_eq_zero] at hs
      obtain ⟨hv1, hv2⟩ := hhidx r (by omega)
      have hcast : T.hidx r = (((T.hidx r).val : ℕ) : F) := (ZMod.natCast_zmod_val _).symm
      rw [ite_eq_left hl, hs]
      conv_lhs => rw [hcast]
      rw [← Nat.cast_one (R := F), ← Nat.cast_add, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
  -- monotone and onto
  have hmono : ∀ q, u + q ≤ w → (T.hidx u).val ≤ (T.hidx (u + q)).val := by
    intro q
    induction q with
    | zero => intro _; exact le_rfl
    | succ q ih =>
        intro hq
        rw [← add_assoc, hstep (u + q) (by omega) (by omega)]
        have := ih (by omega); omega
  have hmono' : ∀ r r', u ≤ r → r ≤ r' → r' ≤ w → (T.hidx r).val ≤ (T.hidx r').val := by
    intro r r' h1 h2 h3
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h2
    induction q with
    | zero => exact le_rfl
    | succ q ih =>
        rw [← add_assoc, hstep (r + q) (by omega) (by omega)]
        have := ih (by omega); omega
  have hhits : ∀ q, u + q ≤ w → ∀ i, 1 ≤ i → i ≤ (T.hidx (u + q)).val →
      ∃ r, u ≤ r ∧ r ≤ u + q ∧ (T.hidx r).val = i := by
    intro q
    induction q with
    | zero =>
        intro _ i h1 h2
        exact ⟨u, le_rfl, le_rfl, by rw [add_zero] at h2; rw [hu1] at h2 ⊢; omega⟩
    | succ q ih =>
        intro hq i h1 h2
        rw [← add_assoc, hstep (u + q) (by omega) (by omega)] at h2
        by_cases hi : i ≤ (T.hidx (u + q)).val
        · obtain ⟨r, hr1, hr2, hr3⟩ := ih (by omega) i h1 hi
          exact ⟨r, hr1, by omega, hr3⟩
        · refine ⟨u + q + 1, by omega, by omega, ?_⟩
          rw [hstep (u + q) (by omega) (by omega)]
          split_ifs at h2 ⊢ <;> omega
  -- the count of copy-final rows of the line
  set P : ℕ → Bool := fun r => decide (T.isReal r = 1 ∧ T.line r = T.line r0 ∧ T.last r = 1)
    with hP
  have hPiff : ∀ r, r < T.height → (P r = true ↔ (u ≤ r ∧ r ≤ w) ∧ T.last r = 1) := by
    intro r hr
    simp only [hP, decide_eq_true_eq]
    rw [← hsel r hr]
    tauto
  have hcount0 : ((List.range u).filter P).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro r hr hPr
    have := (hPiff r (by simp at hr; omega)).1 hPr
    simp at hr; omega
  have hcount : ∀ q, u + q ≤ w →
      ((List.range (u + q)).filter P).length + 1 = (T.hidx (u + q)).val := by
    intro q
    induction q with
    | zero => intro _; rw [add_zero, hcount0, hu1]
    | succ q ih =>
        intro hq
        rw [← add_assoc, filterRange_length_succ, hstep (u + q) (by omega) (by omega),
          ← ih (by omega)]
        by_cases hl : T.last (u + q) = 1
        · rw [ite_eq_left ((hPiff _ (by omega)).2 ⟨⟨by omega, by omega⟩, hl⟩), ite_eq_left hl]
        · rw [ite_eq_right (fun h => hl ((hPiff _ (by omega)).1 h).2), ite_eq_right hl]
  have hcountw : ((List.range (w + 1)).filter P).length = (T.hidx w).val := by
    rw [filterRange_length_succ, ite_eq_left ((hPiff w (by omega)).2 ⟨⟨hw.trans' hu, le_rfl⟩, hlw⟩)]
    have := hcount (w - u) (by omega)
    rw [show u + (w - u) = w by omega] at this
    exact this
  have htail : ∀ d, w + 1 + d ≤ T.height →
      ((List.range (w + 1 + d)).filter P).length = (T.hidx w).val := by
    intro d
    induction d with
    | zero => intro _; exact hcountw
    | succ d ih =>
        intro hd
        rw [← add_assoc, filterRange_length_succ,
          ite_eq_right (fun h => by have := (hPiff _ (by omega)).1 h; omega), add_zero]
        exact ih (by omega)
  refine ⟨u, w, hu, hw, hwR, hsel, ?_, fun r h1 h2 => ⟨(hhidx r (by omega)).1,
    hmono' r w h1 h2 le_rfl⟩, fun i h1 h2 => ?_⟩
  · have := htail (T.height - (w + 1)) (by omega)
    rw [show w + 1 + (T.height - (w + 1)) = T.height by omega] at this
    exact this.symm
  · obtain ⟨r, hr1, hr2, hr3⟩ := hhits (w - u) (by omega) i h1
      (by rw [show u + (w - u) = w by omega]; exact h2)
    exact ⟨r, hr1, by omega, hr3⟩

end Soundness.V4.Analysis
