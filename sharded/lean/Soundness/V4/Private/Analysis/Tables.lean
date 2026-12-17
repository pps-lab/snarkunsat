import Soundness.V4.Private.Model
import Soundness.V4.Analysis.RealPrefix
import Soundness.V4.Analysis.BlockRows
import Soundness.Analysis.RampColumn
import Soundness.Analysis.StepCountSucc
import Soundness.Analysis.StepCountMono
import Soundness.Analysis.StepCountHits

/-!
# The shapes of one shard's `T_derived` and `T_conflict` (private boundaries)

Both tables have a real prefix `[0, R)` that stops strictly inside the table
(`last_isReal`) at a closing row (D6, C7), and an id/line column that ramps over the
closing flags (D1, C1): it is `a + #closings before the row`.  So

* `derived_ends`: the real rows carry ids `a + d` with `d ≤ e_d`, the padding rows ids
  `a + d` with `d ≥ e_d + 1`;
* `conflict_ends`: every `a + d` with `d ≤ e_c` is the line of a real row, and row `R`
  (padding) carries line `a + e_c + 1`;
* `derived_copy`, `conflict_copy`: a real row lies in a block of real rows (closed by its
  last row, `pos` ramping from `1`) on which the id/line, and `h` for `T_conflict`, are
  constant — for `T_derived`, every real row with the same id lies in it.

`count_block` is `block_rows` keyed by the number of closings before a row.
-/

namespace Soundness.V4.Private.Analysis

open Soundness.Model (F goldilocks)
open Soundness.V4.Model
open Soundness.V4.Private
open Soundness.Analysis (stepCount ramp_column_eq stepCount_succ stepCount_mono stepCount_hits)
open Soundness.V4.Analysis (bit_of_bool real_prefix block_rows goldilocks_gt natCast_inj)

/-- **A block keyed by the closing count.** -/
theorem count_block {N R : ℕ} {e pos : ℕ → F} (hRN : R ≤ N)
    (he : ∀ i, i < N → e i = 0 ∨ e i = 1) (heR : e (R - 1) = 1)
    (hpos0 : pos 0 = 1) (hposR : ∀ i, i + 1 < N → e i = 1 → pos (i + 1) = 1)
    (hposS : ∀ i, i + 1 < N → e i = 0 → pos (i + 1) = pos i + 1)
    {r0 : ℕ} (hr0 : r0 < R) :
    ∃ s t, s ≤ r0 ∧ r0 ≤ t ∧ t < R ∧
      (∀ r, r < R → (stepCount e r = stepCount e r0 ↔ s ≤ r ∧ r ≤ t)) ∧
      (∀ q, s + q ≤ t → pos (s + q) = ((q + 1 : ℕ) : F)) ∧
      (∀ q, s + q ≤ t → e (s + q) = if q = t - s then 1 else 0) ∧
      (s = 0 ∨ e (s - 1) = 1) :=
  block_rows hRN he heR
    (fun i _ h => by rw [stepCount_succ, ite_eq_right (by rw [h]; exact zero_ne_one)]; simp)
    (fun i _ h => by rw [stepCount_succ, ite_eq_left h]; omega) hpos0 hposR hposS hr0

/-- The real region of a table ending in a padding row stops strictly inside it. -/
theorem real_prefix_lt {N : ℕ} {re : ℕ → F} (hN : 1 ≤ N)
    (hbool : ∀ i, i < N → re i * (re i - 1) = 0) (h0 : re 0 - 1 = 0)
    (hmono : ∀ i, i + 1 < N → (1 - re i) * re (i + 1) = 0) (hlast : re (N - 1) = 0) :
    ∃ R, 1 ≤ R ∧ R < N ∧ ∀ i, i < N → ((re i = 1 ↔ i < R) ∧ (R ≤ i → re i = 0)) := by
  obtain ⟨R, hR1, hRN, hre⟩ := real_prefix hN hbool h0 hmono
  refine ⟨R, hR1, ?_, hre⟩
  by_contra h
  have := (hre (N - 1) (by omega)).1.2 (by omega)
  rw [hlast] at this; exact zero_ne_one this

/-- A bit that is not `1` is `0`. -/
theorem eq_zero_of_ne_one {x : F} (hx : x = 0 ∨ x = 1) (h : x ≠ 1) : x = 0 := hx.resolve_right h

/-! ## `T_derived` -/

section Derived

variable {T : DerivedTable} {a : ℕ}

theorem derived_shape (hok : DerivedOKp T (a : F)) (hN1 : 1 ≤ T.height) :
    ∃ R, 1 ≤ R ∧ R < T.height ∧
      (∀ i, i < T.height → ((T.isReal i = 1 ↔ i < R) ∧ (R ≤ i → T.isReal i = 0))) ∧
      (∀ i, i < T.height →
        T.id i = ((a + stepCount T.isLast i : ℕ) : F) ∧ stepCount T.isLast i ≤ i) ∧
      T.isLast (R - 1) = 1 := by
  obtain ⟨R, hR1, hRN, hre⟩ := real_prefix_lt hN1 hok.bool_isReal hok.first_isReal
    hok.d5mono hok.last_isReal
  refine ⟨R, hR1, hRN, hre, ramp_column_eq (fun i hi => bit_of_bool (hok.bool_isLast i (by omega)))
    (sub_eq_zero.mp hok.first_id) hok.d1, ?_⟩
  have h := hok.d6 (R - 1) (by omega)
  rw [(hre (R - 1) (by omega)).1.2 (by omega), (hre (R - 1 + 1) (by omega)).2 (by omega),
    sub_zero, one_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- **The derived end.** -/
theorem derived_ends (hok : DerivedOKp T (a : F)) (hN1 : 1 ≤ T.height) :
    ∃ ed : ℕ,
      (∀ i, i < T.height → T.isReal i = 1 → ∃ d, d ≤ ed ∧ d ≤ i ∧ T.id i = ((a + d : ℕ) : F)) ∧
      (∀ i, i < T.height → T.isReal i = 0 →
        ∃ d, ed + 1 ≤ d ∧ d ≤ i ∧ T.id i = ((a + d : ℕ) : F)) := by
  obtain ⟨R, hR1, hRN, hre, hid, hlastR⟩ := derived_shape hok hN1
  refine ⟨stepCount T.isLast (R - 1), fun i hi hr => ?_, fun i hi hr => ?_⟩
  · have hiR := (hre i hi).1.1 hr
    exact ⟨_, stepCount_mono _ (by omega), (hid i hi).2, (hid i hi).1⟩
  · have hiR : R ≤ i := by
      by_contra h
      rw [(hre i hi).1.2 (by omega)] at hr; exact one_ne_zero hr
    have h1 := stepCount_mono T.isLast hiR
    have h2 := stepCount_succ T.isLast (R - 1)
    rw [ite_eq_left hlastR, show R - 1 + 1 = R by omega] at h2
    exact ⟨_, by omega, (hid i hi).2, (hid i hi).1⟩

/-- **A derived clause is one block.** -/
theorem derived_copy (hok : DerivedOKp T (a : F)) (hN1 : 1 ≤ T.height)
    (ha : a + T.height ≤ 2 ^ 40) {r0 : ℕ} (hr0 : r0 < T.height) (hreal : T.isReal r0 = 1) :
    ∃ s t, s ≤ r0 ∧ r0 ≤ t ∧ t < T.height ∧
      (∀ r, r < T.height → T.isReal r = 1 → T.id r = T.id r0 → s ≤ r ∧ r ≤ t) ∧
      (∀ q, s + q ≤ t → T.isReal (s + q) = 1 ∧ T.pos (s + q) = ((q + 1 : ℕ) : F) ∧
        T.isLast (s + q) = if q = t - s then 1 else 0) := by
  obtain ⟨R, hR1, hRN, hre, hid, hlastR⟩ := derived_shape hok hN1
  have hr0R := (hre r0 hr0).1.1 hreal
  obtain ⟨s, t, hs, ht, htR, hiff, hpos, hlast, -⟩ := count_block (N := T.height) (R := R)
    (e := T.isLast) (pos := T.pos) hRN.le (fun i hi => bit_of_bool (hok.bool_isLast i hi))
    hlastR (sub_eq_zero.mp hok.first_pos)
    (fun i hi h => by
      have := hok.d2reset i hi
      rw [h, one_mul] at this; exact sub_eq_zero.mp this)
    (fun i hi h => by
      have := hok.d2step i hi
      rw [h, zero_sub, neg_one_mul, neg_eq_zero] at this
      linear_combination -this) hr0R
  refine ⟨s, t, hs, ht, by omega, fun r hr hrr hidr => ?_, fun q hq => ⟨?_, hpos q hq, hlast q hq⟩⟩
  · have hrR := (hre r hr).1.1 hrr
    rw [(hid r hr).1, (hid r0 hr0).1] at hidr
    have := goldilocks_gt
    have h1 := (hid r hr).2
    have h2 := (hid r0 hr0).2
    have := natCast_inj (by omega) (by omega) hidr
    exact (hiff r hrR).mp (by omega)
  · exact (hre (s + q) (by omega)).1.2 (by omega)

end Derived

/-! ## `T_conflict` -/

section Conflict

variable {T : ConflictTable} {a : ℕ}

theorem conflict_shape (hok : ConflictOKp T (a : F)) (hN1 : 1 ≤ T.height) :
    ∃ R, 1 ≤ R ∧ R < T.height ∧
      (∀ i, i < T.height → ((T.isReal i = 1 ↔ i < R) ∧ (R ≤ i → T.isReal i = 0))) ∧
      (∀ i, i < T.height →
        T.line i = ((a + stepCount T.last i : ℕ) : F) ∧ stepCount T.last i ≤ i) ∧
      T.last (R - 1) = 1 := by
  obtain ⟨R, hR1, hRN, hre⟩ := real_prefix_lt hN1 hok.bool_isReal hok.first_isReal
    hok.c6mono hok.last_isReal
  refine ⟨R, hR1, hRN, hre, ramp_column_eq (fun i hi => bit_of_bool (hok.bool_last i (by omega)))
    (sub_eq_zero.mp hok.first_line) hok.c1, ?_⟩
  have h := hok.c7 (R - 1) (by omega)
  rw [(hre (R - 1) (by omega)).1.2 (by omega), (hre (R - 1 + 1) (by omega)).2 (by omega),
    sub_zero, one_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- **The conflict end.** -/
theorem conflict_ends (hok : ConflictOKp T (a : F)) (hN1 : 1 ≤ T.height) :
    ∃ ec R : ℕ, R < T.height ∧ T.isReal R = 0 ∧ T.line R = ((a + (ec + 1) : ℕ) : F) ∧
      ec + 1 ≤ R ∧
      (∀ d, d ≤ ec → ∃ r, r < T.height ∧ T.isReal r = 1 ∧ T.line r = ((a + d : ℕ) : F)) := by
  obtain ⟨R, hR1, hRN, hre, hline, hlastR⟩ := conflict_shape hok hN1
  have h2 := stepCount_succ T.last (R - 1)
  rw [ite_eq_left hlastR, show R - 1 + 1 = R by omega] at h2
  refine ⟨stepCount T.last (R - 1), R, hRN, (hre R hRN).2 le_rfl, by rw [(hline R hRN).1, h2],
    by have := (hline R hRN).2; omega, fun d hd => ?_⟩
  obtain ⟨r, hr, hrd, -⟩ := stepCount_hits T.last R d (by omega)
  refine ⟨r, by omega, (hre r (by omega)).1.2 hr, ?_⟩
  rw [(hline r (by omega)).1, hrd]

/-- **A conflict copy is one block.** -/
theorem conflict_copy (hok : ConflictOKp T (a : F)) (hN1 : 1 ≤ T.height) {r0 : ℕ}
    (hr0 : r0 < T.height) (hreal : T.isReal r0 = 1) :
    ∃ u v, u ≤ r0 ∧ r0 ≤ v ∧ v < T.height ∧
      (∀ q, u + q ≤ v → T.isReal (u + q) = 1 ∧ T.pos (u + q) = ((q + 1 : ℕ) : F) ∧
        T.last (u + q) = (if q = v - u then 1 else 0) ∧ T.h (u + q) = T.h u ∧
        T.line (u + q) = T.line r0) := by
  obtain ⟨R, hR1, hRN, hre, hline, hlastR⟩ := conflict_shape hok hN1
  have hr0R := (hre r0 hr0).1.1 hreal
  obtain ⟨s, t, hs, ht, htR, hiff, hpos, hlast, -⟩ := count_block (N := T.height) (R := R)
    (e := T.last) (pos := T.pos) hRN.le (fun i hi => bit_of_bool (hok.bool_last i hi))
    hlastR (sub_eq_zero.mp hok.first_pos)
    (fun i hi h => by
      have := hok.c3reset i hi
      rw [h, one_mul] at this; exact sub_eq_zero.mp this)
    (fun i hi h => by
      have := hok.c3step i hi
      rw [h, sub_zero, one_mul] at this
      linear_combination this) hr0R
  have hzero : ∀ r, s ≤ r → r < t → T.last r = 0 := by
    intro r h1 h2
    have := hlast (r - s) (by omega)
    rwa [ite_eq_right (by omega), show s + (r - s) = r by omega] at this
  have hh := Soundness.V4.Analysis.const_in_block (c := T.h) hzero
    (fun r _ hr => hok.c2 r (by omega))
  have hl := Soundness.V4.Analysis.const_in_block (c := T.line) hzero (fun r h1 hr => by
    have := hok.c1 r (by omega)
    rw [hzero r h1 hr, sub_zero] at this
    rw [hzero r h1 hr, sub_zero, one_mul, this])
  refine ⟨s, t, hs, ht, by omega, fun q hq => ⟨(hre (s + q) (by omega)).1.2 (by omega),
    hpos q hq, hlast q hq, hh (s + q) (by omega) hq, ?_⟩⟩
  rw [hl (s + q) (by omega) hq, hl r0 hs ht]

end Conflict

end Soundness.V4.Private.Analysis
