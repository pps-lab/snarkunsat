import Soundness.V4.Model.Constraints
import Soundness.V4.Analysis.RealPrefix
import Soundness.V4.Analysis.BlockRows
import Soundness.Analysis.RampColumn
import Soundness.Analysis.StepCountSucc

/-!
# The shape of one shard's `T_conflict`

For a shard with publics `(id_start, id_end) = (a, b)`:

* the real region is a prefix `[0, R)`, `R ≥ 1` (C6 + row 0);
* `line r = a + #{last before r}` (C1, `ramp_column_eq`);
* the last real row closes a copy (C7) of line `b` (C8): `a + #{last before R-1} = b`.

`conflict_block` cuts the real region into copies: the real rows carrying the line of a real
row `r0` are one block, with `pos = 1, 2, …` (C3) and `last` exactly on its last row — one
conflict copy per line.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F goldilocks)
open Soundness.Analysis (stepCount ramp_column_eq stepCount_succ)
open Soundness.V4.Model

variable {T : ConflictTable} {a b : ℕ}

/-- `last` is a bit on every row. -/
theorem conflict_last_bit (hok : ConflictOK T (a : F) (b : F)) :
    ∀ i, i < T.height → T.last i = 0 ∨ T.last i = 1 :=
  fun i hi => bit_of_bool (hok.bool_last i hi)

/-- **The shape of `T_conflict`.** -/
theorem conflict_shape (hok : ConflictOK T (a : F) (b : F))
    (hN1 : 1 ≤ T.height) (hN : T.height ≤ 2 ^ 32) (hab : a ≤ b) (hb : b < 2 ^ 29) :
    ∃ R, 1 ≤ R ∧ R ≤ T.height ∧
      (∀ i, i < T.height → ((T.isReal i = 1 ↔ i < R) ∧ (R ≤ i → T.isReal i = 0))) ∧
      (∀ i, i < T.height → T.line i = ((a + stepCount T.last i : ℕ) : F) ∧
        stepCount T.last i ≤ i) ∧
      T.last (R - 1) = 1 ∧ a + stepCount T.last (R - 1) = b := by
  have hp := goldilocks_gt
  obtain ⟨R, hR1, hRN, hre⟩ := real_prefix hN1 hok.bool_isReal hok.first_isReal hok.c6mono
  have hramp := ramp_column_eq (H := T.height) (col := T.line) (b := T.last) (s := a)
    (fun i hi => conflict_last_bit hok i (by omega)) (sub_eq_zero.mp hok.first_line) hok.c1
  refine ⟨R, hR1, hRN, hre, hramp, ?_, ?_⟩
  · rcases prefix_end (g₁ := fun i => 1 - T.last i) (g₂ := fun i => 1 - T.last i)
      hR1 hRN hre hok.c7 hok.c7last with ⟨-, h⟩ | ⟨h1, h⟩
    · exact (sub_eq_zero.mp h).symm
    · rw [← h1] at h; exact (sub_eq_zero.mp h).symm
  · have hline : T.line (R - 1) = (b : F) := by
      rcases prefix_end (g₁ := fun i => T.line i - (b : F)) (g₂ := fun i => T.line i - (b : F))
        hR1 hRN hre hok.c8 hok.c8last with ⟨-, h⟩ | ⟨h1, h⟩
      · exact sub_eq_zero.mp h
      · rw [← h1] at h; exact sub_eq_zero.mp h
    obtain ⟨hc, hle⟩ := hramp (R - 1) (by omega)
    rw [hc] at hline
    exact natCast_inj (by omega) (by omega) hline

/-- **A conflict copy is a block.**  The real rows carrying the line of a real row `r0` are
an interval `[s, t]`; `pos` runs `1, 2, …` along it, `last` is `1` exactly on its last row,
and `h` is constant on it (C2). -/
theorem conflict_block (hok : ConflictOK T (a : F) (b : F))
    (hN : T.height ≤ 2 ^ 32) (hab : a ≤ b) (hb : b < 2 ^ 29)
    {R : ℕ} (hRN : R ≤ T.height)
    (hre : ∀ i, i < T.height → ((T.isReal i = 1 ↔ i < R) ∧ (R ≤ i → T.isReal i = 0)))
    (hramp : ∀ i, i < T.height → T.line i = ((a + stepCount T.last i : ℕ) : F) ∧
        stepCount T.last i ≤ i)
    (hlast : T.last (R - 1) = 1) {r0 : ℕ} (hr0 : r0 < R) :
    ∃ s t, s ≤ r0 ∧ r0 ≤ t ∧ t < R ∧
      (∀ r, r < T.height → ((T.isReal r = 1 ∧ T.line r = T.line r0) ↔ s ≤ r ∧ r ≤ t)) ∧
      (∀ q, s + q ≤ t → T.pos (s + q) = ((q + 1 : ℕ) : F)) ∧
      (∀ q, s + q ≤ t → T.last (s + q) = if q = t - s then 1 else 0) ∧
      (∀ r, s ≤ r → r ≤ t → T.h r = T.h s) := by
  have hp := goldilocks_gt
  have hbit := conflict_last_bit hok
  obtain ⟨s, t, hs, ht, htR, hiff, hpos, hlst, -⟩ :=
    block_rows (e := T.last) (pos := T.pos) (κ := stepCount T.last) hRN hbit hlast
      (fun i _ h => by rw [stepCount_succ, ite_eq_right (by rw [h]; exact zero_ne_one)]; rfl)
      (fun i _ h => by rw [stepCount_succ, ite_eq_left h]; omega)
      (sub_eq_zero.mp hok.first_pos)
      (fun i hi h => by have := hok.c3reset i hi; rw [h, one_mul] at this
                        exact sub_eq_zero.mp this)
      (fun i hi h => by
        have := hok.c3step i hi
        rw [h, sub_zero, one_mul] at this
        linear_combination this)
      hr0
  have hzero : ∀ r, s ≤ r → r < t → T.last r = 0 := by
    intro r h1 h2
    have := hlst (r - s) (by omega)
    rwa [show s + (r - s) = r by omega, ite_eq_right (by omega)] at this
  refine ⟨s, t, hs, ht, htR, fun r hr => ⟨fun ⟨hreal, hid⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩,
    hpos, hlst, const_in_block hzero fun r _ hr => hok.c2 r (by omega)⟩
  · have hrR : r < R := (hre r hr).1.1 hreal
    obtain ⟨hc, hle⟩ := hramp r hr
    obtain ⟨hc0, hle0⟩ := hramp r0 (by omega)
    rw [hc, hc0] at hid
    have := natCast_inj (by omega) (by omega) hid
    exact (hiff r hrR).1 (by omega)
  · have hrR : r < R := by omega
    refine ⟨(hre r hr).1.2 hrR, ?_⟩
    rw [(hramp r hr).1, (hramp r0 (by omega)).1, (hiff r hrR).2 ⟨h1, h2⟩]

end Soundness.V4.Analysis
