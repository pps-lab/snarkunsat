import Soundness.V4.Model.Constraints
import Soundness.V4.Analysis.RealPrefix
import Soundness.V4.Analysis.BlockRows
import Soundness.Analysis.RampColumn
import Soundness.Analysis.StepCountSucc

/-!
# The shape of one shard's `T_derived`

For a shard with publics `(id_start, id_end, is_final) = (a, b, f)` (naturals, `f ≤ 1`):

* the real region is a prefix `[0, R)`, `R ≥ 1` (D5 + row 0);
* `id r = a + #{is_last before r}` on every row (D1 from the row-0 anchor, `ramp_column_eq`);
* the last real row closes a clause (D6) and carries `id = b - f` (D7), and since heights are
  `≤ 2^32` and ids `< 2^29` nothing wraps: `a + #{is_last before R-1} + f = b`.

`derived_block` then cuts the real region into clauses: the real rows carrying the id of a
real row `r0` are one block `[s, t]`, with `pos = 1, 2, …` along it (D2) and `is_last`
exactly on its last row.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F goldilocks)
open Soundness.Analysis (stepCount ramp_column_eq stepCount_succ)
open Soundness.V4.Model

variable {T : DerivedTable} {a b f : ℕ}

/-- `is_last` is a bit on every row. -/
theorem derived_isLast_bit (hok : DerivedOK T (a : F) (b : F) (f : F)) :
    ∀ i, i < T.height → T.isLast i = 0 ∨ T.isLast i = 1 :=
  fun i hi => bit_of_bool (hok.bool_isLast i hi)

/-- **The shape of `T_derived`.** -/
theorem derived_shape (hf : f ≤ 1) (hok : DerivedOK T (a : F) (b : F) (f : F))
    (hN1 : 1 ≤ T.height) (hN : T.height ≤ 2 ^ 32) (hab : a ≤ b) (hb : b < 2 ^ 29) :
    ∃ R, 1 ≤ R ∧ R ≤ T.height ∧
      (∀ i, i < T.height → ((T.isReal i = 1 ↔ i < R) ∧ (R ≤ i → T.isReal i = 0))) ∧
      (∀ i, i < T.height → T.id i = ((a + stepCount T.isLast i : ℕ) : F) ∧
        stepCount T.isLast i ≤ i) ∧
      T.isLast (R - 1) = 1 ∧ a + stepCount T.isLast (R - 1) + f = b := by
  have hp := goldilocks_gt
  obtain ⟨R, hR1, hRN, hre⟩ := real_prefix hN1 hok.bool_isReal hok.first_isReal hok.d5mono
  have hramp := ramp_column_eq (H := T.height) (col := T.id) (b := T.isLast) (s := a)
    (fun i hi => derived_isLast_bit hok i (by omega)) (sub_eq_zero.mp hok.first_id) hok.d1
  refine ⟨R, hR1, hRN, hre, hramp, ?_, ?_⟩
  · rcases prefix_end (g₁ := fun i => 1 - T.isLast i) (g₂ := fun i => 1 - T.isLast i)
      hR1 hRN hre hok.d6 hok.d6last with ⟨-, h⟩ | ⟨h1, h⟩
    · exact (sub_eq_zero.mp h).symm
    · rw [← h1] at h; exact (sub_eq_zero.mp h).symm
  · have hid : T.id (R - 1) = (b : F) - (f : F) := by
      rcases prefix_end (g₁ := fun i => T.id i - ((b : F) - (f : F)))
        (g₂ := fun i => T.id i - ((b : F) - (f : F))) hR1 hRN hre hok.d7 hok.d7last with ⟨-, h⟩ | ⟨h1, h⟩
      · exact sub_eq_zero.mp h
      · rw [← h1] at h; exact sub_eq_zero.mp h
    obtain ⟨hc, hle⟩ := hramp (R - 1) (by omega)
    rw [hc] at hid
    have : ((a + stepCount T.isLast (R - 1) + f : ℕ) : F) = (b : F) := by
      rw [Nat.cast_add, hid]; ring
    exact natCast_inj (by omega) (by omega) this

/-- **A clause of `T_derived` is a block.**  The real rows carrying the id of a real row
`r0` are an interval `[s, t]` of the real region; `pos` runs `1, 2, …` along it and
`is_last` is `1` exactly on its last row. -/
theorem derived_block (hok : DerivedOK T (a : F) (b : F) (f : F))
    (hN1 : 1 ≤ T.height) (hN : T.height ≤ 2 ^ 32) (hab : a ≤ b) (hb : b < 2 ^ 29)
    {R : ℕ} (hR1 : 1 ≤ R) (hRN : R ≤ T.height)
    (hre : ∀ i, i < T.height → ((T.isReal i = 1 ↔ i < R) ∧ (R ≤ i → T.isReal i = 0)))
    (hramp : ∀ i, i < T.height → T.id i = ((a + stepCount T.isLast i : ℕ) : F) ∧
        stepCount T.isLast i ≤ i)
    (hlast : T.isLast (R - 1) = 1) {r0 : ℕ} (hr0 : r0 < R) :
    ∃ s t, s ≤ r0 ∧ r0 ≤ t ∧ t < R ∧
      (∀ r, r < T.height → ((T.isReal r = 1 ∧ T.id r = T.id r0) ↔ s ≤ r ∧ r ≤ t)) ∧
      (∀ q, s + q ≤ t → T.pos (s + q) = ((q + 1 : ℕ) : F)) ∧
      (∀ q, s + q ≤ t → T.isLast (s + q) = if q = t - s then 1 else 0) := by
  have hp := goldilocks_gt
  have hbit := derived_isLast_bit hok
  obtain ⟨s, t, hs, ht, htR, hiff, hpos, hlst, -⟩ :=
    block_rows (e := T.isLast) (pos := T.pos) (κ := stepCount T.isLast) hRN hbit hlast
      (fun i _ h => by rw [stepCount_succ, ite_eq_right (by rw [h]; exact zero_ne_one)]; rfl)
      (fun i _ h => by rw [stepCount_succ, ite_eq_left h]; omega)
      (sub_eq_zero.mp hok.first_pos)
      (fun i hi h => by have := hok.d2reset i hi; rw [h, one_mul] at this
                        exact sub_eq_zero.mp this)
      (fun i hi h => by
        have := hok.d2step i hi
        rw [h, zero_sub, neg_one_mul, neg_eq_zero] at this
        linear_combination (-1 : F) * this)
      hr0
  refine ⟨s, t, hs, ht, htR, fun r hr => ⟨fun ⟨hreal, hid⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩,
    hpos, hlst⟩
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
