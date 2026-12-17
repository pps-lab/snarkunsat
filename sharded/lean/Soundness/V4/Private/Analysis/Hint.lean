import Soundness.V4.Private.Analysis.Tables

/-!
# The shape of one shard's `T_hint` (private boundaries)

Nothing here relates `T_hint`'s lines to the shard's other tables — the hint table has no
end, and the soundness argument never needs one:

* `hint_hidx`: `hidx` is the image of a natural `≤ r + 1` on every row (row-0 anchor, H1, H8);
* `hint_copy`: a real row lies in a copy — a block of real rows closed by its last row (H9
  with H8's first conjunct close the real region; `last_isReal` puts it inside the table) —
  on which `pos` ramps from `1` (H2) and `h`, `line`, `hidx` are constant (H1, H8), and
  which has at most one unit row (H4 and booleanity of `seen`).
-/

namespace Soundness.V4.Private.Analysis

open Soundness.Model (F goldilocks)
open Soundness.V4.Model
open Soundness.V4.Private
open Soundness.V4.Analysis (bit_of_bool bit_add_one const_in_block)

variable {T : HintTable} {a : ℕ}

theorem hint_shape (hok : HintOKp T (a : F)) (hN1 : 1 ≤ T.height) :
    ∃ R, 1 ≤ R ∧ R < T.height ∧
      (∀ i, i < T.height → ((T.isReal i = 1 ↔ i < R) ∧ (R ≤ i → T.isReal i = 0))) ∧
      T.last (R - 1) = 1 := by
  obtain ⟨R, hR1, hRN, hre⟩ := real_prefix_lt hN1 hok.bool_isReal hok.first_isReal
    hok.h6mono hok.last_isReal
  refine ⟨R, hR1, hRN, hre, ?_⟩
  have h := hok.h9 (R - 1) (by omega)
  rw [(hre (R - 1) (by omega)).1.2 (by omega), (hre (R - 1 + 1) (by omega)).2 (by omega),
    sub_zero, one_mul] at h
  have hΔ : T.line (R - 1 + 1) - T.line (R - 1) = 1 := by linear_combination -h
  have h8 := hok.h8line (R - 1) (by omega)
  rw [hΔ, mul_one] at h8
  exact (sub_eq_zero.mp h8).symm

/-- **`hidx` is a natural.** -/
theorem hint_hidx (hok : HintOKp T (a : F)) :
    ∀ i, i < T.height → ∃ b : ℕ, b ≤ i + 1 ∧ T.hidx i = (b : F) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by omega, by rw [sub_eq_zero.mp hok.first_hidx]; simp⟩
  | succ i ih =>
      intro hi
      obtain ⟨b, hb, hbi⟩ := ih (by omega)
      rcases bit_of_bool (hok.bool_last i (by omega)) with hl | hl
      · have := hok.h1hidx i hi
        rw [hl, sub_zero, one_mul, sub_eq_zero] at this
        exact ⟨b, by omega, by rw [this, hbi]⟩
      · by_cases hΔ : T.line (i + 1) - T.line i = 0
        · have := hok.h8step i hi
          rw [hl, hΔ, one_mul, sub_zero, one_mul, sub_sub, sub_eq_zero] at this
          exact ⟨b + 1, by omega, by rw [this, hbi]; push_cast; ring⟩
        · have := hok.h8reset i hi
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hΔ
          · exact ⟨1, by omega, by rw [sub_eq_zero.mp h]; simp⟩

/-- **A hint copy.** -/
theorem hint_copy (hok : HintOKp T (a : F)) (hN1 : 1 ≤ T.height) {r0 : ℕ}
    (hr0 : r0 < T.height) (hreal : T.isReal r0 = 1) :
    ∃ u v, u ≤ r0 ∧ r0 ≤ v ∧ v < T.height ∧
      (∀ q, u + q ≤ v → T.isReal (u + q) = 1 ∧ T.pos (u + q) = ((q + 1 : ℕ) : F) ∧
        T.last (u + q) = (if q = v - u then 1 else 0) ∧ T.h (u + q) = T.h u ∧
        T.line (u + q) = T.line r0 ∧ T.hidx (u + q) = T.hidx r0) ∧
      (∀ r1 r2, u ≤ r1 → r1 < r2 → r2 ≤ v → T.isUnit r1 = 1 → T.isUnit r2 = 1 → False) := by
  obtain ⟨R, hR1, hRN, hre, hlastR⟩ := hint_shape hok hN1
  have hr0R := (hre r0 hr0).1.1 hreal
  obtain ⟨s, t, hs, ht, htR, -, hpos, hlast, hsc⟩ := count_block (N := T.height) (R := R)
    (e := T.last) (pos := T.pos) hRN.le (fun i hi => bit_of_bool (hok.bool_last i hi))
    hlastR (sub_eq_zero.mp hok.first_pos)
    (fun i hi h => by
      have := hok.h2reset i hi
      rw [h, one_mul] at this; exact sub_eq_zero.mp this)
    (fun i hi h => by
      have := hok.h2step i hi
      rw [h, sub_zero, one_mul] at this
      linear_combination this) hr0R
  have hzero : ∀ r, s ≤ r → r < t → T.last r = 0 := by
    intro r h1 h2
    have := hlast (r - s) (by omega)
    rwa [ite_eq_right (by omega), show s + (r - s) = r by omega] at this
  have hrl : ∀ r, s ≤ r → r ≤ t → T.isReal r = 1 := fun r _ hr => (hre r (by omega)).1.2 (by omega)
  have hh := const_in_block (c := T.h) hzero (fun r _ hr => hok.h1h r (by omega))
  have hl := const_in_block (c := T.line) hzero (fun r _ hr => hok.h8line r (by omega))
  have hx := const_in_block (c := T.hidx) hzero (fun r _ hr => hok.h1hidx r (by omega))
  have hseen0 : T.seen s = T.isUnit s := by
    rcases Nat.eq_zero_or_pos s with h | hpos'
    · subst h; exact sub_eq_zero.mp hok.first_seen
    · have h := hsc.resolve_left (by omega)
      have := hok.h4 (s - 1) (by omega)
      rw [show s - 1 + 1 = s by omega, hrl s le_rfl (by omega), one_mul, h, sub_self,
        zero_mul, sub_zero, sub_eq_zero] at this
      exact this
  have hseenS : ∀ r, s ≤ r → r < t → T.seen (r + 1) = T.seen r + T.isUnit (r + 1) := by
    intro r h1 h2
    have := hok.h4 r (by omega)
    rw [hrl (r + 1) (by omega) (by omega), one_mul, hzero r h1 h2, sub_zero, one_mul] at this
    linear_combination this
  have hseenB := fun r (hr : r < T.height) => bit_of_bool (hok.bool_seen r hr)
  have hunitB := fun r (hr : r < T.height) => bit_of_bool (hok.bool_isUnit r hr)
  refine ⟨s, t, hs, ht, by omega, fun q hq => ⟨hrl (s + q) (by omega) hq, hpos q hq, hlast q hq,
    hh (s + q) (by omega) hq, by rw [hl (s + q) (by omega) hq, hl r0 hs ht],
    by rw [hx (s + q) (by omega) hq, hx r0 hs ht]⟩, ?_⟩
  intro r1 r2 h1 h12 h2 hu1 hu2
  have hs1 : T.seen r1 = 1 := by
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h; rw [hseen0, hu1]
    · have := hseenS (r1 - 1) (by omega) (by omega)
      rw [show r1 - 1 + 1 = r1 by omega, hu1] at this
      have hb := hseenB r1 (by omega)
      rw [this, add_comm] at hb
      have := bit_add_one (hseenB (r1 - 1) (by omega)) hb
      rw [‹T.seen r1 = _›, this, zero_add]
  have key : ∀ d, r1 + d ≤ t → T.seen (r1 + d) = 1 ∧ (1 ≤ d → T.isUnit (r1 + d) = 0) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨hs1, fun h => absurd h (by omega)⟩
    | succ d ih =>
        intro hd
        have h := (ih (by omega)).1
        have hS := hseenS (r1 + d) (by omega) (by omega)
        rw [h] at hS
        have hb := hseenB (r1 + d + 1) (by omega)
        rw [hS] at hb
        have hu := bit_add_one (hunitB (r1 + d + 1) (by omega)) hb
        refine ⟨?_, fun _ => ?_⟩
        · rw [← add_assoc, hS, hu, add_zero]
        · rw [← add_assoc]; exact hu
  have := (key (r2 - r1) (by omega)).2 (by omega)
  rw [show r1 + (r2 - r1) = r2 by omega, hu2] at this
  exact one_ne_zero this

end Soundness.V4.Private.Analysis
