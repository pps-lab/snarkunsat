import Soundness.V4.Model.Constraints
import Soundness.V4.Analysis.RealPrefix
import Soundness.V4.Analysis.BlockRows
import Soundness.Analysis.RampColumn
import Soundness.Analysis.StepCountSucc

/-!
# The shape of one shard's `T_hint`

v4 deletes `chain_reset` and restates H8/H9 over `Δ := line[i+1] - line[i]`.  This file
solves the ramp:

* `hint_hidx`: `hidx r` is the image of a natural in `[1, r + 1]` on every row (row-0
  anchor, H1, H8).  No booleanity of `Δ` is needed for this: on a copy-final row `hidx`
  either steps by one (`Δ = 0`) or is reset to `1` (`Δ ≠ 0`, H8's third conjunct).
* `hint_delta_bit`: `Δ ∈ {0, 1}`, and `Δ ≠ 0` only on a copy-final row — the spec's
  "booleanity of `Δ` is implied and not emitted": `Δ ∉ {0, 1}` on a copy-final row would
  force `hidx' = 1` and `hidx' = hidx + 1`, i.e. `hidx = 0`, contradicting `hint_hidx`.
* `hint_shape`: `line r = a + #{Δ = 1 before r}`; the real region `[0, R)` ends at a copy-
  final row of line `b` (H9: `Δ = 1` at a real→pad boundary, which closes a copy by H8's
  first conjunct; or the last-row variants), so `a + #{Δ = 1 before R-1} = b`.
* `hint_copy_block`: a copy — the real rows sharing `(line, hidx)` with a real row — is a
  block, under the key `#Δ · (N + 1) + hidx`, with `pos` ramping (H2), `last` exactly on
  its last row, and `h` constant (H1).
* `hint_unit_unique`: a copy has exactly one `is_unit` row (H4 with booleanity of `seen`).
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F goldilocks)
open Soundness.Analysis (stepCount ramp_column_eq stepCount_succ)
open Soundness.V4.Model

variable {T : HintTable} {a b : ℕ}

/-- `Δ := line[i+1] - line[i]`, the chain step. -/
def hintDelta (T : HintTable) (i : ℕ) : F := T.line (i + 1) - T.line i

/-- `last` is a bit on every row. -/
theorem hint_last_bit (hok : HintOK T (a : F) (b : F)) :
    ∀ i, i < T.height → T.last i = 0 ∨ T.last i = 1 :=
  fun i hi => bit_of_bool (hok.bool_last i hi)

/-- `(1 : F).val = 1`. -/
theorem val_one' : (1 : F).val = 1 := Soundness.Analysis.val_one_F

/-- **`hidx` is a natural in `[1, r + 1]`.** -/
theorem hint_hidx (hok : HintOK T (a : F) (b : F)) (hN : T.height ≤ 2 ^ 32) :
    ∀ i, i < T.height → 1 ≤ (T.hidx i).val ∧ (T.hidx i).val ≤ i + 1 := by
  have hp := goldilocks_gt
  intro i
  induction i with
  | zero =>
      intro _
      rw [sub_eq_zero.mp hok.first_hidx, val_one']
      omega
  | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hcast : T.hidx i = (((T.hidx i).val : ℕ) : F) := (ZMod.natCast_zmod_val _).symm
      rcases hint_last_bit hok i (by omega) with hl | hl
      · have := hok.h1hidx i hi
        rw [hl, sub_zero, one_mul, sub_eq_zero] at this
        rw [this]; omega
      · by_cases hΔ : T.line (i + 1) - T.line i = 0
        · have := hok.h8step i hi
          rw [hl, hΔ, one_mul, sub_zero, one_mul, sub_sub, sub_eq_zero] at this
          rw [this, hcast, ← Nat.cast_one (R := F), ← Nat.cast_add, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega)]
          omega
        · have := hok.h8reset i hi
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hΔ
          · rw [sub_eq_zero.mp h, val_one']; omega

/-- **`Δ` is a bit, and is `1` only on a copy-final row.** -/
theorem hint_delta_bit (hok : HintOK T (a : F) (b : F)) (hN : T.height ≤ 2 ^ 32) :
    ∀ i, i + 1 < T.height →
      (hintDelta T i = 0 ∨ hintDelta T i = 1) ∧ (hintDelta T i ≠ 0 → T.last i = 1) := by
  have hp := goldilocks_gt
  intro i hi
  have hlast1 : hintDelta T i ≠ 0 → T.last i = 1 := by
    intro hΔ
    rcases hint_last_bit hok i (by omega) with hl | hl
    · have := hok.h8line i hi
      rw [hl, sub_zero, one_mul] at this
      exact absurd this hΔ
    · exact hl
  refine ⟨?_, hlast1⟩
  by_cases h0 : hintDelta T i = 0
  · exact Or.inl h0
  · right
    by_contra h1
    have hl := hlast1 h0
    have hr := hok.h8reset i hi
    have hs := hok.h8step i hi
    rcases mul_eq_zero.mp hr with h | h
    · exact h0 h
    · have hn1 : (1 : F) - hintDelta T i ≠ 0 := fun h' => h1 (sub_eq_zero.mp h').symm
      rw [hl, one_mul] at hs
      rcases mul_eq_zero.mp hs with h' | h'
      · exact hn1 h'
      · have hx : T.hidx i = 0 := by
          rw [sub_eq_zero.mp h] at h'
          linear_combination -h'
        have := (hint_hidx hok hN i (by omega)).1
        rw [hx, ZMod.val_zero] at this
        omega

/-- **The shape of `T_hint`.** -/
theorem hint_shape (hok : HintOK T (a : F) (b : F))
    (hN1 : 1 ≤ T.height) (hN : T.height ≤ 2 ^ 32) (hab : a ≤ b) (hb : b < 2 ^ 29) :
    ∃ R, 1 ≤ R ∧ R ≤ T.height ∧
      (∀ i, i < T.height → ((T.isReal i = 1 ↔ i < R) ∧ (R ≤ i → T.isReal i = 0))) ∧
      (∀ i, i < T.height → T.line i = ((a + stepCount (hintDelta T) i : ℕ) : F) ∧
        stepCount (hintDelta T) i ≤ i) ∧
      T.last (R - 1) = 1 ∧ a + stepCount (hintDelta T) (R - 1) = b := by
  have hp := goldilocks_gt
  have hΔ := hint_delta_bit hok hN
  obtain ⟨R, hR1, hRN, hre⟩ := real_prefix hN1 hok.bool_isReal hok.first_isReal hok.h6mono
  have hramp := ramp_column_eq (H := T.height) (col := T.line) (b := hintDelta T) (s := a)
    (fun i hi => (hΔ i hi).1) (sub_eq_zero.mp hok.first_line)
    (fun i _ => by simp [hintDelta])
  refine ⟨R, hR1, hRN, hre, hramp, ?_, ?_⟩
  · rcases prefix_end (g₁ := fun i => 1 - hintDelta T i) (g₂ := fun i => 1 - T.last i)
      hR1 hRN hre hok.h9 hok.h9last with ⟨hlt, h⟩ | ⟨h1, h⟩
    · have hd : hintDelta T (R - 1) = 1 := (sub_eq_zero.mp h).symm
      exact (hΔ (R - 1) (by omega)).2 (by rw [hd]; exact one_ne_zero)
    · rw [← h1] at h; exact (sub_eq_zero.mp h).symm
  · have hline : T.line (R - 1) = (b : F) := by
      rcases prefix_end (g₁ := fun i => T.line i - (b : F)) (g₂ := fun i => T.line i - (b : F))
        hR1 hRN hre hok.h9line hok.h9lineLast with ⟨-, h⟩ | ⟨h1, h⟩
      · exact sub_eq_zero.mp h
      · rw [← h1] at h; exact sub_eq_zero.mp h
    obtain ⟨hc, hle⟩ := hramp (R - 1) (by omega)
    rw [hc] at hline
    exact natCast_inj (by omega) (by omega) hline

/-- Two-digit naturals in base `M` are equal digit by digit. -/
theorem digits_inj {x y v w M : ℕ} (hv : v < M) (hw : w < M) (h : x * M + v = y * M + w) :
    x = y ∧ v = w := by
  rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
  · exfalso
    have : (x + 1) * M ≤ y * M := Nat.mul_le_mul_right M hxy
    rw [add_mul, one_mul] at this
    omega
  · subst hxy; omega
  · exfalso
    have : (y + 1) * M ≤ x * M := Nat.mul_le_mul_right M hxy
    rw [add_mul, one_mul] at this
    omega

/-- The copy key: `#Δ` before the row, in base `N + 1`, followed by `hidx`. -/
def hintKey (T : HintTable) (i : ℕ) : ℕ :=
  stepCount (hintDelta T) i * (T.height + 1) + (T.hidx i).val

/-- **A hint copy is a block.**  The real rows sharing `(line, hidx)` with a real row `r0`
are an interval `[s, t]`; along it `pos` runs `1, 2, …`, `last` is `1` exactly on the last
row, `h` is constant, and its first row follows a copy-final row (or is row `0`). -/
theorem hint_copy_block (hok : HintOK T (a : F) (b : F))
    (hN : T.height ≤ 2 ^ 32) (hab : a ≤ b) (hb : b < 2 ^ 29)
    {R : ℕ} (hRN : R ≤ T.height)
    (hre : ∀ i, i < T.height → ((T.isReal i = 1 ↔ i < R) ∧ (R ≤ i → T.isReal i = 0)))
    (hramp : ∀ i, i < T.height → T.line i = ((a + stepCount (hintDelta T) i : ℕ) : F) ∧
        stepCount (hintDelta T) i ≤ i)
    (hlast : T.last (R - 1) = 1) {r0 : ℕ} (hr0 : r0 < R) :
    ∃ s t, s ≤ r0 ∧ r0 ≤ t ∧ t < R ∧
      (∀ r, r < T.height → ((T.isReal r = 1 ∧ T.line r = T.line r0 ∧ T.hidx r = T.hidx r0) ↔
        s ≤ r ∧ r ≤ t)) ∧
      (∀ q, s + q ≤ t → T.pos (s + q) = ((q + 1 : ℕ) : F)) ∧
      (∀ q, s + q ≤ t → T.last (s + q) = if q = t - s then 1 else 0) ∧
      (∀ r, s ≤ r → r ≤ t → T.h r = T.h s) ∧
      (s = 0 ∨ T.last (s - 1) = 1) := by
  have hp := goldilocks_gt
  have hbit := hint_last_bit hok
  have hΔ := hint_delta_bit hok hN
  have hhidx := hint_hidx hok hN
  have hκ0 : ∀ i, i + 1 < R → T.last i = 0 → hintKey T (i + 1) = hintKey T i := by
    intro i hi hl
    have hd : hintDelta T i = 0 := by
      by_contra hne; rw [(hΔ i (by omega)).2 hne] at hl; exact one_ne_zero hl
    have hx := hok.h1hidx i (by omega)
    rw [hl, sub_zero, one_mul, sub_eq_zero] at hx
    simp only [hintKey, stepCount_succ, hd, ite_eq_right (zero_ne_one (α := F)), add_zero, hx]
  have hκ1 : ∀ i, i + 1 < R → T.last i = 1 → hintKey T i < hintKey T (i + 1) := by
    intro i hi hl
    obtain ⟨hv1, hv2⟩ := hhidx i (by omega)
    have hcast : T.hidx i = (((T.hidx i).val : ℕ) : F) := (ZMod.natCast_zmod_val _).symm
    rcases (hΔ i (by omega)).1 with hd | hd
    · have hs := hok.h8step i (by omega)
      have hd' : T.line (i + 1) - T.line i = 0 := hd
      rw [hl, hd', one_mul, sub_zero, one_mul, sub_sub, sub_eq_zero] at hs
      have hval : (T.hidx (i + 1)).val = (T.hidx i).val + 1 := by
        rw [hs]
        conv_lhs => rw [hcast]
        rw [← Nat.cast_one (R := F), ← Nat.cast_add, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega)]
      simp only [hintKey, stepCount_succ, hd, ite_eq_right (zero_ne_one (α := F)), add_zero, hval]
      omega
    · have hr := hok.h8reset i (by omega)
      have hd' : T.line (i + 1) - T.line i = 1 := hd
      rw [hd', one_mul, sub_eq_zero] at hr
      simp only [hintKey, stepCount_succ, hd, ite_eq_left, hr, val_one']
      rw [add_mul, one_mul]
      have : (T.hidx i).val < T.height + 1 := by omega
      omega
  obtain ⟨s, t, hs, ht, htR, hiff, hpos, hlst, hsc⟩ :=
    block_rows (e := T.last) (pos := T.pos) (κ := hintKey T) hRN hbit hlast hκ0 hκ1
      (sub_eq_zero.mp hok.first_pos)
      (fun i hi h => by have := hok.h2reset i hi; rw [h, one_mul] at this
                        exact sub_eq_zero.mp this)
      (fun i hi h => by
        have := hok.h2step i hi
        rw [h, sub_zero, one_mul] at this
        linear_combination this)
      hr0
  have hzero : ∀ r, s ≤ r → r < t → T.last r = 0 := by
    intro r h1 h2
    have := hlst (r - s) (by omega)
    rwa [show s + (r - s) = r by omega, ite_eq_right (by omega)] at this
  -- `(line, hidx)` agree exactly when the key does
  have hkey : ∀ r, r < T.height → (T.line r = T.line r0 ∧ T.hidx r = T.hidx r0 ↔
      hintKey T r = hintKey T r0) := by
    intro r hr
    obtain ⟨hc, hle⟩ := hramp r hr
    obtain ⟨hc0, hle0⟩ := hramp r0 (by omega)
    have hv := hhidx r hr
    have hv0 := hhidx r0 (by omega)
    constructor
    · rintro ⟨hl, hx⟩
      rw [hc, hc0] at hl
      have := natCast_inj (by omega) (by omega) hl
      simp only [hintKey, hx]
      rw [show stepCount (hintDelta T) r = stepCount (hintDelta T) r0 by omega]
    · intro hk
      obtain ⟨h1, h2⟩ := digits_inj (M := T.height + 1) (by omega) (by omega) hk
      refine ⟨by rw [hc, hc0, h1], ?_⟩
      rw [← ZMod.natCast_zmod_val (T.hidx r), ← ZMod.natCast_zmod_val (T.hidx r0), h2]
  refine ⟨s, t, hs, ht, htR, fun r hr => ⟨fun ⟨hreal, hl, hx⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩,
    hpos, hlst, const_in_block hzero fun r _ hr => hok.h1h r (by omega), hsc⟩
  · have hrR : r < R := (hre r hr).1.1 hreal
    exact (hiff r hrR).1 ((hkey r hr).1 ⟨hl, hx⟩)
  · have hrR : r < R := by omega
    exact ⟨(hre r hr).1.2 hrR, (hkey r hr).2 ((hiff r hrR).2 ⟨h1, h2⟩)⟩

/-- **A copy has exactly one unit row** (H4).  On a block `[s, t]` of real rows opened after a
copy-final row (or at row `0`), with `last` only on its last row: `seen` starts at
`is_unit`, accumulates `is_unit`, ends at `1`, and is a bit throughout — so exactly one row
of the block has `is_unit = 1`. -/
theorem hint_unit_unique (hok : HintOK T (a : F) (b : F)) {s t : ℕ} (htN : t < T.height)
    (hreal : ∀ r, s ≤ r → r ≤ t → T.isReal r = 1)
    (hzero : ∀ r, s ≤ r → r < t → T.last r = 0) (hlt : T.last t = 1)
    (hsc : s = 0 ∨ T.last (s - 1) = 1) (hst : s ≤ t) :
    ∃ u, s ≤ u ∧ u ≤ t ∧ T.isUnit u = 1 ∧
      ∀ r, s ≤ r → r ≤ t → T.isUnit r = 1 → r = u := by
  have hub : ∀ r, r < T.height → T.isUnit r = 0 ∨ T.isUnit r = 1 :=
    fun r hr => bit_of_bool (hok.bool_isUnit r hr)
  have hsb : ∀ r, r < T.height → T.seen r = 0 ∨ T.seen r = 1 :=
    fun r hr => bit_of_bool (hok.bool_seen r hr)
  have hseen0 : T.seen s = T.isUnit s := by
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · subst h0; exact sub_eq_zero.mp hok.first_seen
    · have h : T.last (s - 1) = 1 := hsc.resolve_left (by omega)
      have := hok.h4 (s - 1) (by omega)
      rw [show s - 1 + 1 = s by omega, hreal s le_rfl hst, h, one_mul, sub_self, zero_mul,
        sub_zero, sub_eq_zero] at this
      exact this
  have hstep : ∀ r, s ≤ r → r < t → T.seen (r + 1) = T.seen r + T.isUnit (r + 1) := by
    intro r h1 h2
    have := hok.h4 r (by omega)
    rw [hreal (r + 1) (by omega) (by omega), hzero r h1 h2, one_mul, sub_zero, one_mul,
      sub_sub, sub_eq_zero] at this
    exact this
  -- invariant along the block
  have inv : ∀ q, s + q ≤ t →
      (T.seen (s + q) = 0 ∧ ∀ r, s ≤ r → r ≤ s + q → T.isUnit r = 0) ∨
      (T.seen (s + q) = 1 ∧ ∃ u, s ≤ u ∧ u ≤ s + q ∧ T.isUnit u = 1 ∧
        ∀ r, s ≤ r → r ≤ s + q → T.isUnit r = 1 → r = u) := by
    intro q
    induction q with
    | zero =>
        intro _
        rcases hub s (by omega) with h | h
        · left
          refine ⟨by rw [add_zero, hseen0, h], fun r h1 h2 => ?_⟩
          rw [show r = s by omega, h]
        · right
          refine ⟨by rw [add_zero, hseen0, h], s, le_rfl, by omega, h, fun r h1 h2 _ => ?_⟩
          omega
    | succ q ih =>
        intro hq
        have hs1 := hstep (s + q) (by omega) (by omega)
        rw [← add_assoc]
        rcases ih (by omega) with ⟨h0, hall⟩ | ⟨h1, u, hu1, hu2, huu, huniq⟩
        · rw [h0, zero_add] at hs1
          rcases hub (s + q + 1) (by omega) with h | h
          · left
            refine ⟨by rw [hs1, h], fun r hr1 hr2 => ?_⟩
            rcases Nat.lt_or_ge r (s + q + 1) with hlt' | hge
            · exact hall r hr1 (by omega)
            · rw [show r = s + q + 1 by omega, h]
          · right
            refine ⟨by rw [hs1, h], s + q + 1, by omega, le_rfl, h, fun r hr1 hr2 hru => ?_⟩
            rcases Nat.lt_or_ge r (s + q + 1) with hlt' | hge
            · rw [hall r hr1 (by omega)] at hru; exact absurd hru zero_ne_one
            · omega
        · rw [h1] at hs1
          have hz : T.isUnit (s + q + 1) = 0 :=
            bit_add_one (hub (s + q + 1) (by omega)) (hs1 ▸ hsb (s + q + 1) (by omega))
          right
          refine ⟨by rw [hs1, hz, add_zero], u, hu1, by omega, huu, fun r hr1 hr2 hru => ?_⟩
          rcases Nat.lt_or_ge r (s + q + 1) with hlt' | hge
          · exact huniq r hr1 (by omega) hru
          · rw [show r = s + q + 1 by omega, hz] at hru; exact absurd hru zero_ne_one
  have hfin := hok.h4last t htN
  rw [hlt, one_mul, sub_eq_zero] at hfin
  rcases inv (t - s) (by omega) with ⟨h0, -⟩ | ⟨-, u, hu1, hu2, huu, huniq⟩
  · rw [show s + (t - s) = t by omega, hfin] at h0; exact absurd h0 one_ne_zero
  · exact ⟨u, hu1, by omega, huu, fun r h1 h2 h3 => huniq r h1 (by omega) h3⟩

end Soundness.V4.Analysis
