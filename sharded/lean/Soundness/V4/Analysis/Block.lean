import Soundness.V4.Analysis.Basic

/-!
# Level sets of a block key are blocks

The read-off selects rows by the value of a column — `id` in `T_derived`, `line` in
`T_conflict`, `(line, hidx)` in `T_hint` — and the arguments need each selection to be one
*block*: an interval `[s, t]` of the real region, closed by its last row and opened right
after a closing row (or at row `0`).  All three are instances of one fact about a natural
key `κ` and a column of closing flags `e`: if `κ` is unchanged across a non-closing row and
strictly increases across a closing one, then every level set of `κ` is such a block.

The keys are supplied by the per-table files: `#is_last` before the row (`T_derived`),
`#last` (`T_conflict`), `#Δ` (the lines of `T_hint`) and `#Δ · (height + 1) + hidx` (its
copies).  No trace, field arithmetic or AIR content enters here: `e` is only ever compared
with `0` and `1`.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F)

variable {R : ℕ} {e : ℕ → F} {κ : ℕ → ℕ}

/-- A block key is monotone on `[0, R)`. -/
theorem key_mono (he : ∀ i, i + 1 < R → e i = 0 ∨ e i = 1)
    (hκ0 : ∀ i, i + 1 < R → e i = 0 → κ (i + 1) = κ i)
    (hκ1 : ∀ i, i + 1 < R → e i = 1 → κ i < κ (i + 1)) :
    ∀ i j, i ≤ j → j < R → κ i ≤ κ j := by
  intro i j hij hj
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · have h1 := ih (by omega) (by omega)
        rcases he j hj with h | h
        · rw [hκ0 j hj h]; exact h1
        · exact le_trans h1 (le_of_lt (hκ1 j hj h))
      · have : i = j + 1 := by omega
        subst this; exact le_rfl

/-- **Level sets of a block key.**  The rows of `[0, R)` carrying the key of `r0` are an
interval `[s, t] ∋ r0`; no row inside it closes, its last row closes unless it is the last
row of the region, and its first row follows a closing row unless it is row `0`. -/
theorem block_of_key (he : ∀ i, i + 1 < R → e i = 0 ∨ e i = 1)
    (hκ0 : ∀ i, i + 1 < R → e i = 0 → κ (i + 1) = κ i)
    (hκ1 : ∀ i, i + 1 < R → e i = 1 → κ i < κ (i + 1))
    {r0 : ℕ} (hr0 : r0 < R) :
    ∃ s t, s ≤ r0 ∧ r0 ≤ t ∧ t < R ∧
      (∀ r, r < R → (κ r = κ r0 ↔ s ≤ r ∧ r ≤ t)) ∧
      (t + 1 < R → e t = 1) ∧ (∀ r, s ≤ r → r < t → e r = 0) ∧ (0 < s → e (s - 1) = 1) := by
  classical
  have hmono := key_mono he hκ0 hκ1
  -- the end of the block: the first closing row at or after `r0`
  have hexT : ∃ d, r0 + d + 1 = R ∨ (r0 + d + 1 < R ∧ e (r0 + d) = 1) :=
    ⟨R - 1 - r0, Or.inl (by omega)⟩
  set d0 := Nat.find hexT with hd0
  have hT : r0 + d0 + 1 = R ∨ (r0 + d0 + 1 < R ∧ e (r0 + d0) = 1) := Nat.find_spec hexT
  have hTmin : ∀ d, d < d0 → ¬ (r0 + d + 1 = R ∨ (r0 + d + 1 < R ∧ e (r0 + d) = 1)) :=
    fun d hd => Nat.find_min hexT hd
  have hd0R : r0 + d0 + 1 ≤ R := by rcases hT with h | h <;> omega
  have hTzero : ∀ d, d < d0 → e (r0 + d) = 0 := by
    intro d hd
    have h := hTmin d hd
    rcases he (r0 + d) (by omega) with h' | h'
    · exact h'
    · exact absurd (Or.inr ⟨by omega, h'⟩) h
  -- the start of the block: right after the last closing row before `r0`
  have hexS : ∃ d, d = r0 ∨ (d < r0 ∧ e (r0 - d - 1) = 1) := ⟨r0, Or.inl rfl⟩
  set d1 := Nat.find hexS with hd1
  have hS : d1 = r0 ∨ (d1 < r0 ∧ e (r0 - d1 - 1) = 1) := Nat.find_spec hexS
  have hSmin : ∀ d, d < d1 → ¬ (d = r0 ∨ (d < r0 ∧ e (r0 - d - 1) = 1)) :=
    fun d hd => Nat.find_min hexS hd
  have hd1r : d1 ≤ r0 := by rcases hS with h | h <;> omega
  have hSzero : ∀ d, d < d1 → e (r0 - d - 1) = 0 := by
    intro d hd
    have h := hSmin d hd
    have hdr : d < r0 := by
      by_contra hc
      exact h (Or.inl (by omega))
    rcases he (r0 - d - 1) (by omega) with h' | h'
    · exact h'
    · exact absurd (Or.inr ⟨hdr, h'⟩) h
  set s := r0 - d1
  set t := r0 + d0
  -- no closing row inside `[s, t)`
  have hzero : ∀ r, s ≤ r → r < t → e r = 0 := by
    intro r hsr hrt
    rcases Nat.lt_or_ge r r0 with h | h
    · have := hSzero (r0 - r - 1) (by omega)
      rwa [show r0 - (r0 - r - 1) - 1 = r by omega] at this
    · have := hTzero (r - r0) (by omega)
      rwa [show r0 + (r - r0) = r by omega] at this
  -- so the key is constant on `[s, t]`
  have hconst : ∀ q, s + q ≤ t → κ (s + q) = κ s := by
    intro q
    induction q with
    | zero => intro _; rfl
    | succ q ih =>
        intro hq
        rw [← add_assoc, hκ0 (s + q) (by omega) (hzero (s + q) (by omega) (by omega))]
        exact ih (by omega)
  have hκr0 : κ r0 = κ s := by
    have := hconst (r0 - s) (by omega)
    rwa [show s + (r0 - s) = r0 by omega] at this
  have htclose : t + 1 < R → e t = 1 := by
    intro h
    rcases hT with h' | h'
    · omega
    · exact h'.2
  have hsclose : 0 < s → e (s - 1) = 1 := by
    intro h
    rcases hS with h' | h'
    · omega
    · rw [show s - 1 = r0 - d1 - 1 by omega]; exact h'.2
  refine ⟨s, t, by omega, by omega, by omega, fun r hr => ⟨fun hκ => ?_, fun ⟨h1, h2⟩ => ?_⟩,
    htclose, hzero, hsclose⟩
  · by_contra hout
    rcases Nat.lt_or_ge r s with hlt | hge
    · -- before the block: strictly smaller key
      have h1 := hmono r (s - 1) (by omega) (by omega)
      have h2 := hκ1 (s - 1) (by omega) (hsclose (by omega))
      rw [show s - 1 + 1 = s by omega] at h2
      omega
    · -- after the block: strictly larger key
      have hrt : t < r := by omega
      have h1 := hκ1 t (by omega) (htclose (by omega))
      have h2 := hmono (t + 1) r (by omega) hr
      have h3 := hconst (t - s) (by omega)
      rw [show s + (t - s) = t by omega] at h3
      omega
  · have := hconst (r - s) (by omega)
    rw [show s + (r - s) = r by omega] at this
    rw [this, hκr0]

/-- **A column ramps inside a block.**  If no row of `[s, t)` closes, `pos s = 1` and
`pos` steps by one across every non-closing row, then `pos (s + q) = q + 1`. -/
theorem ramp_in_block {pos : ℕ → F} {s t : ℕ} (hzero : ∀ r, s ≤ r → r < t → e r = 0)
    (hstep : ∀ r, s ≤ r → r < t → e r = 0 → pos (r + 1) = pos r + 1) (hs : pos s = 1) :
    ∀ q, s + q ≤ t → pos (s + q) = ((q + 1 : ℕ) : F) := by
  intro q
  induction q with
  | zero => intro _; simpa using hs
  | succ q ih =>
      intro hq
      rw [← add_assoc, hstep (s + q) (by omega) (by omega) (hzero _ (by omega) (by omega)),
        ih (by omega)]
      push_cast; ring

/-- **A column is constant inside a block** when it can only change across a closing
row: `(1 - e r) · (c (r+1) - c r) = 0`. -/
theorem const_in_block {c : ℕ → F} {s t : ℕ} (hzero : ∀ r, s ≤ r → r < t → e r = 0)
    (hstep : ∀ r, s ≤ r → r < t → (1 - e r) * (c (r + 1) - c r) = 0) :
    ∀ r, s ≤ r → r ≤ t → c r = c s := by
  intro r hsr hrt
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hsr
  induction q with
  | zero => rfl
  | succ q ih =>
      have h := hstep (s + q) (by omega) (by omega)
      rw [hzero (s + q) (by omega) (by omega), sub_zero, one_mul, sub_eq_zero] at h
      rw [← add_assoc, h]
      exact ih (by omega) (by omega)

end Soundness.V4.Analysis
