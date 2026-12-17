import Soundness.V4.Private.Model
import Soundness.V4.Analysis.Basic

/-!
# The private shard layout

Shard `k`'s id range is `[starts k, starts k + step k)`.  These ranges are increasing and
disjoint (`starts_step`), start at `n` (`starts_zero`) and end at or below `2^40`
(`idSpace`).  So a natural in a shard's range names the shard (`shard_unique`), and every id
or line value is below `2^40 + 1 < p`, where the cast to `F` is injective (`cast_inj40`).

Also here: the id-gap check with the `2^40` id space (`lt_of_gap40`, the analogue of
`Soundness.V4.Analysis.lt_of_gap`).
-/

namespace Soundness.V4.Private.Analysis

open Soundness.Model (F goldilocks Formula)
open Soundness.V4.Model
open Soundness.V4.Private
open Soundness.V4.Analysis (goldilocks_gt natCast_inj eq_zero_of_natCast)

variable {m n : ℕ} {Φ : Formula} {tr : PrivTrace}

/-- `is_final` of shard `k`, as a natural number. -/
def finalNat (S k : ℕ) : ℕ := if k + 1 = S then 1 else 0

theorem finalNat_le (S k : ℕ) : finalNat S k ≤ 1 := by unfold finalNat; split_ifs <;> omega

theorem seg_isFinal (hv : ValidPrivTrace m n Φ tr) {k : ℕ} (hk : k < tr.numSegs) :
    (tr.seg k).isFinal = ((finalNat tr.numSegs k : ℕ) : F) := by
  rw [hv.pub_isFinal k hk, finalNat]; split_ifs <;> simp

theorem derived_le_step (s : Segment) : s.derived.height ≤ step s := le_max_left _ _

theorem hint_le_step (s : Segment) : s.hint.height ≤ step s :=
  le_trans (le_max_left _ _) (le_max_right _ _)

theorem conflict_le_step (s : Segment) : s.conflict.height ≤ step s :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- An earlier shard's range ends at or before a later shard starts. -/
theorem starts_mono (hv : ValidPrivTrace m n Φ tr) {k : ℕ} :
    ∀ k', k < k' → k' < tr.numSegs → tr.starts k + step (tr.seg k) ≤ tr.starts k' := by
  intro k' hkk'
  induction k' with
  | zero => omega
  | succ k' ih =>
      intro hk'
      have h1 := hv.starts_step k' hk'
      rcases Nat.lt_or_ge k k' with h | h
      · have := ih h (by omega)
        omega
      · have : k = k' := by omega
        subst this; exact h1

/-- Every shard starts at or after `n`. -/
theorem n_le_starts (hv : ValidPrivTrace m n Φ tr) {k : ℕ} (hk : k < tr.numSegs) :
    n ≤ tr.starts k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rw [hv.starts_zero]
  · have := starts_mono hv k h hk
    rw [hv.starts_zero] at this; omega

/-- Every shard's range ends at or below `2^40`. -/
theorem range_le (hv : ValidPrivTrace m n Φ tr) {k : ℕ} (hk : k < tr.numSegs) :
    tr.starts k + step (tr.seg k) ≤ 2 ^ 40 := by
  have hS := hv.idSpace
  rcases Nat.lt_or_ge k (tr.numSegs - 1) with h | h
  · have := starts_mono hv (tr.numSegs - 1) h (by omega)
    omega
  · rw [show k = tr.numSegs - 1 by omega]; exact hS

theorem n_le_pow40 (hv : ValidPrivTrace m n Φ tr) : n ≤ 2 ^ 40 := by
  have := range_le hv hv.numSegs_pos
  rw [hv.starts_zero] at this; omega

/-- **A natural in a shard's range names the shard.** -/
theorem shard_unique (hv : ValidPrivTrace m n Φ tr) {k k' x : ℕ} (hk : k < tr.numSegs)
    (hk' : k' < tr.numSegs) (h1 : tr.starts k ≤ x) (h2 : x < tr.starts k + step (tr.seg k))
    (h1' : tr.starts k' ≤ x) (h2' : x < tr.starts k' + step (tr.seg k')) : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := starts_mono hv k' h hk'; omega
  · exact h
  · have := starts_mono hv (k := k') k h hk; omega

/-- The cast is injective on ids (with one spare, for `id + is_final`). -/
theorem cast_inj40 {a b : ℕ} (ha : a ≤ 2 ^ 40) (hb : b ≤ 2 ^ 40) (h : (a : F) = (b : F)) :
    a = b := by
  have := goldilocks_gt
  exact natCast_inj (by omega) (by omega) h

/-- **Shard and offset of an id.**  Two casts of in-range ids that agree name the same shard
and offset. -/
theorem shard_of_cast (hv : ValidPrivTrace m n Φ tr) {k k' d d' : ℕ} (hk : k < tr.numSegs)
    (hk' : k' < tr.numSegs) (hd : d < step (tr.seg k)) (hd' : d' < step (tr.seg k'))
    (h : ((tr.starts k + d : ℕ) : F) = ((tr.starts k' + d' : ℕ) : F)) : k = k' ∧ d = d' := by
  have h1 := range_le hv hk
  have h2 := range_le hv hk'
  have he := cast_inj40 (by omega) (by omega) h
  have := shard_unique hv hk hk' (x := tr.starts k + d) (by omega) (by omega) (by omega)
    (by omega)
  subst this
  exact ⟨rfl, by omega⟩

/-- **P1 with the `2^40` id space.**  If `line - 1 - h - 2^20 · hi = lo` in `F` with both
limbs range-checked and both ids below `2^40`, then `h < line`
(`lo + 2^20 · hi + h + 1 - line < 2^20 + 2^40 + 2^40 + 1 < p`). -/
theorem lt_of_gap40 {j c lo hi : ℕ} (hj : j ≤ 2 ^ 40) (hc : c ≤ 2 ^ 40) (hlo : lo < 2 ^ 20)
    (hhi : hi < 2 ^ 20) (h : (j : F) - 1 - (c : F) - 1048576 * (hi : F) = (lo : F)) :
    c < j := by
  by_contra hcj
  have hp := goldilocks_gt
  have hsum : ((lo + 1048576 * hi + (c + 1 - j) : ℕ) : F) = 0 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), ← h]
    push_cast
    ring
  have := eq_zero_of_natCast (by omega) hsum
  omega

end Soundness.V4.Private.Analysis
