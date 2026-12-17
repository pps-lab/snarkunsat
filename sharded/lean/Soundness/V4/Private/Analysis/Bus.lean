import Soundness.V4.Private.Analysis.Layout
import Soundness.V4.Analysis.BusProvider

/-!
# A consumed tuple is provided by a row (private model)

`Soundness.V4.Analysis.BusProvider` restated for `ValidPrivTrace`: every consumer
multiplicity is a bit (on `T_conflict`'s MEM lookup, the constant `1`), so the consumed sum
of a tuple is the cast of a natural count below `Σ queryWeight < p`, positive as soon as one
row consumes; balance hands the tuple to a provider row with non-zero multiplicity, and the
gates (D5's `use`, H6/H7) say which rows those are.
-/

namespace Soundness.V4.Private.Analysis

open Soundness.Model (F goldilocks Formula)
open Soundness.V4.Model
open Soundness.V4.Private
open Soundness.V4.Analysis (bit_of_bool fcount_bits exists_row_of_fcount_ne_zero
  sum_cast_ne_zero exists_shard_of_balanced)

variable {m n : ℕ} {Φ : Formula} {tr : PrivTrace}

theorem sum_le_bound (hv : ValidPrivTrace m n Φ tr) {c : ℕ → ℕ}
    (hc : ∀ k, k < tr.numSegs → c k ≤ (tr.seg k).queryWeight) :
    ∑ k ∈ Finset.range tr.numSegs, c k < goldilocks :=
  lt_of_le_of_lt (Finset.sum_le_sum fun k hk => hc k (Finset.mem_range.mp hk)) hv.multBound

/-- What a COPY provider is: a `T_input` row, or a real `T_derived` row. -/
def CopyProv (tr : PrivTrace) (t : F × F × F × F) : Prop :=
  (∃ k, k < tr.numSegs ∧ ∃ T, (tr.seg k).input = some T ∧
      ∃ i, i < T.height ∧ (T.id i, T.pos i, T.lit i, T.isLast i) = t) ∨
    (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).derived.height ∧
      (tr.seg k).derived.isReal i = 1 ∧
      ((tr.seg k).derived.id i, (tr.seg k).derived.pos i, (tr.seg k).derived.lit i,
        (tr.seg k).derived.isLast i) = t)

/-- **COPY.** -/
theorem copy_provider (hv : ValidPrivTrace m n Φ tr) {t : F × F × F × F} {k0 : ℕ}
    (hk0 : k0 < tr.numSegs)
    (hcons : (∃ r, r < (tr.seg k0).hint.height ∧ (tr.seg k0).hint.isReal r = 1 ∧
        ((tr.seg k0).hint.h r, (tr.seg k0).hint.pos r, (tr.seg k0).hint.lit r,
          (tr.seg k0).hint.last r) = t) ∨
      (∃ r, r < (tr.seg k0).conflict.height ∧ (tr.seg k0).conflict.isReal r = 1 ∧
        ((tr.seg k0).conflict.h r, (tr.seg k0).conflict.pos r, (tr.seg k0).conflict.lit r,
          (tr.seg k0).conflict.last r) = t)) :
    CopyProv tr t := by
  have hcount : ∀ k, ∃ c : ℕ, k < tr.numSegs → (tr.seg k).copyConsume t = (c : F) ∧
      c ≤ (tr.seg k).queryWeight ∧ (k = k0 → 1 ≤ c) := by
    intro k
    by_cases hk : k < tr.numSegs
    · obtain ⟨c1, h1, h1le, h1pos⟩ := fcount_bits (tup := fun i => ((tr.seg k).hint.h i,
        (tr.seg k).hint.pos i, (tr.seg k).hint.lit i, (tr.seg k).hint.last i))
        (fun i hi => bit_of_bool ((hv.hintOK k hk).bool_isReal i hi)) t
      obtain ⟨c2, h2, h2le, h2pos⟩ := fcount_bits (tup := fun i => ((tr.seg k).conflict.h i,
        (tr.seg k).conflict.pos i, (tr.seg k).conflict.lit i, (tr.seg k).conflict.last i))
        (fun i hi => bit_of_bool ((hv.conflictOK k hk).bool_isReal i hi)) t
      refine ⟨c1 + c2, fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [Segment.copyConsume, h1, h2, Nat.cast_add]
      · unfold Segment.queryWeight; omega
      · rintro rfl
        rcases hcons with ⟨r, hr, hre, ht⟩ | ⟨r, hr, hre, ht⟩
        · have := h1pos r hr ht hre; omega
        · have := h2pos r hr ht hre; omega
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hcount
  have hne := sum_cast_ne_zero (fun k hk => (hc k hk).1)
    (sum_le_bound hv fun k hk => (hc k hk).2.1) hk0 ((hc k0 hk0).2.2 rfl)
  obtain ⟨k, hk, hprov⟩ := exists_shard_of_balanced hv.copyBalanced hne
  rw [Segment.copyProvide] at hprov
  by_cases hd : fcount (tr.seg k).derived.height (fun i => ((tr.seg k).derived.id i,
      (tr.seg k).derived.pos i, (tr.seg k).derived.lit i, (tr.seg k).derived.isLast i))
      (tr.seg k).derived.use t = 0
  · rw [hd, add_zero] at hprov
    left
    cases hin : (tr.seg k).input with
    | none => rw [hin] at hprov; exact absurd rfl hprov
    | some T =>
        rw [hin] at hprov
        obtain ⟨i, hi, ht, -⟩ :=
          exists_row_of_fcount_ne_zero (show T.copyProvide t ≠ 0 from hprov)
        exact ⟨k, hk, T, hin, i, hi, ht⟩
  · right
    obtain ⟨i, hi, ht, hu⟩ := exists_row_of_fcount_ne_zero hd
    refine ⟨k, hk, i, hi, ?_, ht⟩
    have := (hv.derivedOK k hk).d5use i hi
    rcases mul_eq_zero.mp this with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h hu

/-- **MEM.**  A non-unit row of `T_hint` or any row of `T_conflict` consuming `t` makes some
`T_derived` row (real or not) provide it with non-zero `mult`, or some real unit row of
`T_hint` provide it. -/
theorem mem_provider (hv : ValidPrivTrace m n Φ tr) {t : F × F × F × F} {k0 : ℕ}
    (hk0 : k0 < tr.numSegs)
    (hcons : (∃ r, r < (tr.seg k0).hint.height ∧ (tr.seg k0).hint.isUnit r = 0 ∧
        ((tr.seg k0).hint.line r, (tr.seg k0).hint.sU r, (tr.seg k0).hint.lit r,
          (tr.seg k0).hint.isReal r) = t) ∨
      (∃ r, r < (tr.seg k0).conflict.height ∧
        ((tr.seg k0).conflict.line r, (tr.seg k0).conflict.sU r,
          (tr.seg k0).conflict.lit r, (tr.seg k0).conflict.isReal r) = t)) :
    (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).derived.height ∧
      ((tr.seg k).derived.id i + (tr.seg k).isFinal * (1 - (tr.seg k).derived.isReal i),
        (0 : F), (tr.seg k).derived.lit i, (tr.seg k).derived.isReal i) = t) ∨
    (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).hint.height ∧
      (tr.seg k).hint.isReal i = 1 ∧ (tr.seg k).hint.isUnit i = 1 ∧
      ((tr.seg k).hint.line i, (tr.seg k).hint.hidx i, -(tr.seg k).hint.lit i,
        (tr.seg k).hint.isReal i) = t) := by
  have hcount : ∀ k, ∃ c : ℕ, k < tr.numSegs → memConsumeP (tr.seg k) t = (c : F) ∧
      c ≤ (tr.seg k).queryWeight ∧ (k = k0 → 1 ≤ c) := by
    intro k
    by_cases hk : k < tr.numSegs
    · obtain ⟨c1, h1, h1le, h1pos⟩ := fcount_bits (tup := fun i => ((tr.seg k).hint.line i,
        (tr.seg k).hint.sU i, (tr.seg k).hint.lit i, (tr.seg k).hint.isReal i))
        (w := fun i => 1 - (tr.seg k).hint.isUnit i)
        (fun i hi => by
          rcases bit_of_bool ((hv.hintOK k hk).bool_isUnit i hi) with h | h
          · right; rw [h, sub_zero]
          · left; rw [h, sub_self]) t
      obtain ⟨c2, h2, h2le, h2pos⟩ := fcount_bits (tup := fun i =>
        ((tr.seg k).conflict.line i, (tr.seg k).conflict.sU i, (tr.seg k).conflict.lit i,
          (tr.seg k).conflict.isReal i)) (w := fun _ => (1 : F)) (fun _ _ => Or.inr rfl) t
      refine ⟨c1 + c2, fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [memConsumeP, h1, h2, Nat.cast_add]
      · unfold Segment.queryWeight; omega
      · rintro rfl
        rcases hcons with ⟨r, hr, hu, ht⟩ | ⟨r, hr, ht⟩
        · have := h1pos r hr ht (by rw [hu, sub_zero]); omega
        · have := h2pos r hr ht rfl; omega
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hcount
  have hne := sum_cast_ne_zero (fun k hk => (hc k hk).1)
    (sum_le_bound hv fun k hk => (hc k hk).2.1) hk0 ((hc k0 hk0).2.2 rfl)
  obtain ⟨k, hk, hprov⟩ := exists_shard_of_balanced hv.memBalanced hne
  rw [memProvideP] at hprov
  by_cases hd : fcount (tr.seg k).derived.height (fun i => ((tr.seg k).derived.id i +
      (tr.seg k).isFinal * (1 - (tr.seg k).derived.isReal i), (0 : F),
      (tr.seg k).derived.lit i, (tr.seg k).derived.isReal i)) (tr.seg k).derived.mult t = 0
  · rw [hd, zero_add] at hprov
    right
    obtain ⟨i, hi, ht, hm⟩ := exists_row_of_fcount_ne_zero hprov
    refine ⟨k, hk, i, hi, ?_, ?_, ht⟩
    · rcases mul_eq_zero.mp ((hv.hintOK k hk).h6mult i hi) with h | h
      · exact (sub_eq_zero.mp h).symm
      · exact absurd h hm
    · rcases mul_eq_zero.mp ((hv.hintOK k hk).h7 i hi) with h | h
      · exact (sub_eq_zero.mp h).symm
      · exact absurd h hm
  · left
    obtain ⟨i, hi, ht, -⟩ := exists_row_of_fcount_ne_zero hd
    exact ⟨k, hk, i, hi, ht⟩

/-- **MEM, real tuples.**  A real consumer's tuple `(j, s, x, 1)` is a clause literal of a
real `T_derived` row of id `j`, or the negated literal of a real unit row of `T_hint` of line
`j` and unit index `s`. -/
theorem mem_real (hv : ValidPrivTrace m n Φ tr) {j s x : F} {k0 : ℕ}
    (hk0 : k0 < tr.numSegs)
    (hcons : (∃ r, r < (tr.seg k0).hint.height ∧ (tr.seg k0).hint.isUnit r = 0 ∧
        (tr.seg k0).hint.isReal r = 1 ∧ (tr.seg k0).hint.line r = j ∧
        (tr.seg k0).hint.sU r = s ∧ (tr.seg k0).hint.lit r = x) ∨
      (∃ r, r < (tr.seg k0).conflict.height ∧ (tr.seg k0).conflict.isReal r = 1 ∧
        (tr.seg k0).conflict.line r = j ∧ (tr.seg k0).conflict.sU r = s ∧
        (tr.seg k0).conflict.lit r = x)) :
    (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).derived.height ∧
      (tr.seg k).derived.isReal i = 1 ∧ (tr.seg k).derived.id i = j ∧
      (tr.seg k).derived.lit i = x) ∨
    (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).hint.height ∧
      (tr.seg k).hint.isReal i = 1 ∧ (tr.seg k).hint.isUnit i = 1 ∧
      (tr.seg k).hint.line i = j ∧ (tr.seg k).hint.hidx i = s ∧
      -(tr.seg k).hint.lit i = x) := by
  have h := mem_provider hv (t := (j, s, x, 1)) hk0 (by
    rcases hcons with ⟨r, hr, hu, hre, h1, h2, h3⟩ | ⟨r, hr, hre, h1, h2, h3⟩
    · exact Or.inl ⟨r, hr, hu, by rw [h1, h2, h3, hre]⟩
    · exact Or.inr ⟨r, hr, by rw [h1, h2, h3, hre]⟩)
  rcases h with ⟨k, hk, i, hi, ht⟩ | ⟨k, hk, i, hi, hre, hu, ht⟩
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨h1, -, h3, h4⟩ := ht
    rw [h4, sub_self, mul_zero, add_zero] at h1
    exact Or.inl ⟨k, hk, i, hi, h4, h1, h3⟩
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨h1, h2, h3, -⟩ := ht
    exact Or.inr ⟨k, hk, i, hi, hre, hu, h1, h2, h3⟩

/-- **MEM, padding tuples.**  A `T_conflict` padding row's lookup `(a, s, x, 0)` is answered
only by a padding row of `T_derived`, with `id + is_final = a`. -/
theorem mem_pad (hv : ValidPrivTrace m n Φ tr) {k0 r : ℕ} (hk0 : k0 < tr.numSegs)
    (hr : r < (tr.seg k0).conflict.height) (hre : (tr.seg k0).conflict.isReal r = 0) :
    ∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).derived.height ∧
      (tr.seg k).derived.isReal i = 0 ∧
      (tr.seg k).derived.id i + (tr.seg k).isFinal = (tr.seg k0).conflict.line r := by
  have h := mem_provider hv hk0 (Or.inr ⟨r, hr, rfl⟩)
  rcases h with ⟨k, hk, i, hi, ht⟩ | ⟨k, hk, i, hi, hre', hu, ht⟩
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨h1, -, -, h4⟩ := ht
    rw [h4, hre, sub_zero, mul_one] at h1
    exact ⟨k, hk, i, hi, h4.trans hre, h1⟩
  · simp only [Prod.mk.injEq] at ht
    rw [hre', hre] at ht
    exact absurd ht.2.2.2 one_ne_zero

/-- **RANGE.** -/
theorem rng_provider (hv : ValidPrivTrace m n Φ tr) {x : F} {k0 : ℕ}
    (hk0 : k0 < tr.numSegs)
    (hcons : (∃ r, r < (tr.seg k0).hint.height ∧ (tr.seg k0).hint.isReal r = 1 ∧
        (tr.seg k0).hint.hidx r - 1 - (tr.seg k0).hint.sU r = x) ∨
      (∃ r, r < (tr.seg k0).hint.height ∧
        (tr.seg k0).hint.isUnit r * (tr.seg k0).hint.isReal r = 1 ∧
        (tr.seg k0).hint.line r - 1 - (tr.seg k0).hint.h r -
          1048576 * ((tr.seg k0).hint.hidx r - 1 - (tr.seg k0).hint.sU r) = x) ∨
      (∃ r, r < (tr.seg k0).conflict.height ∧ (tr.seg k0).conflict.last r = 1 ∧
        (tr.seg k0).conflict.hi r = x) ∨
      (∃ r, r < (tr.seg k0).conflict.height ∧ (tr.seg k0).conflict.last r = 1 ∧
        (tr.seg k0).conflict.line r - 1 - (tr.seg k0).conflict.h r -
          1048576 * (tr.seg k0).conflict.hi r = x)) :
    ∃ v : ℕ, v < 2 ^ 20 ∧ x = (v : F) := by
  have hcount : ∀ k, ∃ c : ℕ, k < tr.numSegs → (tr.seg k).rngConsume x = (c : F) ∧
      c ≤ (tr.seg k).queryWeight ∧ (k = k0 → 1 ≤ c) := by
    intro k
    by_cases hk : k < tr.numSegs
    · have hreal := fun i hi => bit_of_bool ((hv.hintOK k hk).bool_isReal i hi)
      have hunit := fun i hi => bit_of_bool ((hv.hintOK k hk).bool_isUnit i hi)
      have hlast := fun i hi => bit_of_bool ((hv.conflictOK k hk).bool_last i hi)
      obtain ⟨c1, h1, h1le, h1pos⟩ := fcount_bits
        (tup := fun i => (tr.seg k).hint.hidx i - 1 - (tr.seg k).hint.sU i) hreal x
      obtain ⟨c2, h2, h2le, h2pos⟩ := fcount_bits
        (tup := fun i => (tr.seg k).hint.line i - 1 - (tr.seg k).hint.h i -
          1048576 * ((tr.seg k).hint.hidx i - 1 - (tr.seg k).hint.sU i))
        (w := fun i => (tr.seg k).hint.isUnit i * (tr.seg k).hint.isReal i)
        (fun i hi => by
          rcases hunit i hi with h | h <;> rcases hreal i hi with h' | h' <;> simp [h, h']) x
      obtain ⟨c3, h3, h3le, h3pos⟩ := fcount_bits (tup := (tr.seg k).conflict.hi) hlast x
      obtain ⟨c4, h4, h4le, h4pos⟩ := fcount_bits
        (tup := fun i => (tr.seg k).conflict.line i - 1 - (tr.seg k).conflict.h i -
          1048576 * (tr.seg k).conflict.hi i) hlast x
      refine ⟨c1 + c2 + c3 + c4, fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [Segment.rngConsume, h1, h2, h3, h4]; push_cast; ring
      · unfold Segment.queryWeight; omega
      · rintro rfl
        rcases hcons with ⟨r, hr, hw, ht⟩ | ⟨r, hr, hw, ht⟩ | ⟨r, hr, hw, ht⟩ | ⟨r, hr, hw, ht⟩
        · have := h1pos r hr ht hw; omega
        · have := h2pos r hr ht hw; omega
        · have := h3pos r hr ht hw; omega
        · have := h4pos r hr ht hw; omega
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hcount
  have hne := sum_cast_ne_zero (fun k hk => (hc k hk).1)
    (sum_le_bound hv fun k hk => (hc k hk).2.1) hk0 ((hc k0 hk0).2.2 rfl)
  obtain ⟨k, hk, hprov⟩ := exists_shard_of_balanced hv.rngBalanced hne
  obtain ⟨i, hi, ht, -⟩ :=
    exists_row_of_fcount_ne_zero (show (tr.seg k).rngProvide x ≠ 0 from hprov)
  obtain ⟨hh, hval⟩ := hv.rngRange k hk
  rw [hh] at hi
  exact ⟨i, hi, by rw [← ht, hval i hi]⟩

end Soundness.V4.Private.Analysis
