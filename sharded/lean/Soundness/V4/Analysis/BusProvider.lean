import Soundness.V4.Model.Valid
import Soundness.V4.Analysis.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A consumed tuple is provided by a row with non-zero multiplicity

The only thing the soundness argument asks of a bus.  It holds under `F`-balance across all
shards together with the cross-shard multiplicity bound, and needs nothing like integer
balance of the free provider multiplicities:

* every consumer multiplicity is a constrained bit (`is_real`, `1 - is_unit`,
  `is_unit · is_real`, `last`), so a shard's consumed sum of a tuple is the cast of a natural
  count of rows, at most the shard's height sum (`fcount_bits`);
* summed over shards, that natural is below `Σ_k queryWeight k < p` (`multBound`), so a single
  consuming row makes the consumed sum a **non-zero** field element (`sum_cast_ne_zero`);
* by balance the provided sum is non-zero, so some shard has some row carrying the tuple
  with non-zero multiplicity (`exists_row_of_fcount_ne_zero`).

Then D5 (`use`, `mult` vanish off the real region of `T_derived`), H6/H7 (`mult` vanishes off
the real unit rows of `T_hint`) say which rows those can be.  These gates are what stop a
shard's pad rows — whose ids/lines are the next shard's `id_start` — from injecting tuples.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F Formula goldilocks)
open Soundness.V4.Model

/-- A sum of bit weights is the cast of a natural count, bounded by the height and positive
when some row carries the tuple with weight `1`. -/
theorem fcount_bits {T : Type} [DecidableEq T] {N : ℕ} {tup : ℕ → T} {w : ℕ → F}
    (hw : ∀ i, i < N → w i = 0 ∨ w i = 1) (t : T) :
    ∃ c : ℕ, fcount N tup w t = (c : F) ∧ c ≤ N ∧
      (∀ i, i < N → tup i = t → w i = 1 → 1 ≤ c) := by
  classical
  refine ⟨∑ i ∈ Finset.range N, if tup i = t ∧ w i = 1 then 1 else 0, ?_, ?_, ?_⟩
  · rw [fcount, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiN := Finset.mem_range.mp hi
    by_cases ht : tup i = t
    · rcases hw i hiN with h | h
      · rw [ite_eq_left ht, ite_eq_right (by rw [h]; exact fun h' => zero_ne_one h'.2), h, Nat.cast_zero]
      · rw [ite_eq_left ht, ite_eq_left ⟨ht, h⟩, h, Nat.cast_one]
    · rw [ite_eq_right ht, ite_eq_right (fun h' => ht h'.1), Nat.cast_zero]
  · calc (∑ i ∈ Finset.range N, if tup i = t ∧ w i = 1 then 1 else 0)
        ≤ ∑ _i ∈ Finset.range N, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
      _ = N := by simp
  · intro i hi ht hwi
    have := Finset.single_le_sum (f := fun i => if tup i = t ∧ w i = 1 then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    simp only [ht, hwi, and_self, ite_true] at this
    exact this

/-- A non-zero multiplicity sum comes from a row. -/
theorem exists_row_of_fcount_ne_zero {T : Type} [DecidableEq T] {N : ℕ} {tup : ℕ → T}
    {mul : ℕ → F} {t : T} (h : fcount N tup mul t ≠ 0) :
    ∃ i, i < N ∧ tup i = t ∧ mul i ≠ 0 := by
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨i, Finset.mem_range.mp hi, ?_, ?_⟩
  · by_contra hc; rw [ite_eq_right hc] at hne; exact hne rfl
  · intro hc; rw [hc] at hne; simp at hne

/-- A sum of casts of naturals whose total is below `p` and positive is non-zero. -/
theorem sum_cast_ne_zero {S : ℕ} {f : ℕ → F} {c : ℕ → ℕ} (hf : ∀ k, k < S → f k = (c k : F))
    (hlt : ∑ k ∈ Finset.range S, c k < goldilocks) {k0 : ℕ} (hk0 : k0 < S) (hpos : 1 ≤ c k0) :
    ∑ k ∈ Finset.range S, f k ≠ 0 := by
  rw [Finset.sum_congr rfl fun k hk => hf k (Finset.mem_range.mp hk), ← Nat.cast_sum]
  have : c k0 ≤ ∑ k ∈ Finset.range S, c k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk0)
  exact natCast_ne_zero (by omega) hlt

/-- Balance turns a non-zero consumed sum into a shard with a non-zero provided sum. -/
theorem exists_shard_of_balanced {T : Type} {S : ℕ} {provide consume : ℕ → T → F}
    (hbal : BusBalanced S provide consume) {t : T}
    (h : ∑ k ∈ Finset.range S, consume k t ≠ 0) : ∃ k, k < S ∧ provide k t ≠ 0 := by
  rw [← hbal t] at h
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨k, Finset.mem_range.mp hk, hne⟩

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- The consumer counts of every bus, summed over shards, stay below the bound. -/
theorem sum_le_bound (hv : ValidShardedTrace m n L Φ tr) {c : ℕ → ℕ}
    (hc : ∀ k, k < tr.numSegs → c k ≤ (tr.seg k).queryWeight) :
    ∑ k ∈ Finset.range tr.numSegs, c k < goldilocks :=
  lt_of_le_of_lt (Finset.sum_le_sum fun k hk => hc k (Finset.mem_range.mp hk)) hv.multBound

/-! ## COPY -/

/-- **COPY.**  A real row of `T_hint` or `T_conflict` consuming `t` on COPY makes some
`T_input` row provide `t` with non-zero `use`, or some *real* `T_derived` row provide it. -/
theorem copy_provider (hv : ValidShardedTrace m n L Φ tr) {t : F × F × F × F} {k0 : ℕ}
    (hk0 : k0 < tr.numSegs)
    (hcons : (∃ r, r < (tr.seg k0).hint.height ∧ (tr.seg k0).hint.isReal r = 1 ∧
        ((tr.seg k0).hint.h r, (tr.seg k0).hint.pos r, (tr.seg k0).hint.lit r,
          (tr.seg k0).hint.last r) = t) ∨
      (∃ r, r < (tr.seg k0).conflict.height ∧ (tr.seg k0).conflict.isReal r = 1 ∧
        ((tr.seg k0).conflict.h r, (tr.seg k0).conflict.pos r, (tr.seg k0).conflict.lit r,
          (tr.seg k0).conflict.last r) = t)) :
    (∃ k, k < tr.numSegs ∧ ∃ T, (tr.seg k).input = some T ∧
      ∃ i, i < T.height ∧ (T.id i, T.pos i, T.lit i, T.isLast i) = t ∧ T.use i ≠ 0) ∨
    (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).derived.height ∧
      (tr.seg k).derived.isReal i = 1 ∧
      ((tr.seg k).derived.id i, (tr.seg k).derived.pos i, (tr.seg k).derived.lit i,
        (tr.seg k).derived.isLast i) = t) := by
  -- the consumed sum is a positive natural below `p`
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
        obtain ⟨i, hi, ht, hu⟩ := exists_row_of_fcount_ne_zero (show T.copyProvide t ≠ 0 from hprov)
        exact ⟨k, hk, T, hin, i, hi, ht, hu⟩
  · right
    obtain ⟨i, hi, ht, hu⟩ := exists_row_of_fcount_ne_zero hd
    refine ⟨k, hk, i, hi, ?_, ht⟩
    have := (hv.derivedOK k hk).d5use i hi
    rcases mul_eq_zero.mp this with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h hu

/-! ## MEM -/

/-- **MEM.**  A non-unit row of `T_hint` or a real row of `T_conflict` consuming `t` on MEM
makes some real `T_derived` row provide `t = (id, 0, lit)`, or some real **unit** row of
`T_hint` provide `t = (line, hidx, -lit)`. -/
theorem mem_provider (hv : ValidShardedTrace m n L Φ tr) {t : F × F × F} {k0 : ℕ}
    (hk0 : k0 < tr.numSegs)
    (hcons : (∃ r, r < (tr.seg k0).hint.height ∧ (tr.seg k0).hint.isUnit r = 0 ∧
        ((tr.seg k0).hint.line r, (tr.seg k0).hint.sU r, (tr.seg k0).hint.lit r) = t) ∨
      (∃ r, r < (tr.seg k0).conflict.height ∧ (tr.seg k0).conflict.isReal r = 1 ∧
        ((tr.seg k0).conflict.line r, (tr.seg k0).conflict.sU r,
          (tr.seg k0).conflict.lit r) = t)) :
    (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).derived.height ∧
      (tr.seg k).derived.isReal i = 1 ∧
      ((tr.seg k).derived.id i, (0 : F), (tr.seg k).derived.lit i) = t) ∨
    (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).hint.height ∧
      (tr.seg k).hint.isReal i = 1 ∧ (tr.seg k).hint.isUnit i = 1 ∧
      ((tr.seg k).hint.line i, (tr.seg k).hint.hidx i, -(tr.seg k).hint.lit i) = t) := by
  have hcount : ∀ k, ∃ c : ℕ, k < tr.numSegs → (tr.seg k).memConsume t = (c : F) ∧
      c ≤ (tr.seg k).queryWeight ∧ (k = k0 → 1 ≤ c) := by
    intro k
    by_cases hk : k < tr.numSegs
    · obtain ⟨c1, h1, h1le, h1pos⟩ := fcount_bits (tup := fun i => ((tr.seg k).hint.line i,
        (tr.seg k).hint.sU i, (tr.seg k).hint.lit i))
        (w := fun i => 1 - (tr.seg k).hint.isUnit i)
        (fun i hi => by
          rcases bit_of_bool ((hv.hintOK k hk).bool_isUnit i hi) with h | h
          · right; rw [h, sub_zero]
          · left; rw [h, sub_self]) t
      obtain ⟨c2, h2, h2le, h2pos⟩ := fcount_bits (tup := fun i => ((tr.seg k).conflict.line i,
        (tr.seg k).conflict.sU i, (tr.seg k).conflict.lit i))
        (fun i hi => bit_of_bool ((hv.conflictOK k hk).bool_isReal i hi)) t
      refine ⟨c1 + c2, fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [Segment.memConsume, h1, h2, Nat.cast_add]
      · unfold Segment.queryWeight; omega
      · rintro rfl
        rcases hcons with ⟨r, hr, hu, ht⟩ | ⟨r, hr, hre, ht⟩
        · have := h1pos r hr ht (by rw [hu, sub_zero]); omega
        · have := h2pos r hr ht hre; omega
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hcount
  have hne := sum_cast_ne_zero (fun k hk => (hc k hk).1)
    (sum_le_bound hv fun k hk => (hc k hk).2.1) hk0 ((hc k0 hk0).2.2 rfl)
  obtain ⟨k, hk, hprov⟩ := exists_shard_of_balanced hv.memBalanced hne
  rw [Segment.memProvide] at hprov
  by_cases hd : fcount (tr.seg k).derived.height (fun i => ((tr.seg k).derived.id i, (0 : F),
      (tr.seg k).derived.lit i)) (tr.seg k).derived.mult t = 0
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
    obtain ⟨i, hi, ht, hm⟩ := exists_row_of_fcount_ne_zero hd
    refine ⟨k, hk, i, hi, ?_, ht⟩
    rcases mul_eq_zero.mp ((hv.derivedOK k hk).d5mult i hi) with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h hm

/-! ## RANGE -/

/-- **RANGE.**  A value consumed on the range bus by a row with count `1` is a natural below
`2^20`. -/
theorem rng_provider (hv : ValidShardedTrace m n L Φ tr) {x : F} {k0 : ℕ}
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
  obtain ⟨i, hi, ht, -⟩ := exists_row_of_fcount_ne_zero (show (tr.seg k).rngProvide x ≠ 0 from hprov)
  obtain ⟨hh, hval⟩ := hv.rngRange k hk
  rw [hh] at hi
  exact ⟨i, hi, by rw [← ht, hval i hi]⟩

end Soundness.V4.Analysis
