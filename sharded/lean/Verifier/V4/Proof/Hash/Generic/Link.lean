import Verifier.V4.Proof.Hash.Generic.Coll

/-!
# First occurrences, forward-first edges and links (generic rate)

On a trace `t` whose entries are edges of a permutation `π` (`ht`), without collision
(`NoColl t`):

* the first occurrence of an edge is fresh (`fresh_firstIdx`), and is either forward
  (`FFirst`) or inverse;
* `ffirst_of_const`: an edge whose input has a constant half (`(j, 0, …, 0)`) first occurs
  forward;
* `link_ff`: if a half of `π x₁` equals a half of `x₂` up to an offset and `x₁` first occurs
  forward, then `x₂` first occurs later, and forward;
* `ff_unique'`: distinct forward-first edges have no common output half up to offset;
  `ff_out_ne_const`: a forward-first output has no constant half;
* `ff_before_window`: a forward-first edge whose output rate is a window of a duplex step
  `xc → x'` first occurs before `x'`.
-/

-- (the linter times out on statements mentioning `collBad`)
set_option linter.constructorNameAsVariable false

namespace Verifier.HashW

open OracleComp

variable {w : ℕ}

/-! ## Entries -/

theorem entry_cases (e : Query (StW w) × StW w) :
    (e.1 = .fwd (inp e) ∧ e.2 = out e) ∨ (e.1 = .inv (out e) ∧ e.2 = inp e) := by
  rcases e with ⟨q, a⟩
  cases q <;> simp [inp, out, edgeOf]

theorem offsets_iff {j : ℤ} : j ∈ offsets w ↔ -(w : ℤ) ≤ j ∧ j ≤ w := by
  simp only [offsets, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨(j + w).toNat, by omega, by omega⟩

theorem neg_mem_offsets {j : ℤ} (hj : j ∈ offsets w) : -j ∈ offsets w := by
  rw [offsets_iff] at *; omega

theorem nat_mem_offsets {k : ℕ} (hk : k ≤ w) : (k : ℤ) ∈ offsets w := by
  rw [offsets_iff]; omega

theorem zero_mem_offsets : (0 : ℤ) ∈ offsets w := by
  rw [offsets_iff]; omega

theorem off_zero : off 0 = (0 : Blk w) := by funext i; simp [off]

theorem off_add (a b : ℤ) : off (a + b) = (off a + off b : Blk w) := by
  funext i; by_cases h : i.val = 0 <;> simp [off, h]

theorem off_neg (a : ℤ) : off (-a) = (-off a : Blk w) := by
  funext i; by_cases h : i.val = 0 <;> simp [off, h]

/-! ## Targets -/

theorem known_mem_pts (h : Hist w) (q : Query (StW w)) : known q ∈ pts h q := by simp [pts]

theorem inp_mem_pts {h : Hist w} {e : Query (StW w) × StW w} (he : e ∈ h) (q : Query (StW w)) :
    inp e ∈ pts h q := by
  simp only [pts, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨e, he, by simp⟩

theorem out_mem_pts {h : Hist w} {e : Query (StW w) × StW w} (he : e ∈ h) (q : Query (StW w)) :
    out e ∈ pts h q := by
  simp only [pts, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨e, he, by simp⟩

theorem half_mem_blocks {h : Hist w} {q : Query (StW w)} {v : StW w} (hv : v ∈ pts h q) (s : Bool) :
    half s v ∈ blocks h q := by
  simp only [blocks, List.mem_cons, List.mem_flatMap]
  right
  refine ⟨v, hv, ?_⟩
  cases s <;> simp [half]

theorem zero_mem_blocks (h : Hist w) (q : Query (StW w)) : (0 : Blk w) ∈ blocks h q := by simp [blocks]

theorem mem_targets_block {h : Hist w} {q : Query (StW w)} {b : Blk w} (hb : b ∈ blocks h q) {j : ℤ}
    (hj : j ∈ offsets w) (s : Bool) : (s, b + off j) ∈ targets h q := by
  simp only [targets, List.mem_append, List.mem_flatMap]
  left
  refine ⟨j, hj, b, hb, ?_⟩
  cases s <;> simp

theorem mem_targets_window {h : Hist w} {q : Query (StW w)} {x' : StW w}
    (hx' : x' ∈ known q :: h.map inp) {i : ℕ} {xc y : StW w} (hp : findPred h x' = some (i, xc, y))
    {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j < w) : (false, window j xc x') ∈ targets h q := by
  simp only [targets, List.mem_append, List.mem_map]
  right
  refine ⟨window j xc x', ?_, rfl⟩
  simp only [windows, List.mem_flatMap]
  refine ⟨x', hx', ?_⟩
  rw [hp]
  simp only [List.mem_map, List.mem_range]
  exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel hj1]⟩

/-! ## First occurrences -/

section Trace

variable {t : Hist w}

theorem firstIdx_lt {x : StW w} (hx : x ∈ t.map inp) : firstIdx t x < t.length := by
  unfold firstIdx
  apply List.findIdx_lt_length_of_exists
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact ⟨e, he, by simp⟩

theorem inp_firstIdx {x : StW w} (hx : x ∈ t.map inp) :
    inp (t[firstIdx t x]'(firstIdx_lt hx)) = x := by
  have := List.findIdx_getElem (p := fun e => decide (inp e = x)) (w := firstIdx_lt hx)
  exact of_decide_eq_true this

theorem inp_ne_of_lt_firstIdx {x : StW w} {i : ℕ} (hi : i < firstIdx t x) (hl : i < t.length) :
    inp t[i] ≠ x := by
  have := List.not_of_lt_findIdx (p := fun e => decide (inp e = x)) (xs := t) hi
  simpa using this

theorem firstIdx_le {x : StW w} {i : ℕ} (hi : i < t.length) (h : inp t[i] = x) :
    firstIdx t x ≤ i := by
  by_contra hc
  exact inp_ne_of_lt_firstIdx (by omega) hi h

theorem firstIdx_eq {x : StW w} {i : ℕ} (hi : i < t.length) (h : inp t[i] = x)
    (hb : ∀ j (hj : j < i), inp (t[j]'(by omega)) ≠ x) : firstIdx t x = i := by
  refine le_antisymm (firstIdx_le hi h) ?_
  by_contra hc
  have hx : x ∈ t.map inp := List.mem_map.2 ⟨_, List.getElem_mem hi, h⟩
  exact hb _ (by omega) (inp_firstIdx hx)

theorem mem_take_of_lt {i j : ℕ} (hj : j < i) (hl : j < t.length) : t[j] ∈ t.take i := by
  rw [List.mem_take_iff_getElem]
  exact ⟨j, by omega, rfl⟩

theorem lt_of_mem_take {i : ℕ} {e : Query (StW w) × StW w} (he : e ∈ t.take i) :
    ∃ j, ∃ (_hj : j < i) (hl : j < t.length), t[j] = e := by
  rw [List.mem_take_iff_getElem] at he
  obtain ⟨j, hj, rfl⟩ := he
  exact ⟨j, by omega, by omega, rfl⟩

variable {π : Equiv.Perm (StW w)} (ht : ∀ e ∈ t, π (inp e) = out e)
include ht

theorem inp_eq_of_out_eq {e e' : Query (StW w) × StW w} (he : e ∈ t) (he' : e' ∈ t)
    (h : out e = out e') : inp e = inp e' := by
  have := (ht e he).trans (h.trans (ht e' he').symm)
  exact π.injective this

/-- The first occurrence of an edge is fresh. -/
theorem fresh_firstIdx {x : StW w} (hx : x ∈ t.map inp) :
    Fresh (t.take (firstIdx t x)) (t[firstIdx t x]'(firstIdx_lt hx)).1 := by
  have hl := firstIdx_lt hx
  have hinp := inp_firstIdx hx
  rcases entry_cases t[firstIdx t x] with ⟨hq, _⟩ | ⟨hq, _⟩
  · rw [hq]
    intro e he heq
    obtain ⟨j, hj, hjl, rfl⟩ := lt_of_mem_take he
    exact inp_ne_of_lt_firstIdx hj hjl (heq.trans hinp)
  · rw [hq]
    intro e he heq
    obtain ⟨j, hj, hjl, rfl⟩ := lt_of_mem_take he
    refine inp_ne_of_lt_firstIdx hj hjl ?_
    rw [← hinp]
    exact inp_eq_of_out_eq ht (List.getElem_mem _) (List.getElem_mem _) heq

omit ht in
/-- A fresh query of the trace with a bad answer. -/
theorem hitsBad_of {i : ℕ} (hi : i < t.length) (hf : Fresh (t.take i) t[i].1)
    {s : Bool} {b : Blk w} (hb : (s, b) ∈ targets (t.take i) t[i].1) (ha : half s t[i].2 = b) :
    HitsBad collBad t := by
  -- (`assumption`, not `exact`: elaborating a term against a `Finset` membership in
  -- `collBad` makes Lean try to unfold the membership by `whnf`)
  have hm : t[i].2 ∈ collBad (t.take i) t[i].1 := by
    simp only [collBad, halfSet, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨(s, b), hb, ha⟩
  refine ⟨i, hi, hf, ?_⟩
  assumption

omit ht in
/-- A fresh query of the trace with a bad answer is a collision. -/
theorem coll_of_bad {i : ℕ} (hi : i < t.length) (hf : Fresh (t.take i) t[i].1)
    {s : Bool} {b : Blk w} (hb : (s, b) ∈ targets (t.take i) t[i].1) (ha : half s t[i].2 = b) :
    ¬ NoColl t :=
  fun hnc => hnc (hitsBad_of hi hf hb ha)

/-- At the first occurrence of `x`: forward with answer `π x`, or inverse on `π x` with
answer `x`. -/
theorem firstIdx_cases {x : StW w} (hx : x ∈ t.map inp) :
    (t[firstIdx t x]'(firstIdx_lt hx) = (.fwd x, π x)) ∨
      (t[firstIdx t x]'(firstIdx_lt hx) = (.inv (π x), x)) := by
  have hl := firstIdx_lt hx
  have hinp := inp_firstIdx hx
  have hout := ht _ (List.getElem_mem (firstIdx_lt hx))
  rw [hinp] at hout
  rcases entry_cases t[firstIdx t x] with ⟨hq, ha⟩ | ⟨hq, ha⟩
  · left
    rw [Prod.ext_iff]
    rw [hq, ha, hinp, ← hout]; exact ⟨rfl, rfl⟩
  · right
    rw [Prod.ext_iff]
    rw [hq, ha, hinp, ← hout]; exact ⟨rfl, rfl⟩

omit ht in
theorem ffirst_iff {x : StW w} (_hx : x ∈ t.map inp) :
    FFirst t x ↔ ∃ y, t[firstIdx t x]? = some (.fwd x, y) := by
  constructor
  · rintro ⟨y, h, _⟩; exact ⟨y, h⟩
  · rintro ⟨y, h⟩
    refine ⟨y, h, ?_⟩
    intro e he heq
    obtain ⟨j, hj, hjl, rfl⟩ := lt_of_mem_take he
    exact inp_ne_of_lt_firstIdx hj hjl heq

theorem ffirst_entry {x : StW w} (hx : x ∈ t.map inp) (hf : FFirst t x) :
    t[firstIdx t x]'(firstIdx_lt hx) = (.fwd x, π x) := by
  rcases firstIdx_cases ht hx with h | h
  · exact h
  · obtain ⟨y, hy, _⟩ := hf
    rw [List.getElem?_eq_getElem (firstIdx_lt hx), h] at hy
    simp at hy

theorem not_ffirst_entry {x : StW w} (hx : x ∈ t.map inp) (hf : ¬ FFirst t x) :
    t[firstIdx t x]'(firstIdx_lt hx) = (.inv (π x), x) := by
  rcases firstIdx_cases ht hx with h | h
  · exact absurd ((ffirst_iff hx).2 ⟨π x, by rw [List.getElem?_eq_getElem (firstIdx_lt hx), h]⟩)
      hf
  · exact h

/-- A collision at the first occurrence of `x`: the random value (`π x` if forward, `x` if
inverse) has a half in the targets. -/
theorem coll_at_first {x : StW w} (hx : x ∈ t.map inp) {s : Bool} {b : Blk w}
    (hb : (s, b) ∈ targets (t.take (firstIdx t x)) (t[firstIdx t x]'(firstIdx_lt hx)).1)
    (ha : half s (t[firstIdx t x]'(firstIdx_lt hx)).2 = b) : ¬ NoColl t :=
  coll_of_bad (firstIdx_lt hx) (fresh_firstIdx ht hx) hb ha

/-! ## Constants and links -/

/-- An edge whose input has a constant half `(j, 0, …, 0)` first occurs forward. -/
theorem ffirst_of_const (hnc : NoColl t) {x : StW w} (hx : x ∈ t.map inp) {s : Bool} {j : ℤ}
    (hj : j ∈ offsets w) (hc : half s x = off j) : FFirst t x := by
  by_contra hf
  have he := not_ffirst_entry ht hx hf
  refine coll_at_first ht hx (s := s) (b := 0 + off j)
    (mem_targets_block (zero_mem_blocks _ _) hj s) ?_ hnc
  rw [he, zero_add]
  exact hc

/-- A forward-first output has no constant half. -/
theorem ff_out_ne_const (hnc : NoColl t) {x : StW w} (hx : x ∈ t.map inp) (hf : FFirst t x)
    {s : Bool} {j : ℤ} (hj : j ∈ offsets w) (hc : half s (π x) = off j) : False := by
  have he := ffirst_entry ht hx hf
  refine coll_at_first ht hx (s := s) (b := 0 + off j)
    (mem_targets_block (zero_mem_blocks _ _) hj s) ?_ hnc
  rw [he, zero_add]
  exact hc

/-- **Links.**  If a half of `π x₁` equals a half of `x₂` up to an offset and `x₁` first
occurs forward, then `x₂` first occurs later, and forward. -/
theorem link_ff (hnc : NoColl t) {x₁ x₂ : StW w} (hx₁ : x₁ ∈ t.map inp) (hx₂ : x₂ ∈ t.map inp)
    (hf₁ : FFirst t x₁) {s₁ s₂ : Bool} {j : ℤ} (hj : j ∈ offsets w)
    (hl : half s₁ (π x₁) = half s₂ x₂ + off j) :
    firstIdx t x₁ < firstIdx t x₂ ∧ FFirst t x₂ := by
  have he₁ := ffirst_entry ht hx₁ hf₁
  have hl₁ := firstIdx_lt hx₁
  have hl₂ := firstIdx_lt hx₂
  -- not after (or at) `x₂`: the output `π x₁` would hit a half of `x₂`
  have hlt : firstIdx t x₁ < firstIdx t x₂ := by
    by_contra hc
    have hv : x₂ ∈ pts (t.take (firstIdx t x₁)) (t[firstIdx t x₁]'hl₁).1 := by
      rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
      · have := inp_mem_pts (mem_take_of_lt h hl₂) (t[firstIdx t x₁]'hl₁).1
        rwa [inp_firstIdx hx₂] at this
      · rw [he₁]
        have : x₂ = x₁ := by
          have h1 := inp_firstIdx hx₂
          have h2 := inp_firstIdx hx₁
          simp only [h] at h1
          exact h1.symm.trans h2
        rw [this]; exact known_mem_pts _ _
    exact coll_at_first ht hx₁ (mem_targets_block (half_mem_blocks hv s₂) hj s₁)
      (by rw [he₁]; exact hl) hnc
  refine ⟨hlt, ?_⟩
  -- and forward: an inverse query's random input would hit a half of `π x₁`
  by_contra hf₂
  have he₂ := not_ffirst_entry ht hx₂ hf₂
  have hv : π x₁ ∈ pts (t.take (firstIdx t x₂)) (t[firstIdx t x₂]'hl₂).1 := by
    have := out_mem_pts (mem_take_of_lt hlt hl₁) (t[firstIdx t x₂]'hl₂).1
    rwa [← ht _ (List.getElem_mem hl₁), inp_firstIdx hx₁] at this
  refine coll_at_first ht hx₂ (mem_targets_block (half_mem_blocks hv s₁) (neg_mem_offsets hj) s₂)
    (by rw [he₂]; simp only; rw [hl, off_neg]; abel) hnc

/-- **Uniqueness.**  Distinct forward-first edges have no common output half, up to offset. -/
theorem ff_unique' (hnc : NoColl t) {x₁ x₂ : StW w} (hx₁ : x₁ ∈ t.map inp) (hx₂ : x₂ ∈ t.map inp)
    (hf₁ : FFirst t x₁) (hf₂ : FFirst t x₂) {s₁ s₂ : Bool} {j : ℤ} (hj : j ∈ offsets w)
    (he : half s₁ (π x₁) = half s₂ (π x₂) + off j) : x₁ = x₂ := by
  have hl₁ := firstIdx_lt hx₁
  have hl₂ := firstIdx_lt hx₂
  rcases lt_trichotomy (firstIdx t x₁) (firstIdx t x₂) with h | h | h
  · exfalso
    have hv : π x₁ ∈ pts (t.take (firstIdx t x₂)) (t[firstIdx t x₂]'hl₂).1 := by
      have := out_mem_pts (mem_take_of_lt h hl₁) (t[firstIdx t x₂]'hl₂).1
      rwa [← ht _ (List.getElem_mem hl₁), inp_firstIdx hx₁] at this
    refine coll_at_first ht hx₂
      (mem_targets_block (half_mem_blocks hv s₁) (neg_mem_offsets hj) s₂) ?_ hnc
    rw [ffirst_entry ht hx₂ hf₂]
    simp only
    rw [he, off_neg]; abel
  · have h1 := inp_firstIdx hx₁
    have h2 := inp_firstIdx hx₂
    simp only [h] at h1
    exact h1.symm.trans h2
  · exfalso
    have hv : π x₂ ∈ pts (t.take (firstIdx t x₁)) (t[firstIdx t x₁]'hl₁).1 := by
      have := out_mem_pts (mem_take_of_lt h hl₂) (t[firstIdx t x₁]'hl₁).1
      rwa [← ht _ (List.getElem_mem hl₂), inp_firstIdx hx₂] at this
    refine coll_at_first ht hx₁ (mem_targets_block (half_mem_blocks hv s₂) hj s₁) ?_ hnc
    rw [ffirst_entry ht hx₁ hf₁]
    exact he

end Trace

end Verifier.HashW
