import Verifier.Proof.Hash.Search

/-!
# Transcript reconstruction

* `duplexIn` and `stepK`: a duplex step adds the block length to `s[4]`
  (`hi_duplexIn`), and `stepK` recovers it (`stepK_duplexIn`, `hi_of_stepK`);
* `dchain_ff`: the calls of a duplex chain in the trace first occur forward, in order;
* `duplex_timing'`: at the first occurrence of a chain's call, the history determines the
  absorbed blocks (`absorbedBlocks`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.Hash

open OracleComp

/-! ## Duplex steps -/

theorem small_val {k : ℕ} (hk : k ≤ 4) : ((k : Fp)).val = k := by
  rw [ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have : (4 : ℕ) < Soundness.Model.goldilocks := by norm_num [Soundness.Model.goldilocks]
  omega

theorem hi_zero : hi (0 : St) = 0 := by funext i; rfl

theorem duplexIn_nil (s : St) : duplexIn s [] = s := by simp [duplexIn]

theorem duplexIn_apply {s : St} {b : List Fp} (hb : b ≠ []) (i : Fin 8) :
    duplexIn s b i = if i.val < b.length then b.getD i.val 0 else if i.val < 4 then 0
      else if i.val = 4 then s i + (b.length : Fp) else s i := by
  simp [duplexIn, hb]

theorem hi_duplexIn (s : St) {b : List Fp} (hb : b.length ≤ 4) :
    hi (duplexIn s b) = hi s + off b.length := by
  by_cases hn : b = []
  · subst hn; funext i; simp [duplexIn, off]
  · funext i
    simp only [hi, Pi.add_apply, off, duplexIn_apply hn]
    fin_cases i <;> simp [Fin.natAdd] <;> omega

theorem take_lo_duplexIn (s : St) {b : List Fp} (hb : b.length ≤ 4) :
    (List.ofFn (lo (duplexIn s b))).take b.length = b := by
  by_cases hn : b = []
  · subst hn; simp
  · apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_ofFn, lo, duplexIn_apply hn, Fin.val_castAdd]
      rw [ite_eq_left h2, List.getD, List.getElem?_eq_getElem h2]
      rfl

theorem stepK_duplexIn (s : St) {b : List Fp} (hb : b.length ≤ 4) :
    stepK s (duplexIn s b) = some b.length := by
  have h4 : duplexIn s b 4 - s 4 = (b.length : Fp) := by
    by_cases hn : b = []
    · subst hn; simp [duplexIn]
    · rw [duplexIn_apply hn]
      have : ¬ ((4 : Fin 8).val < b.length) := by simp; omega
      rw [ite_eq_right this, ite_eq_right (by simp), ite_eq_left (by simp)]
      ring
  unfold stepK
  rw [h4, small_val hb, take_lo_duplexIn s hb]
  simp [hb]

theorem stepK_some {s x : St} {k : ℕ} (h : stepK s x = some k) :
    k ≤ 4 ∧ x = duplexIn s ((List.ofFn (lo x)).take k) := by
  unfold stepK at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  exact hc

theorem hi_of_stepK {s x : St} {k : ℕ} (h : stepK s x = some k) : hi x = hi s + off k := by
  obtain ⟨hk, hx⟩ := stepK_some h
  have hl : ((List.ofFn (lo x)).take k).length = k := by simp; omega
  conv_lhs => rw [hx]
  rw [hi_duplexIn s (by omega), hl]

/-! ## Chains -/

section Trace

variable {t : Hist} {π : Equiv.Perm St} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **The calls of a duplex chain first occur forward, in order.** -/
theorem dchain_ff {xs : List St} {x : St} {bs : List (List Fp)} (hc : DChain π xs x bs)
    (hin : ∀ y ∈ xs ++ [x], y ∈ t.map inp) :
    FFirst t x ∧ xs.length ≤ firstIdx t x ∧
      ∀ y ∈ xs, FFirst t y ∧ firstIdx t y < firstIdx t x := by
  induction hc with
  | init b hb =>
    refine ⟨ffirst_of_const ht hnc (hin _ (by simp)) (s := true) (j := b.length)
      (nat_mem_offsets hb) ?_, by simp, by simp⟩
    show hi (duplexIn 0 b) = off b.length
    rw [hi_duplexIn 0 hb, hi_zero, zero_add]
  | @step xs x bs b hb hc ih =>
    obtain ⟨hf, hlen, hall⟩ := ih fun y hy => hin y (by simp at hy ⊢; tauto)
    have hx : x ∈ t.map inp := hin x (by simp)
    have hx' : duplexIn (π x) b ∈ t.map inp := hin _ (by simp)
    obtain ⟨hlt, hf'⟩ := link_ff ht hnc hx hx' hf (s₁ := true) (s₂ := true)
      (j := -(b.length : ℤ)) (neg_mem_offsets (nat_mem_offsets hb)) (by
        show hi (π x) = hi (duplexIn (π x) b) + off (-(b.length : ℤ))
        rw [hi_duplexIn _ hb, off_neg]; abel)
    refine ⟨hf', by simp; omega, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨hfy, hly⟩ := hall y hy
      exact ⟨hfy, by omega⟩
    · rw [List.mem_singleton.1 hy]; exact ⟨hf, hlt⟩

/-- The reconstruction of a chain's blocks, from any history containing its earlier calls,
with enough fuel. -/
theorem dchain_absorbedAux {xs : List St} {x : St} {bs : List (List Fp)}
    (hc : DChain π xs x bs) (hin : ∀ y ∈ xs ++ [x], y ∈ t.map inp) :
    ∀ m fuel, (∀ y ∈ xs, firstIdx t y < m) → xs.length ≤ fuel →
      absorbedAux fuel (t.take m) x = some bs := by
  induction hc with
  | init b hb =>
    intro m fuel _ _
    unfold absorbedAux
    simp only [stepK_duplexIn 0 hb]
    rw [take_lo_duplexIn 0 hb]
  | @step xs x bs b hb hc ih =>
    intro m fuel hm hfuel
    have hinx : ∀ y ∈ xs ++ [x], y ∈ t.map inp := fun y hy => hin y (by simp at hy ⊢; tauto)
    obtain ⟨hf, -, hall⟩ := dchain_ff ht hnc hc hinx
    have hx : x ∈ t.map inp := hin x (by simp)
    have hxm : firstIdx t x < m := hm x (by simp)
    set x' := duplexIn (π x) b with hx'def
    have hhi : hi x' = hi (π x) + off b.length := hi_duplexIn _ hb
    -- not an initial state: `π x` would have a constant capacity
    have h0 : stepK 0 x' = none := by
      cases hk : stepK 0 x' with
      | none => rfl
      | some k =>
        exfalso
        have hk4 := (stepK_some hk).1
        have h1 := hi_of_stepK hk
        rw [hhi, hi_zero, zero_add] at h1
        refine ff_out_ne_const ht hnc hx hf (s := true) (j := (k : ℤ) - b.length)
          (by rw [offsets_iff]; omega) ?_
        show hi (π x) = off ((k : ℤ) - b.length)
        rw [sub_eq_add_neg, off_add, off_neg, ← h1]; abel
    -- the predecessor found is `x`
    have hpred : findPred (t.take m) x' = some (firstIdx t x, x, π x) := by
      refine findFF_unique ht hx hf hxm (by simp [hx'def, stepK_duplexIn _ hb]) ?_
      intro z hz hfz hP
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hP
      have hk4 := (stepK_some hk).1
      have h1 := hi_of_stepK hk
      rw [hhi] at h1
      refine ff_unique' ht hnc hz hx hfz hf (s₁ := true) (s₂ := true)
        (j := (b.length : ℤ) - k) (by rw [offsets_iff]; omega) ?_
      show hi (π z) = hi (π x) + off ((b.length : ℤ) - k)
      rw [sub_eq_add_neg, off_add, off_neg, ← add_assoc, h1]; abel
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    unfold absorbedAux
    rw [h0, hpred]
    simp only
    rw [List.take_take, min_eq_left hxm.le]
    rw [ih hinx (firstIdx t x) n (fun y hy => (hall y hy).2) (by simp at hfuel; omega)]
    simp only [hx'def, stepK_duplexIn _ hb, Option.getD_some]
    rw [take_lo_duplexIn _ hb]
    rfl

/-- **Duplex timing.** -/
theorem duplex_timing' {xs : List St} {x : St} {bs : List (List Fp)} (hc : DChain π xs x bs)
    (hin : ∀ y ∈ xs ++ [x], y ∈ t.map inp) :
    firstIdx t x < t.length ∧ t[firstIdx t x]? = some (.fwd x, π x) ∧
      Fresh (t.take (firstIdx t x)) (.fwd x) ∧
      (∀ y ∈ xs, firstIdx t y < firstIdx t x) ∧
      absorbedBlocks (t.take (firstIdx t x)) x = some bs := by
  obtain ⟨hf, hlen, hall⟩ := dchain_ff ht hnc hc hin
  have hx : x ∈ t.map inp := hin x (by simp)
  have hl := firstIdx_lt hx
  refine ⟨hl, ?_, hf.choose_spec.2, fun y hy => (hall y hy).2, ?_⟩
  · rw [List.getElem?_eq_getElem hl, ffirst_entry ht hx hf]
  · unfold absorbedBlocks
    rw [List.length_take, min_eq_left hl.le]
    exact dchain_absorbedAux ht hnc hc hin _ _ (fun y hy => (hall y hy).2) hlen

end Trace

end Verifier.Hash
