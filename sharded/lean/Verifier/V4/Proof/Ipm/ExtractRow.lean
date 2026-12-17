import Verifier.V4.Proof.Ipm.Extract

/-!
# Rows of mixed-height trees

Extraction walks a tree top-down (`mextract`), so two extractions from the same root whose
leaves share the high bits agree on the rows injected above those bits (`mextract_gs_eq`,
`mshape_take`, `assemble_row`): a matrix whose rows sit `2^s` leaves apart has the same row at
every extracting leaf with the same `idx >>> s` (`extractRows_row_eq`), hence `leafRow` is the
row of any extracting leaf (`leafRow_eq`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash OracleComp
open Verifier.Hash (mgeom widthAt mshape assemble)

/-- **Top-down determinism of extraction**: two extractions from the same digest along shapes
that agree above position `p`, with the same injection at `p`, inject the same rows at `p`. -/
theorem mextract_gs_eq (h : Hist 6) (w0 : ℕ) : ∀ (p : ℕ) (d : Blk 6)
    (sh1 sh2 : List (Bool × Option ℕ)) (G1 G2 : List Fp) (gs1 gs2 : List (Option (List Fp))),
    sh1.take p = sh2.take p → (sh1[p]?.map Prod.snd) = (sh2[p]?.map Prod.snd) →
    p < sh1.length →
    mextract h w0 d sh1 = some (G1, gs1) → mextract h w0 d sh2 = some (G2, gs2) →
    gs1[p]? = gs2[p]?
  | p, d, [], sh2, G1, G2, gs1, gs2, _, _, hp, _, _ => absurd hp (by simp)
  | p, d, x :: r, [], G1, G2, gs1, gs2, _, h2, hp, _, _ => by
    rw [List.getElem?_eq_getElem hp] at h2; simp at h2
  | 0, d, (b1, g1) :: r1, (b2, g2) :: r2, G1, G2, gs1, gs2, _, h2, _, e1, e2 => by
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h2
    subst h2
    simp only [mextract] at e1 e2
    cases hinj : injStep h d g1 with
    | none => rw [hinj] at e1; simp at e1
    | some cg =>
      rw [hinj] at e1 e2
      simp only [Option.bind_some] at e1 e2
      cases hf1 : findOut h false cg.1 with
      | none => rw [hf1] at e1; simp at e1
      | some e =>
        rw [hf1] at e1 e2
        simp only [Option.bind_some] at e1 e2
        cases hm1 : mextract h w0 (if b1 then hi e.1 else lo e.1) r1 with
        | none => rw [hm1] at e1; simp at e1
        | some r =>
          cases hm2 : mextract h w0 (if b2 then hi e.1 else lo e.1) r2 with
          | none => rw [hm2] at e2; simp at e2
          | some r' =>
            rw [hm1] at e1; rw [hm2] at e2
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1 e2
            rw [← e1.2, ← e2.2]; rfl
  | p + 1, d, (b1, g1) :: r1, (b2, g2) :: r2, G1, G2, gs1, gs2, h1, h2, hp, e1, e2 => by
    simp only [List.take_succ_cons, List.cons.injEq, Prod.mk.injEq] at h1
    obtain ⟨⟨rfl, rfl⟩, h1⟩ := h1
    simp only [List.getElem?_cons_succ] at h2
    simp only [mextract] at e1 e2
    cases hinj : injStep h d g1 with
    | none => rw [hinj] at e1; simp at e1
    | some cg =>
      rw [hinj] at e1 e2
      simp only [Option.bind_some] at e1 e2
      cases hf1 : findOut h false cg.1 with
      | none => rw [hf1] at e1; simp at e1
      | some e =>
        rw [hf1] at e1 e2
        simp only [Option.bind_some] at e1 e2
        cases hm1 : mextract h w0 (if b1 then hi e.1 else lo e.1) r1 with
        | none => rw [hm1] at e1; simp at e1
        | some r =>
          cases hm2 : mextract h w0 (if b1 then hi e.1 else lo e.1) r2 with
          | none => rw [hm2] at e2; simp at e2
          | some r' =>
            rw [hm1] at e1; rw [hm2] at e2
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1 e2
            rw [← e1.2, ← e2.2]
            simp only [List.getElem?_cons_succ]
            exact mextract_gs_eq h w0 p _ r1 r2 r.1 r'.1 r.2 r'.2 h1 h2
              (by simpa using hp) hm1 hm2

theorem mgeom_levels (dims : List (ℕ × ℕ)) : (mgeom dims).2.2.1 = log2 (mgeom dims).2.1 := rfl

theorem mshape_length (dims : List (ℕ × ℕ)) (idx : ℕ) :
    (mshape dims idx).length = log2 (mgeom dims).2.1 := by
  simp [mshape, mgeom_levels]

theorem mshape_getElem? (dims : List (ℕ × ℕ)) (idx q : ℕ) (hq : q < log2 (mgeom dims).2.1) :
    (mshape dims idx)[q]? = some (idx / 2 ^ (log2 (mgeom dims).2.1 - 1 - q) % 2 == 1,
      if ((mgeom dims).1).contains ((mgeom dims).2.1 / 2 ^ (log2 (mgeom dims).2.1 - 1 - q + 1))
      then some (widthAt dims ((mgeom dims).2.1 / 2 ^ (log2 (mgeom dims).2.1 - 1 - q + 1)))
      else none) := by
  unfold mshape
  simp only [List.getElem?_map, mgeom_levels]
  have hr : (List.range (log2 (mgeom dims).2.1)).reverse[q]? =
      some (log2 (mgeom dims).2.1 - 1 - q) := by
    rw [List.getElem?_reverse (by simpa using hq)]
    simp only [List.length_range]
    rw [List.getElem?_range (by omega)]
  rw [hr]
  rfl

theorem bit_eq {idx idx' s k : ℕ} (h : idx >>> s = idx' >>> s) (hk : s ≤ k) :
    idx / 2 ^ k % 2 = idx' / 2 ^ k % 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h
  obtain ⟨j, rfl⟩ : ∃ j, k = s + j := ⟨k - s, by omega⟩
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

theorem mshape_take {dims : List (ℕ × ℕ)} {idx idx' s : ℕ} (h : idx >>> s = idx' >>> s)
    (hs : s ≤ log2 (mgeom dims).2.1) :
    (mshape dims idx).take (log2 (mgeom dims).2.1 - s) =
      (mshape dims idx').take (log2 (mgeom dims).2.1 - s) := by
  apply List.ext_getElem?
  intro q
  rw [List.getElem?_take, List.getElem?_take]
  split_ifs with hq
  · rw [mshape_getElem? _ _ _ (by omega), mshape_getElem? _ _ _ (by omega),
      bit_eq h (by omega)]
  · rfl

theorem mshape_snd (dims : List (ℕ × ℕ)) (idx idx' q : ℕ) :
    (mshape dims idx)[q]?.map Prod.snd = (mshape dims idx')[q]?.map Prod.snd := by
  by_cases hq : q < log2 (mgeom dims).2.1
  · rw [mshape_getElem? _ _ _ hq, mshape_getElem? _ _ _ hq]; rfl
  · rw [List.getElem?_eq_none (by rw [mshape_length]; omega),
      List.getElem?_eq_none (by rw [mshape_length]; omega)]

theorem assemble_row (dims : List (ℕ × ℕ)) (G1 G2 : List Fp) (gs1 gs2 : List (Option (List Fp)))
    {b : ℕ} (hb : b < dims.length) (hne : (dims.getD b (0, 0)).2 ≠ (mgeom dims).2.1)
    (hg : gs1.getD (log2 (mgeom dims).2.1 - log2 ((mgeom dims).2.1 / (dims.getD b (0, 0)).2)) none =
      gs2.getD (log2 (mgeom dims).2.1 - log2 ((mgeom dims).2.1 / (dims.getD b (0, 0)).2)) none) :
    (assemble dims G1 gs1).getD b [] = (assemble dims G2 gs2).getD b [] := by
  unfold assemble
  rcases hm : mgeom dims with ⟨x1, x2, x3, x4⟩
  have h2 : (mgeom dims).2.1 = x2 := by rw [hm]
  have h3 : (mgeom dims).2.2.1 = x3 := by rw [hm]
  rw [mgeom_levels, h2] at h3
  rw [h2] at hne hg
  rw [h3] at hg
  simp only
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_map, List.getElem?_range hb]
  simp only [Option.map_some, Option.getD_some, ite_eq_right hne, hg]

/-- **Rows of a lower matrix depend only on the high bits of the leaf.** -/
theorem extractRows_row_eq {h : Hist 6} {root : Blk 6} {dims : List (ℕ × ℕ)} {idx idx' : ℕ}
    {r r' : List (List Fp)} (e : extractRows h root dims idx = some r)
    (e' : extractRows h root dims idx' = some r') {b s : ℕ} (hb : b < dims.length)
    (hpow : (dims.getD b (0, 0)).2 * 2 ^ s = (mgeom dims).2.1) (hsl : s ≤ log2 (mgeom dims).2.1)
    (hsh : idx >>> s = idx' >>> s) : r.getD b [] = r'.getD b [] := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp only [Nat.shiftRight_zero] at hsh
    subst hsh
    rw [e] at e'
    rw [Option.some.inj e']
  have hhb : 0 < (dims.getD b (0, 0)).2 := by
    rcases Nat.eq_zero_or_pos (dims.getD b (0, 0)).2 with h0 | h0
    · rw [h0, zero_mul] at hpow
      rw [← hpow] at hsl
      have h00 : log2 0 = 0 := by rw [log2]; simp
      rw [h00] at hsl; omega
    · exact h0
  have hne : (dims.getD b (0, 0)).2 ≠ (mgeom dims).2.1 := by
    intro heq
    rw [← heq] at hpow
    have : 2 ^ s = 1 := by
      have := Nat.eq_of_mul_eq_mul_left hhb (hpow.trans (Nat.mul_one _).symm)
      exact this
    have : 2 ≤ 2 ^ s := Nat.le_self_pow (by omega) 2
    omega
  have hdiv : (mgeom dims).2.1 / (dims.getD b (0, 0)).2 = 2 ^ s := by
    rw [← hpow, Nat.mul_div_cancel_left _ hhb]
  unfold extractRows at e e'
  cases hm : mextract h (widthAt dims (mgeom dims).2.1) root (mshape dims idx) with
  | none => rw [hm] at e; simp at e
  | some x =>
    cases hm' : mextract h (widthAt dims (mgeom dims).2.1) root (mshape dims idx') with
    | none => rw [hm'] at e'; simp at e'
    | some x' =>
      rw [hm] at e; rw [hm'] at e'
      simp only [Option.map_some, Option.some.injEq] at e e'
      subst e e'
      have hgs := mextract_gs_eq h _ (log2 (mgeom dims).2.1 - s) root _ _ x.1 x'.1 x.2 x'.2
        (mshape_take hsh hsl) (mshape_snd dims idx idx' _) (by rw [mshape_length]; omega) hm hm'
      refine assemble_row dims x.1 x'.1 x.2 x'.2 hb hne ?_
      rw [hdiv, Verifier.Hash.log2_pow', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hgs]

/-- **`leafRow` reads the rows of any extracting leaf.** -/
theorem leafRow_eq {h : Hist 6} {root : Blk 6} {dims : List (ℕ × ℕ)} {idx : ℕ}
    {r : List (List Fp)} (e : extractC h root dims idx = some r) {b s : ℕ} (hb : b < dims.length)
    (hpow : (dims.getD b (0, 0)).2 * 2 ^ s = (mgeom dims).2.1) (hsl : s ≤ log2 (mgeom dims).2.1) :
    leafRow h root dims s b (idx >>> s) = r.getD b [] := by
  classical
  have hx : ∃ i, i >>> s = idx >>> s ∧ (extractC h root dims i).isSome := ⟨idx, rfl, by rw [e]; rfl⟩
  unfold leafRow
  rw [dite_eq_left hx]
  obtain ⟨h1, h2⟩ := Nat.find_spec hx
  obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 h2
  rw [hr0]
  simp only [Option.getD_some]
  cases hri : rootIdx h root with
  | none => unfold extractC at e; rw [hri] at e; simp at e
  | some i =>
    rw [extractC_of_rootIdx hri] at e hr0
    exact extractRows_row_eq hr0 e hb hpow hsl h1

end Verifier.V4.Ipm
