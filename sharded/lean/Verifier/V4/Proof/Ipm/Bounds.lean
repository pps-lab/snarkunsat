import Verifier.V4.Proof.Ipm.Bad
import Verifier.V4.Proof.Ipm.Arith

/-!
# The size of the bad chain sets

`card_chainBadV4_le`: for every history and query, at most
`(2^-134 + queryDensity p) · |St12|^43` chains are bad:

* a round's chains (`chal1Set`, `chal2Set`): the challenge is read from three (six) uniform
  samples, i.e. it is a uniform element of `K3` (pair), and the guard keeps at most
  `|K3| / 2^134` (`|K3|²/2^134`) bad values: `≤ |St12|^43 / 2^134`;
* the query chains (`querySet`): the proof-of-work sample is one of the `≤ p/2^22 + 1` field
  elements with `22` zero low bits, and each of the `256` index samples one of the
  `≤ |pass| · (p/2^L + 1) ≤ (3/4)·(p + 2^32)` with low `L` bits in `pass`:
  `≤ queryDensity p · |St12|^43`.

Only one round role applies per call (`roundChains` is an `if` chain), so the union costs one
round bound plus the query bound.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.Fri Verifier.V4.Fri
open Finset Polynomial Soundness.Model OracleComp

/-- `|St12| = p^12`. -/
theorem card_St12 : Fintype.card St12 = Fintype.card Fp ^ (6 + 6) := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-- `|K3| = p^3`. -/
theorem card_K3_Fp : Fintype.card K3 = Fintype.card Fp ^ 3 := by
  -- (`ZMod.card` is instantiated at `Fp` by a `have`: rewriting with it directly makes
  -- Lean v4.35 run out of memory)
  have hF : Fintype.card Fp = goldilocks := ZMod.card goldilocks
  rw [card_K3, hF]

theorem chainExp (m : ℕ) (hm : m ≤ 516) : chainLen * (6 + 6) - m + m = 516 := by
  rw [chainLen_eq]; omega

/-- A chain set's size in `ℚ`, from the density of its predicate. -/
theorem card_chainSet_le_q {m : ℕ} (hm : m ≤ 258) (P : (Fin m → Fp) → Prop) [DecidablePred P]
    {c : ℚ} (hc : ((univ.filter P).card : ℚ) ≤ c * (Fintype.card Fp : ℚ) ^ m) :
    ((chainSet m P).card : ℚ) ≤ c * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by
  have h := card_chainSet_le hm P
  rw [filter_congr_decidable] at h
  have h' : ((chainSet m P).card : ℚ) ≤
      ((univ.filter P).card : ℚ) * (Fintype.card Fp : ℚ) ^ (chainLen * (6 + 6) - m) := by
    have := (Nat.cast_le (α := ℚ)).2 h
    rw [Nat.cast_mul, Nat.cast_pow] at this
    exact this
  have hp : (0 : ℚ) ≤ (Fintype.card Fp : ℚ) ^ (chainLen * (6 + 6) - m) := by positivity
  calc ((chainSet m P).card : ℚ)
      ≤ c * (Fintype.card Fp : ℚ) ^ m * (Fintype.card Fp : ℚ) ^ (chainLen * (6 + 6) - m) :=
        h'.trans (mul_le_mul_of_nonneg_right hc hp)
    _ = c * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by
        rw [mul_assoc, ← pow_add, ← pow_mul, add_comm m, chainExp m (by omega)]

theorem guard1_card (B : Finset K3) :
    ((guard1 B).card : ℚ) ≤ 1 / 2 ^ 134 * (Fintype.card Fp : ℚ) ^ 3 := by
  unfold guard1
  split_ifs with hB
  · have := (Nat.cast_le (α := ℚ)).2 hB
    rw [card_K3_Fp, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at this
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact_mod_cast this
  · simp only [card_empty, Nat.cast_zero]; positivity

theorem guard2_card (B : Finset (K3 × K3)) :
    ((guard2 B).card : ℚ) ≤ 1 / 2 ^ 134 * (Fintype.card Fp : ℚ) ^ 6 := by
  unfold guard2
  split_ifs with hB
  · have := (Nat.cast_le (α := ℚ)).2 hB
    rw [card_K3_Fp, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← pow_mul,
      show 3 * 2 = 6 from rfl] at this
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact_mod_cast this
  · simp only [card_empty, Nat.cast_zero]; positivity

theorem card_chal1Set (B : Finset K3) :
    ((chal1Set B).card : ℚ) ≤ 1 / 2 ^ 134 * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by
  classical
  unfold chal1Set
  refine card_chainSet_le_q (by norm_num) _ ?_
  have h := card_filter_K3 (guard1 B)
  rw [show (univ.filter fun u : Fin 3 → Fp => chalAt u 0 ∈ guard1 B) =
    (univ.filter fun u : Fin 3 → Fp => chalAt u 0 ∈ guard1 B) from rfl]
  convert guard1_card B using 1
  exact_mod_cast congrArg (fun n : ℕ => (n : ℚ)) (by convert h using 2)

theorem card_chal2Set (B : Finset (K3 × K3)) :
    ((chal2Set B).card : ℚ) ≤ 1 / 2 ^ 134 * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by
  classical
  unfold chal2Set
  refine card_chainSet_le_q (by norm_num) _ ?_
  have h := card_filter_K3K3 (guard2 B)
  convert guard2_card B using 1
  exact_mod_cast congrArg (fun n : ℕ => (n : ℚ)) (by convert h using 2)

/-! ## The query chains -/

open Classical in
theorem card_query_pred (L : ℕ) (pass : Finset ℕ) :
    (univ.filter fun u : Fin (numQueries + 1) → Fp =>
        (u 0).val % 2 ^ queryPowBits = 0 ∧
          ∀ j : Fin numQueries, (u j.succ).val % 2 ^ L ∈ pass).card =
      (univ.filter fun a : Fp => a.val % 2 ^ queryPowBits ∈ ({0} : Finset ℕ)).card *
        (univ.filter fun a : Fp => a.val % 2 ^ L ∈ pass).card ^ numQueries := by
  let t : Fin (numQueries + 1) → Finset Fp := fun s =>
    if s = 0 then univ.filter fun a : Fp => a.val % 2 ^ queryPowBits ∈ ({0} : Finset ℕ)
    else univ.filter fun a : Fp => a.val % 2 ^ L ∈ pass
  have h : (univ.filter fun u : Fin (numQueries + 1) → Fp =>
        (u 0).val % 2 ^ queryPowBits = 0 ∧
          ∀ j : Fin numQueries, (u j.succ).val % 2 ^ L ∈ pass) = Fintype.piFinset t := by
    ext u
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · rintro ⟨h0, hj⟩ s
      refine Fin.cases ?_ (fun j => ?_) s
      · simp [h0]
      · simp [Fin.succ_ne_zero, hj j]
    · intro hs
      refine ⟨by simpa using hs 0, fun j => ?_⟩
      have := hs j.succ
      simpa [Fin.succ_ne_zero] using this
  rw [h, Fintype.card_piFinset, Fin.prod_univ_succ]
  simp only [t, ite_eq_left rfl, Fin.succ_ne_zero, ite_false, prod_const, card_univ, Fintype.card_fin]

theorem card_query_pred' (L : ℕ) (pass : Finset ℕ) {p : ℕ} (hp : Fintype.card Fp = p) :
    (univ.filter fun u : Fin (numQueries + 1) → Fp =>
        (u 0).val % 2 ^ queryPowBits = 0 ∧
          ∀ j : Fin numQueries, (u j.succ).val % 2 ^ L ∈ pass).card ≤
      (p / 2 ^ 22 + 1) * (pass.card * (p / 2 ^ L + 1)) ^ numQueries := by
  rw [card_query_pred]
  exact Nat.mul_le_mul ((card_filter_mod_le queryPowBits {0} hp).trans (by simp [queryPowBits]))
    (Nat.pow_le_pow_left (card_filter_mod_le L pass hp) _)

theorem query_count_le' (p n0 n1 pc L n : ℕ) (hp : 0 < p) (hL : L ≤ 32)
    (hpass : 4 * pc ≤ 3 * 2 ^ L) (h0 : n0 ≤ p / 2 ^ 22 + 1) (h1 : n1 ≤ pc * (p / 2 ^ L + 1)) :
    (n0 : ℚ) * (n1 : ℚ) ^ n ≤
      ((1 / 2 ^ 22 + 1 / p) * (3 / 4 * (1 + 2 ^ 32 / p)) ^ n) * (p : ℚ) ^ (n + 1) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp
  have hdiv : ∀ b : ℕ, (((p / 2 ^ b : ℕ) : ℚ)) ≤ (p : ℚ) / 2 ^ b := fun b => by
    exact_mod_cast Nat.cast_div_le
  have c0 : (n0 : ℚ) ≤ p * (1 / 2 ^ 22 + 1 / p) := by
    have := (Nat.cast_le (α := ℚ)).2 h0
    push_cast at this
    have e : (p : ℚ) * (1 / 2 ^ 22 + 1 / p) = p / 2 ^ 22 + 1 := by field_simp
    rw [e]
    have := hdiv 22
    push_cast at this
    linarith
  have c1 : (n1 : ℚ) ≤ p * (3 / 4 * (1 + 2 ^ 32 / p)) := by
    have := (Nat.cast_le (α := ℚ)).2 h1
    push_cast at this
    have hpc : (pc : ℚ) ≤ 3 / 4 * 2 ^ L := by
      have := (Nat.cast_le (α := ℚ)).2 hpass
      push_cast at this
      linarith
    have h2L : (2 : ℚ) ^ L ≤ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) hL
    have hL0 : (0 : ℚ) < 2 ^ L := by positivity
    have hdL := hdiv L
    calc (n1 : ℚ) ≤ (pc : ℚ) * (((p / 2 ^ L : ℕ) : ℚ) + 1) := this
      _ ≤ 3 / 4 * 2 ^ L * ((p : ℚ) / 2 ^ L + 1) := by
          gcongr
      _ = 3 / 4 * ((p : ℚ) + 2 ^ L) := by field_simp
      _ ≤ 3 / 4 * ((p : ℚ) + 2 ^ 32) := by gcongr
      _ = p * (3 / 4 * (1 + 2 ^ 32 / p)) := by field_simp
  calc (n0 : ℚ) * (n1 : ℚ) ^ n
      ≤ (p * (1 / 2 ^ 22 + 1 / p)) * (p * (3 / 4 * (1 + 2 ^ 32 / p))) ^ n := by
        gcongr
    _ = ((1 / 2 ^ 22 + 1 / p) * (3 / 4 * (1 + 2 ^ 32 / p)) ^ n) * (p : ℚ) ^ (n + 1) := by
        rw [mul_pow, pow_succ]
        ring

theorem card_querySet (L : ℕ) (pass : Finset ℕ) :
    ((querySet L pass).card : ℚ) ≤
      queryDensity (Fintype.card Fp) * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by
  have hq0 : 0 ≤ queryDensity (Fintype.card Fp) := by unfold queryDensity; positivity
  unfold querySet
  split_ifs with hc
  swap
  · simp only [card_empty, Nat.cast_zero]; positivity
  obtain ⟨hL, hpass⟩ := hc
  refine card_chainSet_le_q (by unfold numQueries; norm_num) _ ?_
  obtain ⟨p, hp⟩ : ∃ p, Fintype.card Fp = p := ⟨_, rfl⟩
  have h := card_query_pred' L pass hp
  have hq := query_count_le' p (p / 2 ^ 22 + 1) (pass.card * (p / 2 ^ L + 1)) pass.card L
    numQueries (hp ▸ Fintype.card_pos) hL hpass le_rfl le_rfl
  have h' := (Nat.cast_le (α := ℚ)).2 h
  rw [Nat.cast_mul, Nat.cast_pow] at h'
  rw [hp]
  exact h'.trans hq

/-! ## The bad chains -/

theorem card_roundChains (h : Hist 6) (bs : List (List Fp)) :
    ((roundChains h bs).card : ℚ) ≤ 1 / 2 ^ 134 * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by
  unfold roundChains
  dsimp only
  have hz : (0 : ℚ) ≤ 1 / 2 ^ 134 * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by positivity
  split_ifs
  · exact card_chal2Set _
  · exact card_chal1Set _
  · exact card_chal1Set _
  · exact card_chal1Set _
  · exact card_chal1Set _
  · simp only [card_empty, Nat.cast_zero]; exact hz
  · simp only [card_empty, Nat.cast_zero]; exact hz

theorem card_queryChains (h : Hist 6) (bs : List (List Fp)) :
    ((queryChains h bs).card : ℚ) ≤
      queryDensity (Fintype.card Fp) * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by
  have hq0 : 0 ≤ queryDensity (Fintype.card Fp) := by unfold queryDensity; positivity
  unfold queryChains
  dsimp only
  split_ifs
  · exact card_querySet _ _
  · simp only [card_empty, Nat.cast_zero]; positivity

/-- **The bad chains are at most a fraction `2^-134 + queryDensity p` of all chains.** -/
theorem card_chainBadV4_le (h : Hist 6) (q : Query St12) :
    ((chainBadV4 h q).card : ℚ) ≤
      (1 / 2 ^ 134 + queryDensity (Fintype.card Fp)) * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by
  classical
  have hq0 : 0 ≤ queryDensity (Fintype.card Fp) := by unfold queryDensity; positivity
  have hz : (0 : ℚ) ≤ (1 / 2 ^ 134 + queryDensity (Fintype.card Fp)) *
      ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by positivity
  unfold chainBadV4
  rcases q with x | y
  · simp only
    split
    · calc (((roundChains h _ ∪ queryChains h _).card : ℕ) : ℚ)
          ≤ ((roundChains h _).card : ℚ) + ((queryChains h _).card : ℚ) := by
            exact_mod_cast card_union_le _ _
        _ ≤ _ := by
            rw [add_mul]
            exact add_le_add (card_roundChains _ _) (card_queryChains _ _)
    · simp only [card_empty, Nat.cast_zero]; exact hz
  · simp only [card_empty, Nat.cast_zero]; exact hz

end Verifier.V4.Ipm
