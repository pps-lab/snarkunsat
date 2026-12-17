import Verifier.Proof.Hash.Defs

/-!
# The collision bad set: size and probability

* `card_collBad_le`: `collBad h q` has at most `75·(|h| + 1)·p⁴` elements: at most
  `75·(|h| + 1)` targets (`length_targets_le`), each the set of states with one given half
  (`card_half_le`, at most `p⁴` states).
* `prob_hitsBad_le_len`: the union bound along the query tree (`card_hitsE_le`) for a bad
  set whose size is bounded only for histories shorter than the query bound.
* `prob_coll_le_exact`, `prob_coll_le`: the probability of a collision.

The counting is symbolic in `p = Fintype.card Fp`; the only numeral facts used are
`p ≥ 15·2^60` and arithmetic on powers of two.
-/

namespace Verifier.Hash

open OracleComp Finset

/-! ## Halves -/

theorem ext_lo_hi {a b : St} (hl : lo a = lo b) (hh : hi a = hi b) : a = b := by
  funext i
  fin_cases i
  · exact congrFun hl 0
  · exact congrFun hl 1
  · exact congrFun hl 2
  · exact congrFun hl 3
  · exact congrFun hh 0
  · exact congrFun hh 1
  · exact congrFun hh 2
  · exact congrFun hh 3

theorem card_blk : Fintype.card Blk = Fintype.card Fp ^ 4 := by
  simp

set_option linter.constructorNameAsVariable false in
/-- The states with a given half: at most `p⁴`. -/
theorem card_half_le (s : Bool) (b : Blk) : (halfSet s b).card ≤ Fintype.card Fp ^ 4 := by
  have hinj : Set.InjOn (fun a => half (!s) a) ↑(halfSet s b) := by
    intro a ha a' ha' he
    simp only [halfSet, coe_filter, mem_univ, true_and] at ha ha'
    cases s
    · exact ext_lo_hi (ha.trans ha'.symm) he
    · exact ext_lo_hi he (ha.trans ha'.symm)
  calc _ ≤ (univ : Finset Blk).card := card_le_card_of_injOn _ (fun a _ => by simp) hinj
    _ = Fintype.card Blk := card_univ
    _ = _ := card_blk

/-! ## Counting targets -/

theorem length_flatMap_const {β γ : Type} (l : List β) (f : β → List γ) (k : ℕ)
    (hf : ∀ a, (f a).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, hf, ih]; ring

theorem length_pts (h : Hist) (q : Query St) : (pts h q).length = 2 * h.length + 1 := by
  simp only [pts, List.length_cons]
  rw [length_flatMap_const _ _ 2 (fun _ => rfl)]

theorem length_blocks (h : Hist) (q : Query St) :
    (blocks h q).length = 4 * h.length + 3 := by
  simp only [blocks, List.length_cons]
  rw [length_flatMap_const _ _ 2 (fun _ => rfl), length_pts]
  ring

theorem length_windows_le (h : Hist) (q : Query St) :
    (windows h q).length ≤ 3 * (h.length + 1) := by
  simp only [windows, List.length_flatMap]
  have : ∀ l : List St, (l.map fun x' => (match findPred h x' with
      | some (_, xc, _) => [window 1 xc x', window 2 xc x', window 3 xc x']
      | none => []).length).sum ≤ 3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have : (match findPred h x with
          | some (_, xc, _) => [window 1 xc x, window 2 xc x, window 3 xc x]
          | none => []).length ≤ 3 := by
        split <;> simp
      omega
  refine (this _).trans ?_
  simp

theorem length_targets_le (h : Hist) (q : Query St) :
    (targets h q).length ≤ 75 * (h.length + 1) := by
  have hb := length_blocks h q
  have hw := length_windows_le h q
  simp only [targets, List.length_append, List.length_map]
  rw [length_flatMap_const _ _ (2 * (blocks h q).length)
    (fun _ => length_flatMap_const _ _ 2 (fun _ => rfl))]
  have : offsets.length = 9 := by simp [offsets]
  rw [this, hb]
  omega

/-- **Size of the collision bad set.** -/
theorem card_collBad_le' (h : Hist) (q : Query St) :
    (collBad h q).card ≤ 75 * (h.length + 1) * Fintype.card Fp ^ 4 := by
  unfold collBad
  refine card_biUnion_le.trans ?_
  have h1 := sum_le_card_nsmul (targets h q).toFinset (fun sb => (halfSet sb.1 sb.2).card)
    (Fintype.card Fp ^ 4) (fun sb _ => card_half_le sb.1 sb.2)
  rw [smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (length_targets_le h q)))

/-! ## The union bound with a length-dependent bad set -/

section Generic

variable {D α : Type} [Fintype D] [DecidableEq D]

open Verifier.IPM in
/-- `prob_hitsBad_le`, with the size of the bad set bounded only for histories shorter than
the query bound, and the sharper `n · b / (|D| − n)`. -/
theorem prob_hitsBad_le_len (A : OracleComp D α) {n b : ℕ} (hA : A.Bounded n) (bad : BadSet D)
    (hb : ∀ h q, h.length < n → (bad h q).card ≤ b) (hn : n < Fintype.card D) :
    probPerm (fun π => HitsBad bad (A.trace π)) ≤ n * (b / ((Fintype.card D : ℚ) - n)) := by
  classical
  have hnN : (n : ℚ) < Fintype.card D := by exact_mod_cast hn
  have hε : (0 : ℚ) ≤ b / ((Fintype.card D : ℚ) - n) :=
    div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hE : ∀ (h : List (Query D × D)) q, h.length < n →
      (((consistentPerms (edges h)).filter fun π => badE bad h q (answer π q) π).card : ℚ) ≤
        b / ((Fintype.card D : ℚ) - n) * (consistentPerms (edges h)).card := by
    intro h q hh
    by_cases hq : Fresh h q
    · rw [card_filter_eq_sum_query h q]
      push_cast
      calc ∑ a, ((((consistentPerms (edges (h ++ [(q, a)]))).filter
              fun π => badE bad h q (answer π q) π).card : ℕ) : ℚ)
          ≤ ∑ a, if a ∈ bad h q then
              ((consistentPerms (edges h)).card : ℚ) / ((Fintype.card D : ℚ) - n) else 0 := by
            refine sum_le_sum fun a _ => ?_
            split_ifs with ha
            · exact (Nat.cast_le.2 (card_filter_le _ _)).trans
                (card_fresh_le_div hq a hh.le hn)
            · rw [filter_eq_empty_iff.2 fun π hπ hP => by
                rw [(mem_consistentPerms_edges_append.1 hπ).2] at hP
                exact ha hP.2]
              simp
        _ = (bad h q).card *
              (((consistentPerms (edges h)).card : ℚ) / ((Fintype.card D : ℚ) - n)) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
        _ ≤ b * (((consistentPerms (edges h)).card : ℚ) / ((Fintype.card D : ℚ) - n)) := by
            gcongr
            exact_mod_cast hb h q hh
        _ = _ := by ring
    · rw [filter_false_of_mem (fun π _ hP => hq hP.1)]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg hε (Nat.cast_nonneg _)
  have key := card_hitsE_le (badE bad) hε hE A hA [] (by simp)
  rw [consistentPerms_edges_nil, card_univ] at key
  refine probPerm_le_of_card ?_
  refine le_trans (le_of_eq (congrArg (fun s : Finset _ => ((s.card : ℕ) : ℚ)) ?_))
    (key.trans (le_of_eq (by ring)))
  ext π
  simp [hitsBad_iff]

end Generic

/-! ## The probability of a collision -/

theorem card_fp_ge : 15 * 2 ^ 60 ≤ Fintype.card Fp := by
  rw [ZMod.card]
  norm_num [Soundness.Model.goldilocks]

theorem card_st : Fintype.card St = Fintype.card Fp ^ 8 := by
  simp

/-- **Probability of a collision**, exact form. -/
theorem prob_coll_le_exact' {α : Type} (A : OracleComp St α) {n : ℕ} (hA : A.Bounded n)
    (hn : n < Fintype.card Fp ^ 8) :
    probPerm (fun π => ¬ NoColl (A.trace π)) ≤
      n * (75 * n * Fintype.card Fp ^ 4 / ((Fintype.card Fp : ℚ) ^ 8 - n)) := by
  have key := prob_hitsBad_le_len A hA collBad (b := 75 * n * Fintype.card Fp ^ 4)
    (fun h q hh => (card_collBad_le' h q).trans (by gcongr; omega)) (by rw [card_st]; exact hn)
  simp only [NoColl, not_not]
  rw [card_st] at key
  push_cast at key
  exact key

/-- The arithmetic: `n · 75·n·p⁴/(p⁸ − n) ≤ n / 2^120` for `p ≥ 15·2^60`, `n ≤ 2^128`. -/
theorem coll_arith (p n : ℕ) (hp : 15 * 2 ^ 60 ≤ p) (hn : n ≤ 2 ^ 128) :
    (n : ℚ) * (75 * n * p ^ 4 / ((p : ℚ) ^ 8 - n)) ≤ n / 2 ^ 120 := by
  have hp0 : (15 * 2 ^ 60 : ℚ) ≤ p := by exact_mod_cast hp
  set P : ℚ := (p : ℚ) ^ 4 with hP
  have hP0 : (50625 * 2 ^ 240 : ℚ) ≤ P := by
    have : ((15 * 2 ^ 60 : ℚ)) ^ 4 ≤ (p : ℚ) ^ 4 := pow_le_pow_left₀ (by norm_num) hp0 4
    calc (50625 * 2 ^ 240 : ℚ) = (15 * 2 ^ 60) ^ 4 := by norm_num
      _ ≤ _ := this
  have hnq : (n : ℚ) ≤ 2 ^ 128 := by exact_mod_cast hn
  have hp8 : ((p : ℚ) ^ 8) = P * P := by rw [hP]; ring
  rw [hp8]
  have hbig : (76 * 2 ^ 248 : ℚ) ≤ P := le_trans (by norm_num) hP0
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have h2 : (n : ℚ) ≤ 2 ^ 248 * P := by nlinarith
  have h1 : 75 * (n : ℚ) * 2 ^ 120 ≤ 75 * 2 ^ 248 := by nlinarith
  have h3 : 75 * (n : ℚ) * 2 ^ 120 * P + n ≤ P * P := by nlinarith
  have hden : (0 : ℚ) < P * P - n := by nlinarith
  rw [show (n : ℚ) * (75 * n * P / (P * P - n)) = 75 * n * n * P / (P * P - n) by ring]
  rw [div_le_div_iff₀ hden (by norm_num)]
  nlinarith

theorem coll_lt (p n : ℕ) (hp : 15 * 2 ^ 60 ≤ p) (hn : n ≤ 2 ^ 128) : n < p ^ 8 := by
  have h1 : (2 : ℕ) ^ 128 < (15 * 2 ^ 60) ^ 8 := by norm_num
  have h2 : (15 * 2 ^ 60) ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left hp 8
  omega

/-- **Probability of a collision**: at most `n · 2^-120` for `n ≤ 2^128` queries. -/
theorem prob_coll_le' {α : Type} (A : OracleComp St α) {n : ℕ} (hA : A.Bounded n)
    (hn : n ≤ 2 ^ 128) :
    probPerm (fun π => ¬ NoColl (A.trace π)) ≤ n / 2 ^ 120 :=
  (prob_coll_le_exact' A hA (coll_lt _ n card_fp_ge hn)).trans
    (coll_arith _ n card_fp_ge hn)

end Verifier.Hash
