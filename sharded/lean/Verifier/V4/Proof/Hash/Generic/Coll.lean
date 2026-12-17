import Verifier.V4.Proof.Hash.Generic.Defs
import Verifier.Proof.Hash.Coll

/-!
# The collision bad set: size and probability (generic rate)

* `card_collBad_le`: `collBad h q` has at most `(17w + 7)·(|h| + 1)·p^w` elements: at most
  `2·(2w + 1)·(4|h| + 3) + (w − 1)·(|h| + 1) ≤ (17w + 7)·(|h| + 1)` targets
  (`length_targets_le`; `75` for `w = 4`, `109` for `w = 6`), each the set of states with one
  given half (`card_half_le`, at most `p^w` states).
* `prob_coll_le_exact`: the union bound along the query tree (`prob_hitsBad_le_len` of `Proof/Hash/Coll.lean`,
  from `card_hitsE_le` of `Proof/IPM/Basic.lean`): `n · (17w + 7)·n·p^w / (p^(2w) − n)`.
-/

namespace Verifier.HashW

open OracleComp Finset

variable {w : ℕ}

/-! ## Halves -/

theorem ext_lo_hi {a b : StW w} (hl : lo a = lo b) (hh : hi a = hi b) : a = b := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact congrFun hl i
  · exact congrFun hh i

theorem card_blk : Fintype.card (Blk w) = Fintype.card Fp ^ w := by
  simp

set_option linter.constructorNameAsVariable false in
/-- The states with a given half: at most `p^w`. -/
theorem card_half_le (s : Bool) (b : Blk w) : (halfSet s b).card ≤ Fintype.card Fp ^ w := by
  have hinj : Set.InjOn (fun a : StW w => half (!s) a) ((halfSet s b : Finset (StW w)) : Set (StW w)) := by
    intro a ha a' ha' he
    simp only [halfSet, coe_filter, mem_univ, true_and] at ha ha'
    cases s
    · exact ext_lo_hi (ha.trans ha'.symm) he
    · exact ext_lo_hi he (ha.trans ha'.symm)
  calc _ ≤ (univ : Finset (Blk w)).card := card_le_card_of_injOn _ (fun a _ => by simp) hinj
    _ = Fintype.card (Blk w) := card_univ
    _ = _ := card_blk

/-! ## Counting targets -/

open Verifier.Hash (length_flatMap_const) in
theorem length_pts (h : Hist w) (q : Query (StW w)) : (pts h q).length = 2 * h.length + 1 := by
  simp only [pts, List.length_cons]
  rw [length_flatMap_const _ _ 2 (fun _ => rfl)]

open Verifier.Hash (length_flatMap_const) in
theorem length_blocks (h : Hist w) (q : Query (StW w)) :
    (blocks h q).length = 4 * h.length + 3 := by
  simp only [blocks, List.length_cons]
  rw [length_flatMap_const _ _ 2 (fun _ => rfl), length_pts]
  ring

theorem length_windows_le (h : Hist w) (q : Query (StW w)) :
    (windows h q).length ≤ (w - 1) * (h.length + 1) := by
  simp only [windows, List.length_flatMap]
  have : ∀ l : List (StW w), (l.map fun x' => (match findPred h x' with
      | some (_, xc, _) => (List.range (w - 1)).map fun j => window (j + 1) xc x'
      | none => []).length).sum ≤ (w - 1) * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have : (match findPred h x with
          | some (_, xc, _) => (List.range (w - 1)).map fun j => window (j + 1) xc x
          | none => []).length ≤ w - 1 := by
        split <;> simp
      rw [Nat.mul_succ]
      omega
  refine (this _).trans ?_
  simp

theorem length_offsets (w : ℕ) : (offsets w).length = 2 * w + 1 := by
  simp [offsets]

/-- The number of targets: `(17w + 7)·(|h| + 1)` for `w ≥ 1`. -/
theorem length_targets_le [Rate w] (h : Hist w) (q : Query (StW w)) :
    (targets h q).length ≤ (17 * w + 7) * (h.length + 1) := by
  have hb := length_blocks h q
  have hw := length_windows_le h q
  simp only [targets, List.length_append, List.length_map]
  open Verifier.Hash in
  rw [length_flatMap_const _ _ (2 * (blocks h q).length)
    (fun _ => length_flatMap_const _ _ 2 (fun _ => rfl))]
  rw [length_offsets, hb]
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by have := Rate.pos (w := w); omega⟩
  simp only [Nat.add_sub_cancel] at hw
  nlinarith

/-- **Size of the collision bad set.** -/
theorem card_collBad_le [Rate w] (h : Hist w) (q : Query (StW w)) :
    (collBad h q).card ≤ (17 * w + 7) * (h.length + 1) * Fintype.card Fp ^ w := by
  unfold collBad
  refine card_biUnion_le.trans ?_
  have h1 := sum_le_card_nsmul (targets h q).toFinset (fun sb => (halfSet sb.1 sb.2).card)
    (Fintype.card Fp ^ w) (fun sb _ => card_half_le sb.1 sb.2)
  rw [smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right _
    ((List.toFinset_card_le _).trans (length_targets_le h q)))

/-! ## The probability of a collision -/

theorem card_st : Fintype.card (StW w) = Fintype.card Fp ^ (w + w) := by
  simp

/-- **Probability of a collision**, exact form. -/
theorem prob_coll_le_exact [Rate w] {α : Type} (A : OracleComp (StW w) α) {n : ℕ}
    (hA : A.Bounded n) (hn : n < Fintype.card Fp ^ (w + w)) :
    probPerm (fun π => ¬ NoColl (A.trace π)) ≤
      n * ((17 * w + 7) * n * Fintype.card Fp ^ w / ((Fintype.card Fp : ℚ) ^ (w + w) - n)) := by
  have key := Verifier.Hash.prob_hitsBad_le_len A hA collBad
    (b := (17 * w + 7) * n * Fintype.card Fp ^ w)
    (fun h q hh => (card_collBad_le h q).trans (by gcongr; omega)) (by rw [card_st]; exact hn)
  simp only [NoColl, not_not]
  rw [card_st] at key
  push_cast at key
  exact key

end Verifier.HashW
