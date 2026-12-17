import Verifier.V4.Exec.ZkFri
import Verifier.V4.Proof.Pcs.Main

/-!
# What an accepting `openInputWith` establishes (any batch-opening check)

`openInputWith opened check` (`V4/Exec/ZkFri.lean`) is `openInput` with the batch opening's rows
read through `opened` and its authentication abstracted as `check`.  `openInputWith_spec` is
`openInput_spec` (`Pcs/OpenInput.lean`) for it: the facts are those of `OpenInputOK`, with the
Merkle check replaced by `check` and the opened rows read through `toBOs opened input`, the
non-ZK batch openings with the same rows (no path), so that the non-ZK objects (`qt`, `pxOf`,
`accSum`, `RoInv`) and the loop lemmas of the matrices (`matLoop`, `dimsLoop`) are reused.

Only the commitment loop's body mentions the check: `rndBodyW` is `OI.rndBody` with it
abstracted (`openInputWith_eq`, by `rfl`), `rndStepW` is `rndStep`.
-/

set_option autoImplicit false

namespace Verifier.V4.ZkPcs

open Verifier.V4.Pcs Verifier.V4.Pcs.OI Verifier.Fri Finset Soundness.Model

set_option linter.unusedVariables false

variable {B : Type} [Inhabited B]

/-- The non-ZK batch openings with the same opened rows (and no path). -/
def toBOs (opened : B → Array (Array FE)) (input : Array B) : Array BatchOpening :=
  input.map fun b => ⟨opened b, #[]⟩

theorem toBOs_getD (opened : B → Array (Array FE)) (input : Array B) {a : ℕ} (ha : a < input.size) :
    (toBOs opened input).getD a default = ⟨opened (input.getD a default), #[]⟩ := by
  rw [getD_eq_getElem_arr (by simpa [toBOs] using ha), getD_eq_getElem_arr ha]
  simp [toBOs]

/-- The commitment loop of `openInputWith`. -/
def rndBodyW (opened : B → Array (Array FE))
    (check : Commitment → List (Nat × Nat) → Nat → B → Prog Bool)
    (L index : Nat) (alpha : EF3) : RoundClaim × B →
    Option (Option (List (Nat × EF3))) × Array (Nat × EF3 × EF3) →
      Prog (ForInStep (Option (Option (List (Nat × EF3))) × Array (Nat × EF3 × EF3))) := fun x __s =>
  have __r := __s.fst;
  have ro := __s.snd;
  match x with
  | (rnd, bo) =>
    if ((opened bo).size != rnd.mats.length) = true then pure (ForInStep.done (some none, ro))
    else
      have dims := [];
      do
      let __s ← forIn rnd.mats (none, dims) dimsBody
      have __r : Option (Option (List (Nat × EF3))) := __s.fst
      have dims : List (Nat × Nat) := __s.snd
      brk __r (fun r => pure (ForInStep.done (some r, ro)))
        (fun _ =>
          have maxLh := List.foldl max 0 (List.map (fun x => x.logSize + logBlowup) rnd.mats);
          have reducedIndex := index >>> (L - maxLh);
          do
          let __do_lift ← check rnd.commit dims reducedIndex bo
          if (!__do_lift) = true then pure (ForInStep.done (some none, ro))
            else do
              let __s ← forIn (rnd.mats.zip (opened bo).toList) (none, ro) (matBody L index alpha)
              have __r : Option (Option (List (Nat × EF3))) := __s.fst
              have ro : Array (Nat × EF3 × EF3) := __s.snd
              brk __r (fun r => pure (ForInStep.done (some r, ro)))
                (fun _ => pure (ForInStep.yield (none, ro))))

theorem openInputWith_eq (opened : B → Array (Array FE))
    (check : Commitment → List (Nat × Nat) → Nat → B → Prog Bool) (L index : Nat) (alpha : EF3)
    (input : Array B) (rounds : List RoundClaim) :
    openInputWith opened check L index alpha input rounds =
      if (input.size != rounds.length) = true then pure none
      else forIn (rounds.zip input.toList) (none, #[]) (rndBodyW opened check L index alpha) >>= post :=
  rfl

/-! ## One commitment -/

/-- **One commitment**: an early `return none`, or the Merkle check passed (with its calls in
`W`) and the accumulator absorbs the commitment's terms. -/
theorem rndStepW (f : S12 → S12) (W : List (S12 × S12)) (L index : ℕ) (alpha : EF3)
    (opened : B → Array (Array FE)) (check : Commitment → List (Nat × Nat) → Nat → B → Prog Bool)
    (input : Array B) (a : ℕ) (ha : a < input.size) (rnd : RoundClaim) (bo : B)
    (hbo : input.getD a default = bo) (P : List Term) (Hs : List ℕ)
    (r0 : Option (Option (List (ℕ × EF3)))) (ro : Array (ℕ × EF3 × EF3))
    (hinv : RoInv alpha.toK3 (qt L index (toBOs opened input)) P Hs ro.toList)
    (hW : ∀ e ∈ (rndBodyW opened check L index alpha (rnd, bo) (r0, ro)).log f, e ∈ W) :
    (∃ ro', (rndBodyW opened check L index alpha (rnd, bo) (r0, ro)).eval f = .done (some none, ro')) ∨
      ∃ ro', (rndBodyW opened check L index alpha (rnd, bo) (r0, ro)).eval f = .yield (none, ro') ∧
        RoInv alpha.toK3 (qt L index (toBOs opened input)) (P ++ roundTerms a rnd)
          (Hs ++ rnd.mats.map (·.logSize + logBlowup)) ro'.toList ∧
        (∀ t ∈ roundTerms a rnd, t.z.toK3 ≠ xAt L index t.lh) ∧
        (opened bo).size = rnd.mats.length ∧
        (check rnd.commit (dimsOf rnd) (index >>> (L - maxLhOf rnd)) bo).eval f = true ∧
        ∀ e ∈ (check rnd.commit (dimsOf rnd) (index >>> (L - maxLhOf rnd)) bo).log f, e ∈ W := by
  unfold rndBodyW at hW ⊢
  dsimp only at hW ⊢
  by_cases hs : ((opened bo).size != rnd.mats.length) = true
  · left; rw [ite_eq_left hs]; exact ⟨_, rfl⟩
  rw [ite_eq_right hs] at hW ⊢
  have hsz : (opened bo).size = rnd.mats.length := by simpa using hs
  rw [Prog.eval_bind]
  rw [Prog.log_bind] at hW
  have hd := dimsLoop f rnd.mats
  generalize (forIn rnd.mats (none, []) dimsBody).eval f = ds at hd hW ⊢
  rcases hd with hd | ⟨hd1, hd2⟩
  · left; rw [hd]; exact ⟨_, rfl⟩
  rw [hd1] at hW ⊢
  dsimp only [brk] at hW ⊢
  rw [hd2] at hW ⊢
  rw [Prog.eval_bind]
  rw [Prog.log_bind] at hW
  have hmW : ∀ e ∈ (check rnd.commit (dimsOf rnd) (index >>> (L - maxLhOf rnd)) bo).log f,
      e ∈ W :=
    fun e he => hW e (List.mem_append_right _ (List.mem_append_left _ he))
  generalize hmb : Prog.eval f (check rnd.commit _ _ bo) = mb
  have hmb' : (check rnd.commit (dimsOf rnd) (index >>> (L - maxLhOf rnd)) bo).eval f = mb := hmb
  cases mb
  · left; exact ⟨_, rfl⟩
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [Prog.eval_bind]
  have hml := matLoop f L index alpha (toBOs opened input) a rnd ⟨opened bo, #[]⟩
    (by rw [toBOs_getD opened input ha, hbo]) hsz P Hs ro hinv
  generalize (forIn (rnd.mats.zip (opened bo).toList) (none, ro) (matBody L index alpha)).eval f
    = ms at hml ⊢
  rcases hml with h1 | ⟨h1, h2, h3⟩
  · left; rw [h1]; exact ⟨_, rfl⟩
  · right; rw [h1]
    exact ⟨_, rfl, h2, h3, hsz, hmb', hmW⟩

/-! ## The whole of `openInput` -/

/-- **What an accepting `openInput` establishes** (with every call in `W`). -/
structure OpenInputOKW (opened : B → Array (Array FE))
    (check : Commitment → List (Nat × Nat) → Nat → B → Prog Bool)
    (f : S12 → S12) (W : List (S12 × S12)) (L index : ℕ) (alpha : EF3)
    (input : Array B) (rounds : List RoundClaim) (ro : List (ℕ × EF3)) : Prop where
  /-- One batch opening per commitment. -/
  size : input.size = rounds.length
  /-- One opened row per matrix. -/
  osize : ∀ a < rounds.length,
    (opened (input.getD a default)).size = (rounds.getD a default).mats.length
  /-- Every commitment's check passed, with its calls in `W`. -/
  merkle : ∀ a < rounds.length,
    (check (rounds.getD a default).commit (dimsOf (rounds.getD a default))
      (index >>> (L - maxLhOf (rounds.getD a default))) (input.getD a default)).eval f = true ∧
    ∀ e ∈ (check (rounds.getD a default).commit (dimsOf (rounds.getD a default))
      (index >>> (L - maxLhOf (rounds.getD a default))) (input.getD a default)).log f, e ∈ W
  /-- No opening point is the queried point. -/
  avoid : ∀ t ∈ termList rounds, t.z.toK3 ≠ xAt L index t.lh
  /-- Strictly decreasing heights. -/
  sorted : ro.Pairwise (fun p q => q.1 < p.1)
  /-- The heights are the opened heights. -/
  heights : ∀ h, h ∈ heightsOf rounds ↔ ∃ v, (h, v) ∈ ro
  /-- The reduced opening of each height. -/
  value : ∀ p ∈ ro, p.2.toK3 = accSum alpha.toK3 (qt L index (toBOs opened input)) (termsAt rounds p.1)

/-- **`openInput` accepted.** -/
theorem openInputWith_spec {opened : B → Array (Array FE)}
    {check : Commitment → List (Nat × Nat) → Nat → B → Prog Bool}
    {f : S12 → S12} {W : List (S12 × S12)} {L index : ℕ} {alpha : EF3}
    {input : Array B} {rounds : List RoundClaim} {ro : List (ℕ × EF3)}
    (h : (openInputWith opened check L index alpha input rounds).eval f = some ro)
    (hW : ∀ e ∈ (openInputWith opened check L index alpha input rounds).log f, e ∈ W) :
    OpenInputOKW opened check f W L index alpha input rounds ro := by
  rw [openInputWith_eq] at h hW
  by_cases hs : (input.size != rounds.length) = true
  · rw [ite_eq_left hs] at h; cases h
  rw [ite_eq_right hs] at h hW
  have hsz : input.size = rounds.length := by simpa using hs
  rw [Prog.eval_bind] at h
  rw [Prog.log_bind] at hW
  have hlen : (rounds.zip input.toList).length = rounds.length := by simp [hsz]
  have key := forIn_inv f (rounds.zip input.toList) (none, #[]) (rndBodyW opened check L index alpha) W
    (fun e he => hW e (List.mem_append_left _ he))
    (fun j (s : Option (Option (List (ℕ × EF3))) × Array (ℕ × EF3 × EF3)) =>
      s.1 = none ∧
      RoInv alpha.toK3 (qt L index (toBOs opened input))
          ([] ++ (List.range j).flatMap fun a => roundTerms a (rounds.getD a default))
          ([] ++ (rounds.take j).flatMap fun rnd => rnd.mats.map (·.logSize + logBlowup))
          s.2.toList ∧
      (∀ t ∈ (List.range j).flatMap (fun a => roundTerms a (rounds.getD a default)),
        t.z.toK3 ≠ xAt L index t.lh) ∧
      ∀ a < j, (opened (input.getD a default)).size = (rounds.getD a default).mats.length ∧
        (check (rounds.getD a default).commit (dimsOf (rounds.getD a default))
          (index >>> (L - maxLhOf (rounds.getD a default))) (input.getD a default)).eval f = true ∧
        ∀ e ∈ (check (rounds.getD a default).commit (dimsOf (rounds.getD a default))
          (index >>> (L - maxLhOf (rounds.getD a default))) (input.getD a default)).log f, e ∈ W)
    (fun s => s.1 = some none)
    ⟨rfl, ⟨by simp, by simp, by simp, by simp⟩, by simp, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
    (fun j hj st hst hbW => by
      obtain ⟨-, hI, hav, hfacts⟩ := hst
      have hj' : j < rounds.length := hlen ▸ hj
      have hji : j < input.size := hsz ▸ hj'
      have hel : (rounds.zip input.toList)[j] = (rounds[j], input[j]) := by simp
      rw [hel] at hbW ⊢
      obtain ⟨r0, ro0⟩ := st
      have hbo : input.getD j default = input[j] := getD_eq_getElem_arr hji _
      have hgd : rounds.getD j default = rounds[j] := getD_eq_getElem_list hj'
      rcases rndStepW f W L index alpha opened check input j hji rounds[j] input[j] hbo _ _ r0 ro0 hI
        hbW with
        ⟨ro', h⟩ | ⟨ro', h, hI', hav', hos, hmv, hmW⟩
      · right; exact ⟨_, h, rfl⟩
      · left
        refine ⟨_, h, rfl, ?_, ?_, ?_⟩
        · rw [flatMap_range_succ, List.take_add_one, List.getElem?_eq_getElem hj', hgd,
            Option.toList_some, List.flatMap_append, List.flatMap_singleton,
            ← List.append_assoc, ← List.append_assoc]
          exact hI'
        · intro t ht
          rw [flatMap_range_succ, List.mem_append, hgd] at ht
          rcases ht with ht | ht
          · exact hav t ht
          · exact hav' t ht
        · intro a ha
          rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
          · exact hfacts a ha
          · rw [hbo, hgd]; exact ⟨hos, hmv, hmW⟩)
  generalize hs0 : (forIn (rounds.zip input.toList) (none, #[]) (rndBodyW opened check L index alpha)).eval f
    = s at key h
  rcases key with ⟨h1, hI, hav, hfacts⟩ | h1
  swap
  · simp only [post, brk, h1] at h
    cases h
  rw [hlen, List.take_length, List.nil_append, List.nil_append] at hI
  rw [hlen] at hav hfacts
  have hT : (List.range rounds.length).flatMap (fun a => roundTerms a (rounds.getD a default)) =
      termList rounds := rfl
  rw [hT] at hI hav
  -- after the commitment loop
  simp only [post, brk, h1] at h
  rw [Prog.eval_bind] at h
  have hvan : ((forIn s.2 (none, ()) vanBody).eval f).1 = none ∨
      ((forIn s.2 (none, ()) vanBody).eval f).1 = some none := by
    rw [← Array.forIn_toList]
    refine forIn_inv f s.2.toList (none, ()) vanBody _ (fun e he => he) (fun _ s => s.1 = none)
      (fun s => s.1 = some none) rfl (fun j _ st _ _ => ?_)
    rcases s.2.toList[j] with ⟨lh, x1, acc⟩
    by_cases hc : (lh == logBlowup && !acc.isZero) = true
    · right; exact ⟨_, by simp only [vanBody, hc, ite_true]; rfl, rfl⟩
    · left; exact ⟨_, by simp only [vanBody, hc]; rfl, rfl⟩
  generalize (forIn s.2 (none, ()) vanBody).eval f = vs at h hvan
  rcases vs with ⟨_ | r, u⟩
  swap
  · dsimp only [brk] at h hvan
    rcases hvan with hvan | hvan
    · cases hvan
    · cases hvan; cases h
  dsimp only [brk] at h
  have hro := (Option.some.inj h).symm
  clear h
  subst hro
  set sorted := s.2.toList.mergeSort fun a b => decide (a.1 ≥ b.1) with hsorted
  have hperm : sorted.Perm s.2.toList := List.mergeSort_perm _ _
  have hmem : ∀ p, p ∈ sorted.map (fun x => (x.1, x.2.2)) ↔
      ∃ e ∈ s.2.toList, e.1 = p.1 ∧ e.2.2 = p.2 := by
    intro p
    rw [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e, hperm.mem_iff.1 he, rfl, rfl⟩
    · rintro ⟨e, he, h1, h2⟩; exact ⟨e, hperm.mem_iff.2 he, by rw [h1, h2]⟩
  have hflat : rounds.flatMap (fun rnd => rnd.mats.map (·.logSize + logBlowup)) =
      (rounds.flatMap (·.mats)).map (·.logSize + logBlowup) := by
    rw [List.map_flatMap]
  refine ⟨hsz, fun a ha => (hfacts a ha).1, fun a ha => (hfacts a ha).2, hav, ?_, ?_, ?_⟩
  · -- sorted, strictly decreasing
    have hp1 : sorted.Pairwise (fun a b => decide (a.1 ≥ b.1) = true) :=
      List.pairwise_mergeSort (fun a b c hab hbc => by simp at *; omega)
        (fun a b => by simp; omega) _
    have hnd : (sorted.map (·.1)).Nodup := (hperm.map _).nodup_iff.2 hI.nodup
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd
    rw [List.pairwise_map]
    refine (hp1.and hnd).imp fun ⟨h1, h2⟩ => ?_
    simp only [decide_eq_true_eq] at h1
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  · intro h
    rw [heightsOf, List.mem_toFinset, ← hflat, ← hI.mem]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e.2.2, (hmem _).2 ⟨e, he, rfl, rfl⟩⟩
    · rintro ⟨v, hv⟩
      obtain ⟨e, he, h1, -⟩ := (hmem _).1 hv
      exact ⟨e, he, h1⟩
  · intro p hp
    obtain ⟨e, he, h1, h2⟩ := (hmem _).1 hp
    rw [← h2, ← h1]
    exact (hI.val e he).2

end Verifier.V4.ZkPcs
