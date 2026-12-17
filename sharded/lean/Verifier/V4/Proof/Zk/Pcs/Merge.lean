import Verifier.V4.Exec.ZkVerify
import Verifier.V4.Proof.Pcs.Main

/-!
# `mergeHidden`: the claims `HidingFriPcs::verify` hands to the inner check

`mergeHidden rounds h = some rounds'` (`V4/Exec/ZkVerify.lean`) appends to every point's claimed
values the random-codeword openings of that round, matrix and point.  `mergeHidden_eq`: then
every count matches (`MergeOK`) and `rounds'` is `rounds` with each matrix replaced by
`mergeMat` (same commitment, same log-size, same points, values `v ++ r`).  Consequences:

* `length_merge`, `merged_getD`: the shape of `rounds'`, round by round, matrix by matrix;
* `colsOf_mergeMat`: with every random-codeword vector of size `numRandomCodewords = 4`
  (`hiddenShapeOK`), a matrix's term count grows by `4` per opening point;
* `length_termsAt_merge`: hence the term count of each height.
-/

set_option autoImplicit false

namespace Verifier.V4.ZkPcs

open Verifier.V4.Pcs Finset

/-- A matrix with its random-codeword openings appended, point by point. -/
def mergeMat (mat : MatClaim) (hm : Array (Array EF3)) : MatClaim :=
  { mat with points := (mat.points.zip hm.toList).map fun ((z, v), r) => (z, v ++ r) }

/-- A round with its random-codeword openings appended, matrix by matrix. -/
def mergeRnd (rnd : RoundClaim) (hr : Array (Array (Array EF3))) : RoundClaim :=
  { rnd with mats := (rnd.mats.zip hr.toList).map fun (mat, hm) => mergeMat mat hm }

/-- Every count of `mergeHidden` matches. -/
structure MergeOK (rounds : List RoundClaim) (h : HiddenOpenings) : Prop where
  size : h.size = rounds.length
  mats : ∀ p ∈ rounds.zip h.toList, p.2.size = p.1.mats.length
  points : ∀ p ∈ rounds.zip h.toList, ∀ q ∈ p.1.mats.zip p.2.toList, q.2.size = q.1.points.length

theorem mapM_option_eq {α β : Type} {g : α → Option β} {G : α → β}
    (hG : ∀ x y, g x = some y → y = G x) :
    ∀ {l : List α} {l' : List β}, l.mapM g = some l' → l' = l.map G := by
  intro l
  induction l with
  | nil => intro l' h; simp at h; simp [h]
  | cons x l ih =>
    intro l' h
    rw [List.mapM_cons] at h
    rcases hx : g x with _ | y
    · rw [hx] at h; simp at h
    rw [hx] at h
    rcases hl : l.mapM g with _ | ys
    · rw [hl] at h; simp at h
    rw [hl] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    rw [← h, hG x y hx, ih hl, List.map_cons]

theorem mapM_option_mem {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM g = some l' → ∀ x ∈ l, ∃ y, g x = some y := by
  intro l
  induction l with
  | nil => intro l' _ x hx; simp at hx
  | cons x l ih =>
    intro l' h z hz
    rw [List.mapM_cons] at h
    rcases hx : g x with _ | y
    · rw [hx] at h; simp at h
    rw [hx] at h
    rcases hl : l.mapM g with _ | ys
    · rw [hl] at h; simp at h
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨y, hx⟩
    · exact ih hl z hz

/-- **`mergeHidden` accepted**: every count matches, and the merged claims are `mergeRnd`. -/
theorem mergeHidden_eq {rounds : List RoundClaim} {h : HiddenOpenings} {rounds' : List RoundClaim}
    (hm : mergeHidden rounds h = some rounds') :
    MergeOK rounds h ∧ rounds' = (rounds.zip h.toList).map fun p => mergeRnd p.1 p.2 := by
  unfold mergeHidden at hm
  by_cases hs : (h.size != rounds.length) = true
  · rw [ite_eq_left hs] at hm; cases hm
  rw [ite_eq_right hs] at hm
  have hsz : h.size = rounds.length := by simpa using hs
  -- the inner (matrix) level
  have hin : ∀ (rnd : RoundClaim) (hr : Array (Array (Array EF3))) (y : RoundClaim),
      (if hr.size != rnd.mats.length then none else
        (fun mats => { rnd with mats }) <$> (rnd.mats.zip hr.toList).mapM fun (mat, hm) =>
          if hm.size != mat.points.length then none else
          some { mat with points := (mat.points.zip hm.toList).map fun ((z, v), r) => (z, v ++ r) })
        = some y →
      hr.size = rnd.mats.length ∧
        (∀ q ∈ rnd.mats.zip hr.toList, q.2.size = q.1.points.length) ∧ y = mergeRnd rnd hr := by
    intro rnd hr y hy
    by_cases h1 : (hr.size != rnd.mats.length) = true
    · rw [ite_eq_left h1] at hy; cases hy
    rw [ite_eq_right h1] at hy
    rcases hl : (rnd.mats.zip hr.toList).mapM (fun (q : MatClaim × Array (Array EF3)) =>
        if q.2.size != q.1.points.length then none else
        some { q.1 with points := (q.1.points.zip q.2.toList).map fun ((z, v), r) => (z, v ++ r) })
      with _ | ms
    · rw [hl] at hy; simp at hy
    rw [hl] at hy
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hy
    refine ⟨by simpa using h1, fun q hq => ?_, ?_⟩
    · obtain ⟨y', hy'⟩ := mapM_option_mem hl q hq
      by_cases h2 : (q.2.size != q.1.points.length) = true
      · simp only [h2, ite_true] at hy'; cases hy'
      · simpa using h2
    · rw [← hy, mapM_option_eq (G := fun q => mergeMat q.1 q.2) (fun q y hq => by
        by_cases h2 : (q.2.size != q.1.points.length) = true
        · simp only [h2, ite_true] at hq; cases hq
        · simp only [h2, Bool.false_eq_true, ite_false, Option.some.injEq] at hq
          rw [← hq]; rfl) hl]
      rfl
  refine ⟨⟨hsz, fun p hp => ?_, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨y, hy⟩ := mapM_option_mem hm p hp
    exact (hin p.1 p.2 y hy).1
  · obtain ⟨y, hy⟩ := mapM_option_mem hm p hp
    exact (hin p.1 p.2 y hy).2.1
  · exact mapM_option_eq (fun p y hp => (hin p.1 p.2 y hp).2.2) hm

/-! ## Counting the merged terms -/

/-- Every random-codeword vector has `numRandomCodewords = 4` values. -/
def HidSize (h : HiddenOpenings) : Prop :=
  ∀ hr ∈ h, ∀ hm ∈ hr, ∀ r ∈ hm, r.size = numRandomCodewords

theorem mem_of_mem_zip_right {α β : Type} {l1 : List α} {l2 : List β} {p : α × β}
    (h : p ∈ l1.zip l2) : p.2 ∈ l2 := (List.of_mem_zip h).2

theorem mem_of_mem_zip_left {α β : Type} {l1 : List α} {l2 : List β} {p : α × β}
    (h : p ∈ l1.zip l2) : p.1 ∈ l1 := (List.of_mem_zip h).1

/-- The random-codeword shape check gives `HidSize`. -/
theorem hidSize_of_shape {airs : List Air} {h : HiddenOpenings} (hs : hiddenShapeOK airs h = true) :
    HidSize h := by
  unfold hiddenShapeOK at hs
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hs
  obtain ⟨hlen, hall⟩ := hs
  intro hr hhr hm hhm r hr'
  obtain ⟨a, ha, rfl⟩ := Array.getElem_of_mem hhr
  have ha' : a < (hiddenShape airs).length := by rw [← hlen]; exact ha
  have hmem : (h[a], (hiddenShape airs)[a]) ∈ h.toList.zip (hiddenShape airs) := by
    rw [List.mem_iff_getElem]; exact ⟨a, by simp [ha, ha'], by simp⟩
  obtain ⟨hsz, hall2⟩ := hall _ hmem
  obtain ⟨b, hb, rfl⟩ := Array.getElem_of_mem hhm
  have hb' : b < ((hiddenShape airs)[a]).length := by rw [← hsz]; exact hb
  have hmem2 : (h[a][b], ((hiddenShape airs)[a])[b]) ∈ h[a].toList.zip (hiddenShape airs)[a] := by
    rw [List.mem_iff_getElem]; exact ⟨b, by simp [hb, hb'], by simp⟩
  obtain ⟨-, hall3⟩ := hall2 _ hmem2
  simp only [Array.all_eq_true', beq_iff_eq] at hall3
  exact hall3 r hr'

theorem sum_zip_map {α β : Type} {l1 : List α} {l2 : List β} (hlen : l1.length ≤ l2.length)
    (G : α × β → ℕ) (G' : α → ℕ) (h : ∀ p ∈ l1.zip l2, G p = G' p.1) :
    ((l1.zip l2).map G).sum = (l1.map G').sum := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x l1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons y l2 =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [h (x, y) (by simp), ih (by simpa using hlen) (fun p hp => h p (by simp [hp]))]

theorem colsOf_mergeMat {mat : MatClaim} {hm : Array (Array EF3)}
    (hsz : hm.size = mat.points.length) (h4 : ∀ r ∈ hm, r.size = numRandomCodewords) :
    colsOf (mergeMat mat hm) = colsOf mat + numRandomCodewords * mat.points.length := by
  unfold colsOf mergeMat
  dsimp only
  rw [List.map_map]
  have := sum_zip_map (l1 := mat.points) (l2 := hm.toList) (by simp [hsz])
    (fun p => ((fun q : (EF3 × Array EF3) × Array EF3 => (q.1.1, q.1.2 ++ q.2)) p).2.size)
    (fun q => q.2.size + numRandomCodewords) (fun p hp => by
      simp only [Array.size_append]
      rw [h4 p.2 (Array.mem_toList_iff.1 (mem_of_mem_zip_right hp))])
  simp only [Function.comp_def]
  simp only at this
  rw [this, List.sum_map_add]
  simp [mul_comm]

/-- **The term count of each height of the merged claims**: every matrix of height `hh`
contributes its columns and `4` more per opening point. -/
theorem length_termsAt_merge {rounds : List RoundClaim} {h : HiddenOpenings}
    (hM : MergeOK rounds h) (hH : HidSize h) (hh : ℕ) :
    (termsAt ((rounds.zip h.toList).map fun p => mergeRnd p.1 p.2) hh).length =
      ((rounds.flatMap (·.mats)).map fun mat =>
        if mat.logSize + logBlowup = hh then colsOf mat + numRandomCodewords * mat.points.length
        else 0).sum := by
  rw [length_termsAt, List.flatMap_map, List.map_flatMap, List.map_flatMap, sum_flatMap',
    sum_flatMap']
  have hlen : rounds.length ≤ h.toList.length := by simp [hM.size]
  refine sum_zip_map hlen _ (fun rnd => ((rnd.mats.map fun mat =>
    if mat.logSize + logBlowup = hh then colsOf mat + numRandomCodewords * mat.points.length
    else 0).sum)) (fun p hp => ?_)
  simp only [mergeRnd, List.map_map]
  refine sum_zip_map (by rw [Array.length_toList, hM.mats p hp]) _ _ (fun q hq => ?_)
  simp only [Function.comp_apply, mergeMat]
  have hq4 : ∀ r ∈ q.2, r.size = numRandomCodewords := hH p.2
    (by simpa using mem_of_mem_zip_right hp) q.2 (by simpa using mem_of_mem_zip_right hq)
  have := colsOf_mergeMat (hM.points p hp q hq) hq4
  simp only [mergeMat] at this
  rw [this]

end Verifier.V4.ZkPcs
