import Verifier.Proof.Hash.Calls

/-!
# The Merkle geometry: shapes and the per-matrix split

For an opening that `merkleVerify` accepts:

* `mvSteps_shape`: the shape of the path it checks is `mshape dims index`, and its leaf has
  `widthAt dims maxH` elements (`length_mvRows`);
* `assemble_mvSteps`: splitting the extracted rows by height back into matrices
  (`assemble`) gives the opened rows.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.Hash

/-! ## Powers of two -/

theorem log2_pow' (k : ℕ) : log2 (2 ^ k) = k := by
  induction k with
  | zero => simp [log2]
  | succ k ih =>
    rw [log2, ite_eq_right (by have := Nat.one_lt_two_pow_iff.mpr (Nat.succ_ne_zero k); omega)]
    rw [pow_succ, Nat.mul_div_cancel _ (by norm_num), ih]
    ring

theorem isPow2_iff {n : ℕ} : isPow2 n = true ↔ n = 2 ^ log2 n := by
  simp only [isPow2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨-, h⟩; exact h.symm
  · intro h; exact ⟨by rw [h]; positivity, h.symm⟩

theorem foldl_max_spec (l : List ℕ) (a : ℕ) :
    a ≤ l.foldl max a ∧ (∀ x ∈ l, x ≤ l.foldl max a) ∧ (l.foldl max a = a ∨ l.foldl max a ∈ l) := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2, h3⟩ := ih (max a y)
    refine ⟨le_trans (le_max_left _ _) h1, ⟨le_trans (le_max_right _ _) h1, h2⟩, ?_⟩
    rcases h3 with h | h
    · rw [h]
      rcases le_total a y with hay | hay
      · right; left; exact max_eq_right hay
      · left; exact max_eq_left hay
    · right; right; exact h

/-! ## The verifier's order of the matrices -/

theorem mem_tallestFirst {hs : List ℕ} {ih : ℕ × ℕ} :
    ih ∈ tallestFirst hs ↔ ih.1 < hs.length ∧ hs[ih.1]? = some ih.2 := by
  unfold tallestFirst
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.length_zip, List.length_range, lt_min_iff] at hj
    simp [hj.1, List.getElem_zip]
  · rintro ⟨h1, h2⟩
    refine ⟨ih.1, by simp [h1], ?_⟩
    rw [List.getElem?_eq_some_iff] at h2
    obtain ⟨_, h2⟩ := h2
    simp [List.getElem_zip, h2]

theorem nodup_tallestFirst (hs : List ℕ) : ((tallestFirst hs).map (·.1)).Nodup := by
  unfold tallestFirst
  rw [((List.mergeSort_perm _ _).map _).nodup_iff]
  rw [List.map_fst_zip (by simp)]
  exact List.nodup_range

/-! ## Widths -/

/-- The verifier's width check, per index. -/
theorem width_eq {dims : List (ℕ × ℕ)} {rows : Array (Array FE)} (hlen : dims.length = rows.size)
    (hw : ∀ p ∈ dims.zip rows.toList, p.1.1 = p.2.size) {i : ℕ} (hi : i < dims.length) :
    (rows.getD i #[]).size = (dims.getD i (0, 0)).1 := by
  have hmem : (dims[i], rows.toList[i]'(by simp; omega)) ∈ dims.zip rows.toList := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp [List.getElem_zip]⟩
  have := hw _ hmem
  simp only at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, this]
  simp [Array.getD, show i < rows.size by omega]

theorem length_mvRows {dims : List (ℕ × ℕ)} {rows : Array (Array FE)}
    (hlen : dims.length = rows.size) (hw : ∀ p ∈ dims.zip rows.toList, p.1.1 = p.2.size)
    (h : ℕ) : (mvRows dims rows h).length = widthAt dims h := by
  unfold mvRows widthAt mgeom
  simp only [List.length_flatMap, Array.length_toList]
  congr 1
  refine List.map_congr_left fun ih hih => ?_
  have hm := (List.mem_filter.1 hih).1
  have := (mem_tallestFirst.1 hm).1
  simp only [List.length_map] at this
  exact width_eq hlen hw this

/-! ## The shape of the path -/

theorem mvSteps_eq (dims : List (ℕ × ℕ)) (rows : Array (Array FE)) (path : Array Digest)
    (index maxH n : ℕ) :
    mvSteps dims rows path index maxH n = (List.range n).reverse.map fun k =>
      (index / 2 ^ k % 2 == 1, digestBlk (path.getD k default),
        if (dims.map (·.2)).contains (maxH / 2 ^ (k + 1)) then
          some ((mvRows dims rows (maxH / 2 ^ (k + 1))).map FE.toF) else none) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mvSteps, ih, List.range_succ, List.reverse_append]; rfl

theorem mshape_eq (dims : List (ℕ × ℕ)) (index : ℕ) :
    mshape dims index = (List.range (log2 ((dims.map (·.2)).foldl max 0))).reverse.map fun k =>
      (index / 2 ^ k % 2 == 1,
       if (dims.map (·.2)).contains ((dims.map (·.2)).foldl max 0 / 2 ^ (k + 1)) then
         some (widthAt dims ((dims.map (·.2)).foldl max 0 / 2 ^ (k + 1))) else none) := rfl

theorem mvSteps_shape {dims : List (ℕ × ℕ)} {rows : Array (Array FE)} {path : Array Digest}
    {index : ℕ} (hlen : dims.length = rows.size)
    (hw : ∀ p ∈ dims.zip rows.toList, p.1.1 = p.2.size) :
    (mvSteps dims rows path index ((dims.map (·.2)).foldl max 0)
        (log2 ((dims.map (·.2)).foldl max 0))).map
      (fun s => (s.1, s.2.2.map List.length)) = mshape dims index := by
  rw [mvSteps_eq, mshape_eq, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp [length_mvRows hlen hw]

/-! ## Splitting the rows back into matrices -/

theorem slice_flatMap {L : List (ℕ × ℕ)} {i h : ℕ} (hi : (i, h) ∈ L) (hnd : (L.map (·.1)).Nodup)
    (R : ℕ → List Fp) (W : ℕ → ℕ) (hRW : ∀ ih ∈ L, (R ih.1).length = W ih.1) :
    ((L.flatMap fun ih => R ih.1).drop ((L.takeWhile (·.1 != i)).map fun ih => W ih.1).sum).take
      (W i) = R i := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    by_cases ha : a.1 = i
    · have hr := hRW a (List.mem_cons_self ..)
      rw [ha] at hr
      simp [ha, ← hr]
    · have hi' : (i, h) ∈ L := by
        rcases List.mem_cons.1 hi with rfl | h'
        · exact absurd rfl ha
        · exact h'
      have hr := hRW a (List.mem_cons_self ..)
      simp only [List.map_cons, List.nodup_cons] at hnd
      have htw : (a :: L).takeWhile (·.1 != i) = a :: L.takeWhile (·.1 != i) := by
        simp [ha]
      rw [htw, List.flatMap_cons, List.map_cons, List.sum_cons, ← hr, List.drop_length_add_append]
      exact ih hi' hnd.2 fun ih' h' => hRW ih' (List.mem_cons_of_mem _ h')

theorem maxH_mem {hs : List ℕ} (hne : hs ≠ []) (hpow : ∀ h ∈ hs, isPow2 h = true) :
    hs.foldl max 0 ∈ hs := by
  obtain ⟨-, hle, h0 | hmem⟩ := foldl_max_spec hs 0
  · exfalso
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil hs hne
    have := hle x hx
    have hp := isPow2_iff.1 (hpow x hx)
    have : 0 < x := by rw [hp]; positivity
    omega
  · exact hmem

/-- The level at which rows of height `h < maxH` are injected: `k` levels above the leaves,
`maxH / 2^(k+1) = h`, found at position `levels − log2 (maxH / h)` of a top-down list. -/
theorem getD_steps {H : List ℕ} (hne : H ≠ []) (hpow : ∀ h ∈ H, isPow2 h = true) {h : ℕ}
    (hh : h ∈ H) (hmax : h ≠ H.foldl max 0) {β : Type} (F : ℕ → Option β) :
    ∃ k, ((List.range (log2 (H.foldl max 0))).reverse.map F).getD
        (log2 (H.foldl max 0) - log2 (H.foldl max 0 / h)) none = F k ∧
      H.foldl max 0 / 2 ^ (k + 1) = h := by
  set M := H.foldl max 0 with hM
  have hMmem := maxH_mem hne hpow
  have hle : h ≤ M := (foldl_max_spec _ 0).2.1 h hh
  obtain ⟨a, ha⟩ : ∃ a, h = 2 ^ a := ⟨_, isPow2_iff.1 (hpow h hh)⟩
  obtain ⟨b, hb⟩ : ∃ b, M = 2 ^ b := ⟨_, isPow2_iff.1 (hpow M hMmem)⟩
  have hab : a < b := by
    have : a ≤ b := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1
      (by rw [← ha, ← hb]; exact hle)
    rcases Nat.lt_or_eq_of_le this with h' | h'
    · exact h'
    · exact absurd (by rw [ha, hb, h']) hmax
  have hdiv : M / h = 2 ^ (b - a) := by
    rw [ha, hb, Nat.pow_div hab.le (by norm_num)]
  refine ⟨b - 1 - a, ?_, ?_⟩
  · rw [hdiv, log2_pow', hb, log2_pow', show b - (b - a) = a by omega,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_reverse (by simp; omega)]
    simp [List.getElem?_range (show b - 1 - a < b by omega)]
  · rw [hb, ha, Nat.pow_div (by omega) (by norm_num)]; congr 1; omega

/-- **Splitting the extracted rows back into matrices**, generically: if the leaf group and
the injected groups are the concatenations of the matrices' rows `rowOf i` in the verifier's
order, `assemble` returns the rows. -/
theorem assemble_gen {dims : List (ℕ × ℕ)} (rowOf : ℕ → List Fp)
    (hrow : ∀ i < dims.length, (rowOf i).length = (dims.getD i (0, 0)).1)
    (_hne : dims.map (·.2) ≠ []) (_hpow : ∀ h ∈ dims.map (·.2), isPow2 h = true)
    {G0 : List Fp} {gs : List (Option (List Fp))}
    (hG0 : G0 = ((tallestFirst (dims.map (·.2))).filter
      (·.2 == (dims.map (·.2)).foldl max 0)).flatMap fun ih => rowOf ih.1)
    (hgs : ∀ h ∈ dims.map (·.2), h ≠ (dims.map (·.2)).foldl max 0 →
      gs.getD (log2 ((dims.map (·.2)).foldl max 0) - log2 ((dims.map (·.2)).foldl max 0 / h))
        none = some (((tallestFirst (dims.map (·.2))).filter (·.2 == h)).flatMap
          fun ih => rowOf ih.1)) :
    assemble dims G0 gs = (List.range dims.length).map rowOf := by
  unfold assemble mgeom
  dsimp only
  apply List.ext_getElem
  · simp
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  have hdi : dims.getD i (0, 0) = dims[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  rw [hdi]
  have hh : dims[i].2 ∈ dims.map (·.2) := List.mem_map.2 ⟨_, List.getElem_mem h1, rfl⟩
  have hgroup : (if dims[i].2 = (dims.map (·.2)).foldl max 0 then G0 else
      (gs.getD (log2 ((dims.map (·.2)).foldl max 0) -
        log2 ((dims.map (·.2)).foldl max 0 / dims[i].2)) none).getD []) =
      ((tallestFirst (dims.map (·.2))).filter (·.2 == dims[i].2)).flatMap
        fun ih => rowOf ih.1 := by
    split_ifs with heq
    · rw [hG0, heq]
    · rw [hgs _ hh heq]; rfl
  rw [hgroup]
  set L := (tallestFirst (dims.map (·.2))).filter (·.2 == dims[i].2) with hL
  have hmem : (i, dims[i].2) ∈ L := by
    rw [hL, List.mem_filter, mem_tallestFirst]
    simp [h1]
  have hnd : (L.map (·.1)).Nodup :=
    (nodup_tallestFirst _).sublist ((List.filter_sublist).map _)
  have hRW : ∀ ih ∈ L, (rowOf ih.1).length = (dims.getD ih.1 (0, 0)).1 := by
    intro ih hih
    have := (mem_tallestFirst.1 (List.mem_filter.1 hih).1).1
    simp only [List.length_map] at this
    exact hrow _ this
  have := slice_flatMap hmem hnd rowOf (fun j => (dims.getD j (0, 0)).1) hRW
  rw [hdi] at this
  exact this

/-- **Splitting the extracted rows back into matrices** gives the opened rows. -/
theorem assemble_mv {dims : List (ℕ × ℕ)} {rows : Array (Array FE)} {path : Array Digest}
    {index : ℕ} (hlen : dims.length = rows.size)
    (hw : ∀ p ∈ dims.zip rows.toList, p.1.1 = p.2.size) (hne : dims.map (·.2) ≠ [])
    (hpow : ∀ h ∈ dims.map (·.2), isPow2 h = true) :
    assemble dims ((mvRows dims rows ((dims.map (·.2)).foldl max 0)).map FE.toF)
      ((mvSteps dims rows path index ((dims.map (·.2)).foldl max 0)
        (log2 ((dims.map (·.2)).foldl max 0))).map (·.2.2)) =
      rows.toList.map fun r => r.toList.map FE.toF := by
  rw [assemble_gen (fun i => (rows.getD i #[]).toList.map FE.toF)
    (fun i hi => by simpa using width_eq hlen hw hi) hne hpow
    (by unfold mvRows; rw [List.map_flatMap])
    (fun h hh hmax => by
      obtain ⟨k, hk, hkh⟩ := getD_steps hne hpow hh hmax
        (fun k => ((if (dims.map (·.2)).contains ((dims.map (·.2)).foldl max 0 / 2 ^ (k + 1)) then
          some ((mvRows dims rows ((dims.map (·.2)).foldl max 0 / 2 ^ (k + 1))).map FE.toF)
          else none)))
      rw [mvSteps_eq, List.map_map]
      refine hk.trans ?_
      rw [hkh, ite_eq_left (List.elem_iff.2 hh)]
      unfold mvRows; rw [List.map_flatMap])]
  apply List.ext_getElem
  · simp [hlen]
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [Array.getD, show i < rows.size by omega]

end Verifier.Hash
