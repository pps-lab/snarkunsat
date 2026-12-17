import Verifier.Proof.Hash.Sponge

/-!
# Merkle paths: forward-first calls, timing, extraction (field level)

* `mroot_ff`: every call of a Merkle path (`mcalls`) first occurs forward, no later than the
  top call, whose output rate is the root (`Topped`);
* `ff_before_window`, `mcalls_before'`: a root absorbed by a duplex call `x'` — aligned, or
  split across `xc, x'` — forces every call of the path to first occur before `x'`;
* `mroot_extract'`: a path whose calls all first occur before `m` is extracted from
  `t.take m`.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.Hash

open OracleComp

theorem lo_cat (l r : Blk) : lo (cat l r) = l := by
  funext i; exact Fin.append_left l r i

theorem hi_cat (l r : Blk) : hi (cat l r) = r := by
  funext i; exact Fin.append_right l r i

theorem half_node (b : Bool) (s d : Blk) : half b (if b then cat s d else cat d s) = d := by
  cases b <;> simp [half, lo_cat, hi_cat]

/-- The calls `l` compute the digest `d`: no call and `d = 0`, or `d` is the output rate of
a forward-first call `top` of `l`, and every call of `l` first occurs forward, no later
than `top`. -/
def Topped (t : Hist) (π : St → St) (l : List St) (d : Blk) : Prop :=
  (l = [] ∧ d = 0) ∨
    ∃ top ∈ l, d = lo (π top) ∧ ∀ y ∈ l, FFirst t y ∧ firstIdx t y ≤ firstIdx t top

theorem mem_inputs_of_ffirst {t : Hist} {x : St} (hf : FFirst t x) : x ∈ t.map inp := by
  obtain ⟨y, hy, -⟩ := hf
  have hl := (List.getElem?_eq_some_iff.1 hy).1
  by_contra hn
  have : firstIdx t x = t.length := by
    unfold firstIdx
    rw [List.findIdx_eq_length]
    intro e he
    simp only [decide_eq_false_iff_not]
    intro heq
    exact hn (List.mem_map.2 ⟨e, he, heq⟩)
  omega

theorem Topped.ff {t : Hist} {π : St → St} {l : List St} {d : Blk} (h : Topped t π l d) :
    ∀ y ∈ l, FFirst t y := by
  rcases h with ⟨rfl, -⟩ | ⟨top, -, -, hall⟩
  · simp
  · exact fun y hy => (hall y hy).1

theorem mcalls_cons {π : St → St} (G0 : List Fp) (b : Bool) (s : Blk) (g : Option (List Fp))
    (ss : List MStep) :
    mcalls π G0 ((b, s, g) :: ss) =
      mcalls π G0 ss ++ (if b then cat s (mroot π G0 ss) else cat (mroot π G0 ss) s) ::
        match g with
        | none => []
        | some G => spongeIns π 0 G ++
            [cat (lo (π (if b then cat s (mroot π G0 ss) else cat (mroot π G0 ss) s)))
              (spongeF π G)] := rfl

theorem mroot_cons {π : St → St} (G0 : List Fp) (b : Bool) (s : Blk) (g : Option (List Fp))
    (ss : List MStep) :
    mroot π G0 ((b, s, g) :: ss) =
      match g with
      | none => lo (π (if b then cat s (mroot π G0 ss) else cat (mroot π G0 ss) s))
      | some G => lo (π (cat (lo (π (if b then cat s (mroot π G0 ss) else cat (mroot π G0 ss) s)))
          (spongeF π G))) := by
  cases b <;> cases g <;> rfl

section Trace

variable {t : Hist} {π : Equiv.Perm St} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

theorem sponge_topped {G : List Fp} (hin : ∀ y ∈ spongeIns π 0 G, y ∈ t.map inp) :
    Topped t π (spongeIns π 0 G) (spongeF π G) := by
  by_cases hG : G = []
  · subst hG; left; exact ⟨rfl, by funext i; rfl⟩
  · right
    have hne : spongeIns π 0 G ≠ [] := fun h => hG (spongeIns_eq_nil.1 h)
    obtain ⟨hff, hpw, -⟩ := schain_ff ht hnc (schain_spongeIns π 0 G) hin (Or.inl hi_zero)
    set l := spongeIns π 0 G with hl
    refine ⟨l.getLast hne, List.getLast_mem hne, ?_, fun y hy => ⟨hff y hy, ?_⟩⟩
    · simp only [spongeF, spongeRun_eq, ← hl, List.getLast?_eq_some_getLast hne,
        Option.map_some, Option.getD_some]
    · have hdec := List.dropLast_append_getLast hne
      rw [← hdec] at hpw hy
      rw [List.pairwise_append] at hpw
      rcases List.mem_append.1 hy with hy | hy
      · exact (hpw.2.2 y hy _ (List.mem_singleton_self _)).le
      · rw [List.mem_singleton.1 hy]

/-- A call one of whose input halves is a digest computed by forward-first calls first
occurs forward, after all of them. -/
theorem link_topped {l : List St} {d : Blk} (hd : Topped t π l d) {x : St}
    (hx : x ∈ t.map inp) {b : Bool} (hb : half b x = d) :
    FFirst t x ∧ ∀ y ∈ l, firstIdx t y < firstIdx t x := by
  rcases hd with ⟨rfl, rfl⟩ | ⟨top, htop, rfl, hall⟩
  · exact ⟨ffirst_of_const ht hnc hx (s := b) (j := 0) (by simp [offsets])
      (by rw [off_zero]; exact hb), by simp⟩
  · have htin : top ∈ t.map inp := mem_inputs_of_ffirst (hall top htop).1
    obtain ⟨hlt, hfx⟩ := link_ff ht hnc htin hx (hall top htop).1 (s₁ := false) (s₂ := b)
      (j := 0) (by simp [offsets]) (by rw [off_zero, add_zero, hb]; rfl)
    exact ⟨hfx, fun y hy => lt_of_le_of_lt (hall y hy).2 hlt⟩

/-- **The calls of a Merkle path are forward-first**, no later than the top call. -/
theorem mroot_ff {G0 : List Fp} {ss : List MStep} (hin : ∀ y ∈ mcalls π G0 ss, y ∈ t.map inp) :
    Topped t π (mcalls π G0 ss) (mroot π G0 ss) := by
  induction ss with
  | nil => exact sponge_topped ht hnc hin
  | cons st ss ih =>
    rcases st with ⟨b, s, g⟩
    rw [mcalls_cons] at hin
    have ih := ih (fun y hy => hin y (List.mem_append_left _ hy))
    set d := mroot π G0 ss with hd
    set x := if b then cat s d else cat d s with hx
    have hxin : x ∈ t.map inp := hin x (by simp)
    obtain ⟨hfx, hbelow⟩ := link_topped ht hnc ih hxin (half_node b s d)
    have hrx : ∀ y ∈ mcalls π G0 ss ++ [x], FFirst t y ∧ firstIdx t y ≤ firstIdx t x := by
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨ih.ff y hy, (hbelow y hy).le⟩
      · rw [List.mem_singleton.1 hy]; exact ⟨hfx, le_rfl⟩
    cases g with
    | none =>
      right
      refine ⟨x, by rw [mcalls_cons]; simp only [← hd, ← hx]; simp,
        by rw [mroot_cons], fun y hy => ?_⟩
      rw [mcalls_cons] at hy
      simp only [← hd, ← hx] at hy
      exact hrx y (by simpa using hy)
    | some G =>
      right
      have hGin : ∀ y ∈ spongeIns π 0 G, y ∈ t.map inp := fun y hy => hin y (by simp [hy])
      have hG := sponge_topped ht hnc hGin
      set xi := cat (lo (π x)) (spongeF π G) with hxi
      have hxiin : xi ∈ t.map inp := hin xi (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))))
      have hxt : Topped t π [x] (lo (π x)) :=
        Or.inr ⟨x, by simp, rfl, fun y hy => by rw [List.mem_singleton.1 hy]; exact ⟨hfx, le_rfl⟩⟩
      obtain ⟨hfxi, hxlt⟩ := link_topped ht hnc hxt hxiin (b := false) (lo_cat _ _)
      obtain ⟨-, hGlt⟩ := link_topped ht hnc hG hxiin (b := true) (hi_cat _ _)
      have hxlt' := hxlt x (by simp)
      refine ⟨xi, by rw [mcalls_cons]; simp only [← hd, ← hx, ← hxi]; simp,
        by rw [mroot_cons], fun y hy => ?_⟩
      rw [mcalls_cons] at hy
      simp only [← hd, ← hx, ← hxi, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with hy | rfl | hy | rfl
      · obtain ⟨h1, h2⟩ := hrx y (List.mem_append_left _ hy)
        exact ⟨h1, h2.trans hxlt'.le⟩
      · exact ⟨hfx, hxlt'.le⟩
      · exact ⟨hG.ff y hy, (hGlt y hy).le⟩
      · exact ⟨hfxi, le_rfl⟩

/-! ## Timing -/

omit ht hnc in
theorem dchain_last {xs : List St} {x : St} {bs : List (List Fp)} (hc : DChain π xs x bs) :
    ∃ s bs0 b, bs = bs0 ++ [b] ∧ b.length ≤ 4 ∧ x = duplexIn s b ∧
      ((xs = [] ∧ s = 0 ∧ bs0 = []) ∨
        ∃ xs0 xc, xs = xs0 ++ [xc] ∧ s = π xc ∧ DChain π xs0 xc bs0) := by
  cases hc with
  | init b hb => exact ⟨0, [], b, rfl, hb, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | @step xs0 xc bs0 b hb hc => exact ⟨π xc, bs0, b, rfl, hb, rfl, Or.inr ⟨xs0, xc, rfl, rfl, hc⟩⟩

/-- Two forward-first states from which `x'` is a duplex step are the same. -/
theorem pred_unique {z xc x' : St} (hz : z ∈ t.map inp) (hxc : xc ∈ t.map inp)
    (hfz : FFirst t z) (hfc : FFirst t xc) {k k0 : ℕ} (hk : stepK (π z) x' = some k)
    (hk0 : stepK (π xc) x' = some k0) : z = xc := by
  have h4 := (stepK_some hk).1
  have h40 := (stepK_some hk0).1
  have h1 := hi_of_stepK hk
  have h2 := hi_of_stepK hk0
  refine ff_unique' ht hnc hz hxc hfz hfc (s₁ := true) (s₂ := true) (j := (k0 : ℤ) - k)
    (by rw [offsets_iff]; omega) ?_
  show hi (π z) = hi (π xc) + off ((k0 : ℤ) - k)
  rw [sub_eq_add_neg, off_add, off_neg, ← add_assoc, ← h2, h1]; abel

/-- **Windows.**  A forward-first call whose output rate is a digest absorbed across the
duplex calls `xc, x'` first occurs before `x'`: by the time `x'` exists the window is fixed. -/
theorem ff_before_window {x xc x' : St} (hx : x ∈ t.map inp) (hf : FFirst t x)
    (hxc : xc ∈ t.map inp) (hfc : FFirst t xc) (hx' : x' ∈ t.map inp)
    (hlt : firstIdx t xc < firstIdx t x') (hstep : (stepK (π xc) x').isSome) {j : ℕ}
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (hw : lo (π x) = window j xc x') :
    firstIdx t x < firstIdx t x' := by
  by_contra hle
  have hle : firstIdx t x' ≤ firstIdx t x := by omega
  have he := ffirst_entry ht hx hf
  have hl := firstIdx_lt hx
  have hl' := firstIdx_lt hx'
  obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.1 hstep
  have hpred : findPred (t.take (firstIdx t x)) x' = some (firstIdx t xc, xc, π xc) :=
    findFF_unique ht hxc hfc (by omega) hstep fun z hz hfz hP => by
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hP
      exact pred_unique ht hnc hz hxc hfz hfc hk hk0
  have hmem : x' ∈ known (t[firstIdx t x]'hl).1 :: (t.take (firstIdx t x)).map inp := by
    rcases Nat.lt_or_eq_of_le hle with h | h
    · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, mem_take_of_lt h hl', ?_⟩)
      exact inp_firstIdx hx'
    · rw [he]
      have h1 := inp_firstIdx hx'
      have h2 := inp_firstIdx hx
      simp only [h] at h1
      simp [known, ← h1, h2]
  refine coll_at_first ht hx (mem_targets_window hmem hpred hj1 hj3) ?_ hnc
  rw [he]
  exact hw

omit ht hnc in
theorem lo_duplexIn4 (s : St) {b : List Fp} (hb : b.length = 4) (i : Fin 4) :
    lo (duplexIn s b) i = b[i.val]'(by omega) := by
  have hn : b ≠ [] := by rintro rfl; simp at hb
  simp only [lo, duplexIn_apply hn, Fin.val_castAdd]
  rw [ite_eq_left (by omega), List.getD, List.getElem?_eq_getElem (by omega)]
  rfl

omit ht hnc in
theorem duplexIn_lt (s : St) {b : List Fp} (i : ℕ) (hi : i < b.length) (h8 : i < 8) :
    duplexIn s b ⟨i, h8⟩ = b[i] := by
  have hn : b ≠ [] := by rintro rfl; simp at hi
  rw [duplexIn_apply hn]
  simp only
  rw [ite_eq_left hi, List.getD, List.getElem?_eq_getElem hi]
  rfl

omit ht hnc in
theorem window_duplexIn {s' sx : St} {b1 b2 : List Fp} (hb1 : b1.length = 4) {j : ℕ}
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3) {r : Blk}
    (hwin : b1.drop (4 - j) ++ b2.take (4 - j) = List.ofFn r) :
    window j (duplexIn s' b1) (duplexIn sx b2) = r := by
  have hlen := congrArg List.length hwin
  simp only [List.length_append, List.length_drop, List.length_take, List.length_ofFn,
    hb1] at hlen
  have hb2 : 4 - j ≤ b2.length := by omega
  funext i
  have hri := congrArg (fun l => l[i.val]?) hwin
  simp only [List.getElem?_ofFn] at hri
  unfold window
  split_ifs with hij
  · rw [duplexIn_lt s' (4 - j + i.val) (by omega) (by omega)]
    rw [List.getElem?_append_left (by simp [hb1]; omega), List.getElem?_drop,
      List.getElem?_eq_getElem (by omega)] at hri
    exact Option.some.inj (hri.trans (by simp))
  · rw [duplexIn_lt sx (i.val - j) (by omega) (by omega)]
    rw [List.getElem?_append_right (by simp [hb1]; omega), List.getElem?_take,
      ite_eq_left (by simp [hb1]; omega), List.getElem?_eq_getElem (by simp [hb1]; omega)] at hri
    have : i.val - (b1.drop (4 - j)).length = i.val - j := by simp [hb1]; omega
    simp only [this] at hri
    exact Option.some.inj (hri.trans (by simp))

/-- **A root absorbed by `x'` was computed before `x'` first occurs.** -/
theorem topped_before {l : List St} {r : Blk} (hd : Topped t π l r) {x' : St}
    (hx' : AbsorbedIn π t r x') : ∀ y ∈ l, firstIdx t y < firstIdx t x' := by
  rcases hd with ⟨rfl, -⟩ | ⟨top, htop, hr, hall⟩
  · simp
  suffices h : firstIdx t top < firstIdx t x' from
    fun y hy => lt_of_le_of_lt (hall y hy).2 h
  have htin := mem_inputs_of_ffirst (hall top htop).1
  have hftop := (hall top htop).1
  obtain ⟨xs, bs, hc, hin, hdig⟩ := hx'
  have hx'in : x' ∈ t.map inp := hin x' (by simp)
  obtain ⟨s, bs0, b, hbs, hb4, hx'eq, hprev⟩ := dchain_last hc
  rcases hdig with ⟨bs1, hbs1⟩ | ⟨bs1, b1, b2, j, hbs1, hb1, hj1, hj3, hwin⟩
  · -- aligned: `lo x' = r`
    rw [hbs] at hbs1
    have hb : b = List.ofFn r := (List.append_inj' hbs1 rfl).2 |> List.singleton_inj.1
    have hlo : lo x' = r := by
      funext i
      rw [hx'eq, lo_duplexIn4 s (by rw [hb]; simp)]
      simp only [hb, List.getElem_ofFn]
    exact (link_ff ht hnc htin hx'in hftop (s₁ := false) (s₂ := false) (j := 0)
      (by simp [offsets]) (by rw [off_zero, add_zero]; show lo (π top) = lo x'; rw [hlo, hr])).1
  · -- split across the previous call `xc` and `x'`
    rw [hbs] at hbs1
    have h2 : bs0 = bs1 ++ [b1] ∧ b = b2 := by
      have := hbs1
      rw [show bs1 ++ [b1, b2] = (bs1 ++ [b1]) ++ [b2] by simp] at this
      exact ⟨(List.append_inj' this rfl).1, List.singleton_inj.1 (List.append_inj' this rfl).2⟩
    obtain ⟨rfl, rfl⟩ := h2
    rcases hprev with ⟨-, -, h0⟩ | ⟨xs0, xc, rfl, rfl, hc0⟩
    · simp at h0
    obtain ⟨s', bs2, b', hbs2, -, hxceq, -⟩ := dchain_last hc0
    have hb' : b' = b1 := List.singleton_inj.1 (List.append_inj' hbs2.symm rfl).2
    subst hb'
    have hw : window j xc x' = r := by
      rw [hxceq, hx'eq]; exact window_duplexIn hb1 hj1 hj3 hwin
    have hcin : ∀ y ∈ xs0 ++ [xc], y ∈ t.map inp := fun y hy => hin y (by simp at hy ⊢; tauto)
    obtain ⟨hfc, -, -⟩ := dchain_ff ht hnc hc0 hcin
    obtain ⟨-, -, hbefore⟩ := dchain_ff ht hnc hc hin
    exact ff_before_window ht hnc htin hftop (hcin xc (by simp)) hfc hx'in
      (hbefore xc (by simp)).2 (by rw [hx'eq, stepK_duplexIn _ hb4]; rfl) hj1 hj3
      (by rw [← hr, hw])

/-- **The calls of a Merkle path precede the duplex call absorbing its root.** -/
theorem mcalls_before' {G0 : List Fp} {ss : List MStep}
    (hin : ∀ y ∈ mcalls π G0 ss, y ∈ t.map inp) {x' : St}
    (hx' : AbsorbedIn π t (mroot π G0 ss) x') :
    ∀ y ∈ mcalls π G0 ss, firstIdx t y < firstIdx t x' :=
  topped_before ht hnc (mroot_ff ht hnc hin) hx'

/-! ## Extraction -/

omit ht hnc in
theorem ite_half (b : Bool) (x : St) : (if b then hi x else lo x) = half b x := by
  cases b <;> rfl

/-- **Merkle extraction, field level.** -/
theorem mroot_extract' {G0 : List Fp} {ss : List MStep}
    (hin : ∀ y ∈ mcalls π G0 ss, y ∈ t.map inp) {m : ℕ}
    (hm : ∀ y ∈ mcalls π G0 ss, firstIdx t y < m) :
    mextract (t.take m) G0.length (mroot π G0 ss) (ss.map fun s => (s.1, s.2.2.map List.length))
      = some (G0, ss.map fun s => s.2.2) := by
  have hff := (mroot_ff ht hnc hin).ff
  induction ss with
  | nil =>
    simp only [List.map_nil, mextract, mroot]
    rw [unsponge_spongeF ht hnc hin hm]
    rfl
  | cons st ss ih =>
    rcases st with ⟨b, s, g⟩
    have hsub : ∀ y ∈ mcalls π G0 ss, y ∈ mcalls π G0 ((b, s, g) :: ss) := fun y hy => by
      rw [mcalls_cons]; exact List.mem_append_left _ hy
    have ih := ih (fun y hy => hin y (hsub y hy)) (fun y hy => hm y (hsub y hy))
      (fun y hy => hff y (hsub y hy))
    set d := mroot π G0 ss with hd
    set x := if b then cat s d else cat d s with hx
    have hxmem : x ∈ mcalls π G0 ((b, s, g) :: ss) := by
      rw [mcalls_cons]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hfind := findOut_unique ht hnc (hin x hxmem) (hff x hxmem) (hm x hxmem) false
    simp only [List.map_cons]
    rw [mextract]
    cases g with
    | none =>
      have hr : mroot π G0 ((b, s, none) :: ss) = half false (π x) := by rw [mroot_cons]; rfl
      simp only [Option.map_none, injStep, Option.bind_some]
      rw [hr, hfind]
      simp only [Option.bind_some]
      rw [ite_half, half_node, ih]
      rfl
    | some G =>
      set xi := cat (lo (π x)) (spongeF π G) with hxi
      have hsubG : ∀ y ∈ spongeIns π 0 G, y ∈ mcalls π G0 ((b, s, some G) :: ss) := fun y hy => by
        rw [mcalls_cons]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hy))
      have hximem : xi ∈ mcalls π G0 ((b, s, some G) :: ss) := by
        rw [mcalls_cons]
        exact List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
      have hr : mroot π G0 ((b, s, some G) :: ss) = half false (π xi) := by rw [mroot_cons]; rfl
      have hfindi := findOut_unique ht hnc (hin xi hximem) (hff xi hximem) (hm xi hximem) false
      simp only [Option.map_some, injStep]
      rw [hr, hfindi]
      simp only [Option.bind_some]
      rw [show hi xi = spongeF π G from hi_cat _ _,
        unsponge_spongeF ht hnc (fun y hy => hin y (hsubG y hy)) (fun y hy => hm y (hsubG y hy))]
      simp only [Option.map_some, Option.bind_some]
      rw [show lo xi = half false (π x) from lo_cat _ _, hfind]
      simp only [Option.bind_some]
      rw [ite_half, half_node, ih]
      rfl

end Trace

end Verifier.Hash
