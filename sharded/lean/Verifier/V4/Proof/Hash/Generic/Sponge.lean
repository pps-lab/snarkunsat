import Verifier.V4.Proof.Hash.Generic.Duplex

/-!
# The leaf sponge: structure, forward-first calls, extraction (generic rate)

* `chunk w G`: the input split into rate-sized blocks (all full but the last, which is
  non-empty): `Chunked`, `flatten_chunk`, `length_chunk`;
* `SChain π s l`: `l` are the inputs of consecutive sponge calls from the state `s` (each
  call keeps the capacity of the previous output); `spongeIns π s bs` is one
  (`schain_spongeIns`), absorbing `bs.flatten` (`take_flatMap_spongeIns`);
* `schain_ff`: the calls of a sponge chain from a zero capacity (or from the output of a
  forward-first call) first occur forward, in order;
* `findOut_unique`: a forward-first edge is the one `findOut` finds by any half of its
  output;
* `unsponge_spongeF`: the absorbed elements are extracted from any history containing the
  calls.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.HashW

open OracleComp

variable {w : ℕ}

/-! ## Chunks -/

section Chunk

variable {α : Type}

theorem chunk_nil (w : ℕ) : chunk w ([] : List α) = [] := by
  rw [chunk.eq_1]; simp

theorem chunk_cons {l : List α} (hw : 0 < w) (hl : l ≠ []) :
    chunk w l = l.take w :: chunk w (l.drop w) := by
  rw [chunk.eq_1, dite_eq_right (not_or.2 ⟨by omega, hl⟩)]

theorem chunk_eq_nil {l : List α} (hw : 0 < w) : chunk w l = [] ↔ l = [] := by
  constructor
  · intro h
    by_contra hl
    rw [chunk_cons hw hl] at h
    exact List.cons_ne_nil _ _ h
  · rintro rfl; exact chunk_nil w

theorem chunk_map {β : Type} (f : α → β) (l : List α) :
    chunk w (l.map f) = (chunk w l).map (List.map f) := by
  fun_induction chunk w l with
  | case1 l h =>
    rw [chunk.eq_1, dite_eq_left (by simpa using h)]; rfl
  | case2 l h ih =>
    rw [chunk.eq_1, dite_eq_right (by simpa using h)]
    simp only [List.map_cons, List.map_take]
    rw [← List.map_drop, ih]

theorem flatten_chunk (l : List α) (hw : 0 < w) : (chunk w l).flatten = l := by
  fun_induction chunk w l with
  | case1 l h =>
    rcases h with h | rfl
    · omega
    · simp
  | case2 l h ih => simp [ih]

/-- All blocks have at most `w` elements, all but the last exactly `w`. -/
def Chunked (w : ℕ) (bs : List (List α)) : Prop :=
  (∀ b ∈ bs, b.length ≤ w) ∧ ∀ b ∈ bs.dropLast, b.length = w

theorem chunked_chunk (l : List α) : Chunked w (chunk w l) := by
  fun_induction chunk w l with
  | case1 l h => simp [Chunked]
  | case2 l h ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · simp
      · exact h1 b hb
    · intro b hb
      by_cases hn : chunk w (l.drop w) = []
      · rw [hn] at hb; simp at hb
      · rw [List.dropLast_cons_of_ne_nil hn] at hb
        rcases List.mem_cons.1 hb with rfl | hb
        · simp only [List.length_take]
          have : l.drop w ≠ [] := fun h => hn (by rw [h]; exact chunk_nil w)
          have := List.length_pos_of_ne_nil this
          simp at this
          omega
        · exact h2 b hb

theorem length_chunk (l : List α) (hw : 0 < w) : (chunk w l).length = nCalls w l.length := by
  fun_induction chunk w l with
  | case1 l h =>
    rcases h with h | rfl
    · omega
    · simp [nCalls]
      exact (Nat.div_eq_of_lt (by omega)).symm
  | case2 l h ih =>
    rw [List.length_cons, ih, nCalls, nCalls, List.length_drop]
    have hl : l ≠ [] := by tauto
    have hl0 := List.length_pos_of_ne_nil hl
    rcases le_or_gt l.length w with hle | hgt
    · have h1 : (l.length - w + w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
      rw [h1, Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    · rw [show l.length - w + w - 1 = (l.length - 1 - w) + w by omega,
        show l.length + w - 1 = (l.length - 1 - w) + w + w by omega,
        Nat.add_div_right _ hw, Nat.add_div_right _ hw, Nat.add_div_right _ hw]

end Chunk

/-! ## Rate overwrites -/

theorem hi_setRate (s : StW w) {b : List Fp} (hb : b.length ≤ w) : hi (setRate s b) = hi s := by
  funext i
  simp only [hi, setRate, Fin.val_natAdd]
  rw [ite_eq_right (by omega)]

theorem take_lo_setRate (s : StW w) {b : List Fp} (hb : b.length ≤ w) :
    (List.ofFn (lo (setRate s b))).take b.length = b := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_ofFn, lo, setRate, Fin.val_castAdd]
    rw [ite_eq_left h2, List.getD, List.getElem?_eq_getElem h2]
    rfl

theorem lo_setRate_full (s : StW w) {b : List Fp} (hb : b.length = w) :
    List.ofFn (lo (setRate s b)) = b := by
  have := take_lo_setRate s (b := b) hb.le
  rwa [hb, List.take_of_length_le (by simp)] at this

/-! ## Sponge chains -/

/-- `l` are the inputs of consecutive sponge calls starting from the state `s`: each call
keeps the capacity of the state before it. -/
def SChain (π : StW w → StW w) : StW w → List (StW w) → Prop
  | _, [] => True
  | s, x :: xs => hi x = hi s ∧ SChain π (π x) xs

theorem schain_spongeIns (π : StW w → StW w) (s : StW w) {bs : List (List Fp)}
    (hbs : ∀ b ∈ bs, b.length ≤ w) : SChain π s (spongeIns π s bs) := by
  induction bs generalizing s with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨hi_setRate s (hbs b (by simp)), ih _ fun b' hb' => hbs b' (by simp [hb'])⟩

theorem length_spongeIns (π : StW w → StW w) (s : StW w) (bs : List (List Fp)) :
    (spongeIns π s bs).length = bs.length := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => simp [spongeIns, ih]

theorem take_flatMap_spongeIns (π : StW w → StW w) (s : StW w) {bs : List (List Fp)}
    (hc : Chunked w bs) :
    ((spongeIns π s bs).flatMap fun x => List.ofFn (lo x)).take bs.flatten.length =
      bs.flatten := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := hc
    have hb : b.length ≤ w := h1 b (by simp)
    simp only [spongeIns, List.flatMap_cons, List.flatten_cons, List.length_append]
    by_cases hn : bs = []
    · subst hn
      simp only [List.flatMap_nil, List.append_nil, List.flatten_nil, List.length_nil,
        Nat.add_zero, spongeIns]
      exact take_lo_setRate s hb
    · have hbw : b.length = w := h2 b (by rw [List.dropLast_cons_of_ne_nil hn]; simp)
      rw [lo_setRate_full s hbw, List.take_append, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left]
      congr 1
      refine ih _ ⟨fun b' hb' => h1 b' (by simp [hb']), fun b' hb' => h2 b' ?_⟩
      rw [List.dropLast_cons_of_ne_nil hn]
      exact List.mem_cons_of_mem _ hb'

theorem spongeRun_eq (π : StW w → StW w) (s : StW w) (bs : List (List Fp)) :
    spongeRun π s bs = ((spongeIns π s bs).getLast?.map π).getD s := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [spongeRun, ih, spongeIns]
    cases h : spongeIns π (π (setRate s b)) bs with
    | nil => simp
    | cons y ys =>
      simp only [List.getLast?_cons_cons,
        List.getLast?_eq_some_getLast (List.cons_ne_nil y ys), Option.map_some, Option.getD_some]

theorem spongeIns_eq_nil {π : StW w → StW w} {s : StW w} {bs : List (List Fp)} :
    spongeIns π s bs = [] ↔ bs = [] := by
  cases bs <;> simp [spongeIns]

theorem schain_append {π : StW w → StW w} {s : StW w} {l : List (StW w)} {x : StW w} :
    SChain π s (l ++ [x]) ↔ SChain π s l ∧ hi x = hi ((l.getLast?.map π).getD s) := by
  induction l generalizing s with
  | nil => simp [SChain]
  | cons y l ih =>
    simp only [List.cons_append, SChain, ih]
    cases l with
    | nil => simp [and_assoc]
    | cons z l => simp [List.getLast?_cons, and_assoc]

/-- The sponge calls hashing `G`. -/
abbrev sIns (π : StW w → StW w) (G : List Fp) : List (StW w) := spongeIns π 0 (chunk w G)

theorem schain_sIns (π : StW w → StW w) (G : List Fp) : SChain π 0 (sIns π G) :=
  schain_spongeIns π 0 (chunked_chunk G).1

theorem sIns_eq_nil [Rate w] {π : StW w → StW w} {G : List Fp} : sIns π G = [] ↔ G = [] := by
  rw [sIns, spongeIns_eq_nil, chunk_eq_nil Rate.pos]

theorem spongeF_eq (π : StW w → StW w) (G : List Fp) :
    spongeF π G = lo (((sIns π G).getLast?.map π).getD 0) := by
  rw [spongeF, spongeRun_eq]

/-! ## Forward-first calls -/

section Trace

variable {t : Hist w} {π : Equiv.Perm (StW w)} (ht : ∀ e ∈ t, π (inp e) = out e)
  (hnc : NoColl t)
include ht hnc

/-- **Sponge calls are forward-first, in order**, and after any forward-first call whose
output capacity they continue. -/
theorem schain_ff {s : StW w} {l : List (StW w)} (hc : SChain π s l)
    (hin : ∀ y ∈ l, y ∈ t.map inp)
    (hs : hi s = 0 ∨ ∃ z ∈ t.map inp, FFirst t z ∧ hi (π z) = hi s) :
    (∀ y ∈ l, FFirst t y) ∧ l.Pairwise (fun a b => firstIdx t a < firstIdx t b) ∧
      ∀ y ∈ l, ∀ z ∈ t.map inp, FFirst t z → hi (π z) = hi s → firstIdx t z < firstIdx t y := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hc⟩ := hc
    have hxin : x ∈ t.map inp := hin x (by simp)
    have hz : ∀ z ∈ t.map inp, FFirst t z → hi (π z) = hi s →
        firstIdx t z < firstIdx t x ∧ FFirst t x := fun z hzin hfz hzs =>
      link_ff ht hnc hzin hxin hfz (s₁ := true) (s₂ := true) (j := 0) zero_mem_offsets
        (by show hi (π z) = hi x + off 0; rw [off_zero, add_zero, hx, hzs])
    have hfx : FFirst t x := by
      rcases hs with h0 | ⟨z, hzin, hfz, hzs⟩
      · exact ffirst_of_const ht hnc hxin (s := true) (j := 0) zero_mem_offsets
          (by show hi x = off 0; rw [off_zero, hx, h0])
      · exact (hz z hzin hfz hzs).2
    obtain ⟨hall, hpw, hbef⟩ := ih hc (fun y hy => hin y (by simp [hy]))
      (Or.inr ⟨x, hxin, hfx, rfl⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hfx
      · exact hall y hy
    · exact List.pairwise_cons.2 ⟨fun y hy => hbef y hy x hxin hfx rfl, hpw⟩
    · intro y hy z hzin hfz hzs
      have h1 := (hz z hzin hfz hzs).1
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h1
      · exact h1.trans (hbef y hy x hxin hfx rfl)

/-- A forward-first edge is what `findOut` finds by a half of its output. -/
theorem findOut_unique {x : StW w} (hx : x ∈ t.map inp) (hf : FFirst t x) {m : ℕ}
    (hm : firstIdx t x < m) (s : Bool) :
    findOut (t.take m) s (half s (π x)) = some (x, π x) := by
  unfold findOut
  rw [findFF_unique ht hx hf hm (P := fun e => half s e.2 = half s (π x)) rfl
    (fun z hz hfz hP => ff_unique' ht hnc hz hx hfz hf (s₁ := s) (s₂ := s) (j := 0)
      zero_mem_offsets (by rw [off_zero, add_zero]; exact hP))]
  rfl

/-- Walking a sponge chain back from its last call recovers it. -/
theorem spongeBack_schain {m : ℕ} :
    ∀ (l : List (StW w)) (hl : l ≠ []), SChain π 0 l → (∀ y ∈ l, y ∈ t.map inp) →
      (∀ y ∈ l, FFirst t y) → (∀ y ∈ l, firstIdx t y < m) →
      spongeBack (t.take m) (l.length - 1) (l.getLast hl) = some l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro hl; exact absurd rfl hl
  | append_singleton l x ih =>
    intro _ hc hin hff hm
    rw [schain_append] at hc
    obtain ⟨hc, hx⟩ := hc
    cases l with
    | nil =>
      simp only [List.nil_append, List.length_singleton, List.getLast_singleton]
      rw [spongeBack, ite_eq_left (by rw [hx]; exact hi_zero)]
    | cons y l =>
      have hne : y :: l ≠ [] := List.cons_ne_nil _ _
      set z := (y :: l).getLast hne with hzdef
      have hlast : (y :: l).getLast? = some z := List.getLast?_eq_some_getLast hne
      rw [hlast] at hx
      simp only [Option.map_some, Option.getD_some] at hx
      have hzmem : z ∈ y :: l := List.getLast_mem hne
      have hzin : z ∈ t.map inp := hin z (List.mem_append_left _ hzmem)
      have hfz : FFirst t z := hff z (List.mem_append_left _ hzmem)
      rw [List.getLast_append_singleton,
        show (y :: l ++ [x]).length - 1 = ((y :: l).length - 1) + 1 by simp, spongeBack, hx,
        show hi (π z) = half true (π z) from rfl,
        findOut_unique ht hnc hzin hfz (hm z (List.mem_append_left _ hzmem)) true]
      simp only [Option.bind_some]
      rw [ih hne hc (fun v hv => hin v (List.mem_append_left _ hv))
        (fun v hv => hff v (List.mem_append_left _ hv))
        (fun v hv => hm v (List.mem_append_left _ hv))]
      simp

/-- **Sponge extraction.** -/
theorem unsponge_spongeF [Rate w] {G : List Fp} (hin : ∀ y ∈ sIns π G, y ∈ t.map inp)
    {m : ℕ} (hm : ∀ y ∈ sIns π G, firstIdx t y < m) :
    unsponge (t.take m) (spongeF π G) G.length = some G := by
  unfold unsponge
  by_cases hG : G = []
  · subst hG
    simp [spongeF, chunk_nil, spongeRun]
    rfl
  · have hne : sIns π G ≠ [] := fun h => hG (sIns_eq_nil.1 h)
    obtain ⟨hff, -, -⟩ := schain_ff ht hnc (schain_sIns π G) hin (Or.inl hi_zero)
    set l := sIns π G with hl
    set z := l.getLast hne with hzdef
    have hzmem : z ∈ l := List.getLast_mem hne
    have hrun : spongeF π G = half false (π z) := by
      simp only [spongeF_eq, ← hl, List.getLast?_eq_some_getLast hne, Option.map_some,
        Option.getD_some, half]
      rfl
    rw [ite_eq_right (by simpa using hG), hrun,
      findOut_unique ht hnc (hin z hzmem) (hff z hzmem) (hm z hzmem) false]
    simp only [Option.bind_some]
    have hlen : nCalls w G.length - 1 = l.length - 1 := by
      rw [hl, sIns, length_spongeIns, length_chunk G Rate.pos]
    rw [hlen, spongeBack_schain ht hnc l hne (schain_sIns π G) hin hff hm]
    simp only [Option.map_some, Option.some.injEq]
    have := take_flatMap_spongeIns (π := π) 0 (chunked_chunk (w := w) G)
    rwa [flatten_chunk G Rate.pos] at this

end Trace

end Verifier.HashW
