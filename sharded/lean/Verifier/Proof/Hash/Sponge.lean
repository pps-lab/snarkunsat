import Verifier.Proof.Hash.Duplex

/-!
# The leaf sponge: structure, forward-first calls, extraction

* `SChain π s l`: `l` are the inputs of consecutive sponge calls from the state `s` (each
  call keeps the capacity of the previous output); `spongeIns π s G` is one
  (`schain_spongeIns`), absorbing `G` (`take_flatMap_spongeIns`) in `⌈|G|/4⌉` calls;
* `schain_ff`: the calls of a sponge chain from a zero capacity (or from the output of a
  forward-first call) first occur forward, in order;
* `findOut_unique`: a forward-first edge is the one `findOut` finds by any half of its
  output;
* `unsponge_spongeF`: the absorbed elements are extracted from any history containing the
  calls.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.Hash

open OracleComp

/-! ## Rate overwrites -/

theorem hi_setRate (s : St) {b : List Fp} (hb : b.length ≤ 4) : hi (setRate s b) = hi s := by
  funext i
  simp only [hi, setRate, Fin.val_natAdd]
  rw [ite_eq_right (by omega)]

theorem take_lo_setRate (s : St) {b : List Fp} (hb : b.length ≤ 4) :
    (List.ofFn (lo (setRate s b))).take b.length = b := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_ofFn, lo, setRate, Fin.val_castAdd]
    rw [ite_eq_left h2, List.getD, List.getElem?_eq_getElem h2]
    rfl

theorem lo_setRate4 (s : St) (a b c d : Fp) :
    List.ofFn (lo (setRate s [a, b, c, d])) = [a, b, c, d] := by
  have := take_lo_setRate s (b := [a, b, c, d]) (by simp)
  simpa using this

/-! ## Sponge chains -/

/-- `l` are the inputs of consecutive sponge calls starting from the state `s`: each call
keeps the capacity of the state before it. -/
def SChain (π : St → St) : St → List St → Prop
  | _, [] => True
  | s, x :: xs => hi x = hi s ∧ SChain π (π x) xs

theorem schain_spongeIns (π : St → St) (s : St) (G : List Fp) :
    SChain π s (spongeIns π s G) := by
  fun_induction spongeIns π s G with
  | case1 s => trivial
  | case2 s a => exact ⟨hi_setRate s (by simp), trivial⟩
  | case3 s a b => exact ⟨hi_setRate s (by simp), trivial⟩
  | case4 s a b c => exact ⟨hi_setRate s (by simp), trivial⟩
  | case5 s a b c d rest ih => exact ⟨hi_setRate s (by simp), ih⟩

theorem length_spongeIns (π : St → St) (s : St) (G : List Fp) :
    (spongeIns π s G).length = (G.length + 3) / 4 := by
  fun_induction spongeIns π s G with
  | case1 s => rfl
  | case2 s a => simp
  | case3 s a b => simp
  | case4 s a b c => simp
  | case5 s a b c d rest ih => simp only [List.length_cons, ih]; omega

theorem take_flatMap_spongeIns (π : St → St) (s : St) (G : List Fp) :
    ((spongeIns π s G).flatMap fun x => List.ofFn (lo x)).take G.length = G := by
  fun_induction spongeIns π s G with
  | case1 s => rfl
  | case2 s a =>
    simpa using take_lo_setRate s (b := [a]) (by simp)
  | case3 s a b =>
    simpa using take_lo_setRate s (b := [a, b]) (by simp)
  | case4 s a b c =>
    simpa using take_lo_setRate s (b := [a, b, c]) (by simp)
  | case5 s a b c d rest ih =>
    simp only [List.flatMap_cons, lo_setRate4, List.length_cons, List.cons_append,
      List.nil_append, List.take_succ_cons]
    rw [ih]

theorem spongeRun_eq (π : St → St) (s : St) (G : List Fp) :
    spongeRun π s G = ((spongeIns π s G).getLast?.map π).getD s := by
  fun_induction spongeIns π s G with
  | case1 s => rfl
  | case2 s a => rfl
  | case3 s a b => rfl
  | case4 s a b c => rfl
  | case5 s a b c d rest ih =>
    rw [spongeRun, ih]
    cases h : spongeIns π (π (setRate s [a, b, c, d])) rest with
    | nil => simp
    | cons y ys =>
      simp only [List.getLast?_cons_cons,
        List.getLast?_eq_some_getLast (List.cons_ne_nil y ys), Option.map_some, Option.getD_some]

theorem spongeIns_eq_nil {π : St → St} {s : St} {G : List Fp} :
    spongeIns π s G = [] ↔ G = [] := by
  constructor
  · intro h
    have := length_spongeIns π s G
    rw [h] at this
    simp at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  · rintro rfl; rfl

theorem schain_append {π : St → St} {s : St} {l : List St} {x : St} :
    SChain π s (l ++ [x]) ↔ SChain π s l ∧ hi x = hi ((l.getLast?.map π).getD s) := by
  induction l generalizing s with
  | nil => simp [SChain]
  | cons y l ih =>
    simp only [List.cons_append, SChain, ih]
    cases l with
    | nil => simp [and_assoc]
    | cons z l => simp [List.getLast?_cons, and_assoc]

/-! ## Forward-first calls -/

section Trace

variable {t : Hist} {π : Equiv.Perm St} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **Sponge calls are forward-first, in order**, and after any forward-first call whose
output capacity they continue. -/
theorem schain_ff {s : St} {l : List St} (hc : SChain π s l) (hin : ∀ y ∈ l, y ∈ t.map inp)
    (hs : hi s = 0 ∨ ∃ z ∈ t.map inp, FFirst t z ∧ hi (π z) = hi s) :
    (∀ y ∈ l, FFirst t y) ∧ l.Pairwise (fun a b => firstIdx t a < firstIdx t b) ∧
      ∀ y ∈ l, ∀ z ∈ t.map inp, FFirst t z → hi (π z) = hi s → firstIdx t z < firstIdx t y := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hc⟩ := hc
    have hxin : x ∈ t.map inp := hin x (by simp)
    -- every forward-first `z` continued by `x` is before it
    have hz : ∀ z ∈ t.map inp, FFirst t z → hi (π z) = hi s →
        firstIdx t z < firstIdx t x ∧ FFirst t x := fun z hzin hfz hzs =>
      link_ff ht hnc hzin hxin hfz (s₁ := true) (s₂ := true) (j := 0) (by simp [offsets])
        (by show hi (π z) = hi x + off 0; rw [off_zero, add_zero, hx, hzs])
    have hfx : FFirst t x := by
      rcases hs with h0 | ⟨z, hzin, hfz, hzs⟩
      · exact ffirst_of_const ht hnc hxin (s := true) (j := 0) (by simp [offsets])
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
theorem findOut_unique {x : St} (hx : x ∈ t.map inp) (hf : FFirst t x) {m : ℕ}
    (hm : firstIdx t x < m) (s : Bool) : findOut (t.take m) s (half s (π x)) = some (x, π x) := by
  unfold findOut
  rw [findFF_unique ht hx hf hm (P := fun e => half s e.2 = half s (π x)) rfl
    (fun z hz hfz hP => ff_unique' ht hnc hz hx hfz hf (s₁ := s) (s₂ := s) (j := 0)
      (by simp [offsets]) (by rw [off_zero, add_zero]; exact hP))]
  rfl

/-- Walking a sponge chain back from its last call recovers it. -/
theorem spongeBack_schain {m : ℕ} :
    ∀ (l : List St) (hl : l ≠ []), SChain π 0 l → (∀ y ∈ l, y ∈ t.map inp) →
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
        show hi (π z) = half true (π z) from rfl, findOut_unique ht hnc hzin hfz (hm z (List.mem_append_left _ hzmem)) true]
      simp only [Option.bind_some]
      rw [ih hne hc (fun w hw => hin w (List.mem_append_left _ hw))
        (fun w hw => hff w (List.mem_append_left _ hw))
        (fun w hw => hm w (List.mem_append_left _ hw))]
      simp

/-- **Sponge extraction.** -/
theorem unsponge_spongeF {G : List Fp} (hin : ∀ y ∈ spongeIns π 0 G, y ∈ t.map inp) {m : ℕ}
    (hm : ∀ y ∈ spongeIns π 0 G, firstIdx t y < m) :
    unsponge (t.take m) (spongeF π G) G.length = some G := by
  unfold unsponge
  by_cases hG : G = []
  · subst hG
    simp [spongeF, spongeRun]
    rfl
  · have hne : spongeIns π 0 G ≠ [] := fun h => hG (spongeIns_eq_nil.1 h)
    obtain ⟨hff, -, -⟩ := schain_ff ht hnc (schain_spongeIns π 0 G) hin (Or.inl hi_zero)
    set l := spongeIns π 0 G with hl
    set z := l.getLast hne with hzdef
    have hzmem : z ∈ l := List.getLast_mem hne
    have hrun : spongeF π G = half false (π z) := by
      simp only [spongeF, spongeRun_eq, ← hl, List.getLast?_eq_some_getLast hne, Option.map_some,
        Option.getD_some, half]
      rfl
    rw [ite_eq_right (by simpa using hG), hrun,
      findOut_unique ht hnc (hin z hzmem) (hff z hzmem) (hm z hzmem) false]
    simp only [Option.bind_some]
    have hlen : (G.length + 3) / 4 - 1 = l.length - 1 := by rw [hl, length_spongeIns]
    rw [hlen, spongeBack_schain ht hnc l hne (schain_spongeIns π 0 G) hin hff hm]
    simp only [Option.map_some, Option.some.injEq]
    exact take_flatMap_spongeIns _ _ _

end Trace

end Verifier.Hash
