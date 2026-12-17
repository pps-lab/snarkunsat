import Verifier.V4.Proof.Hash.Generic.Link

/-!
# Searches over forward-first edges (generic rate)

* `findFF_eq_some_iff`: `findFF h P` is the earliest forward-first edge of `h` satisfying `P`;
* `ffEdge_eq_some_iff_of_trace`: on a trace of `π`, the forward-first edges are exactly the
  edges `(x, π x)` whose first occurrence is forward, at index `firstIdx t x`;
* `findFF_unique`: a forward-first edge of `t` before `m` satisfying `P`, with no other
  forward-first edge of `t` satisfying `P`, is what `findFF (t.take m) P` finds;
* monotonicity in the history: `findFF_prefix`, `absorbedBlocks_mono'`, `extractRows_mono'`.
-/

-- (the linter times out on statements mentioning `collBad`)
set_option linter.constructorNameAsVariable false

namespace Verifier.HashW

open OracleComp

variable {w : ℕ}

/-! ## The earliest index -/

theorem findSome_range_eq_some_iff {β : Type} {f : ℕ → Option β} {n : ℕ} {b : β} :
    (List.range n).findSome? f = some b ↔ ∃ i < n, f i = some b ∧ ∀ j < i, f j = none := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.findSome?_append]
    cases h : (List.range n).findSome? f with
    | some b' =>
      simp only [Option.some_or, Option.some.injEq]
      obtain ⟨i, hi, hfi, hj⟩ := ih.1 h
      constructor
      · rintro rfl; exact ⟨i, by omega, hfi, hj⟩
      · rintro ⟨i', hi', hfi', hj'⟩
        rcases lt_trichotomy i i' with hlt | heq | hlt
        · rw [hj' i hlt] at hfi; simp at hfi
        · subst heq
          rw [hfi] at hfi'
          exact Option.some.inj hfi'
        · rw [hj i' hlt] at hfi'; simp at hfi'
    | none =>
      rw [List.findSome?_eq_none_iff] at h
      simp only [Option.none_or, List.findSome?_cons, List.findSome?_nil]
      constructor
      · intro hn
        refine ⟨n, by omega, ?_, fun j hj => h j (List.mem_range.2 hj)⟩
        cases hfn : f n <;> simp_all
      · rintro ⟨i, hi, hfi, hj⟩
        rcases Nat.lt_or_ge i n with hin | hin
        · rw [h i (List.mem_range.2 hin)] at hfi; simp at hfi
        · obtain rfl : i = n := by omega
          simp [hfi]

/-! ## Forward-first edges -/

theorem ffEdge_eq_some_iff {h : Hist w} {i : ℕ} {x y : StW w} :
    ffEdge h i = some (x, y) ↔ h[i]? = some (.fwd x, y) ∧ Fresh (h.take i) (.fwd x) := by
  classical
  unfold ffEdge
  split
  · rename_i x' y' heq
    rw [heq]
    split_ifs with hf
    · simp only [Option.some.injEq, Prod.mk.injEq, Query.fwd.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hf⟩
      · rintro ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, rfl⟩
    · simp only [false_iff, not_and, Option.some.injEq, Prod.mk.injEq,
        Query.fwd.injEq]
      rintro ⟨rfl, rfl⟩; exact hf
  · rename_i hne
    simp only [reduceCtorEq, false_iff, not_and]
    intro he
    exact absurd he (hne x y)

theorem lt_of_ffEdge {h : Hist w} {i : ℕ} {e : StW w × StW w} (he : ffEdge h i = some e) :
    i < h.length := by
  rcases e with ⟨x, y⟩
  obtain ⟨h1, -⟩ := ffEdge_eq_some_iff.1 he
  exact (List.getElem?_eq_some_iff.1 h1).1

theorem ffEdge_take {h : Hist w} {i m : ℕ} (him : i < m) : ffEdge (h.take m) i = ffEdge h i := by
  unfold ffEdge
  rw [List.getElem?_take, ite_eq_left him, List.take_take, min_eq_left him.le]

theorem ffEdge_prefix {h h' : Hist w} (hp : h <+: h') {i : ℕ} (hi : i < h.length) :
    ffEdge h' i = ffEdge h i := by
  rw [List.prefix_iff_eq_take.1 hp, ffEdge_take hi]

/-! ## Earliest matches -/

theorem findFF_eq_some_iff {h : Hist w} {P : StW w × StW w → Prop} {i : ℕ} {e : StW w × StW w} :
    findFF h P = some (i, e) ↔
      ffEdge h i = some e ∧ P e ∧ ∀ j < i, ∀ e', ffEdge h j = some e' → ¬ P e' := by
  classical
  unfold findFF
  rw [findSome_range_eq_some_iff]
  constructor
  · rintro ⟨i', hi', hf, hj⟩
    cases hfe : ffEdge h i' with
    | none => simp [hfe] at hf
    | some e' =>
      simp only [hfe, Option.bind_some] at hf
      split_ifs at hf with hP
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      refine ⟨hfe, hP, fun j hji e'' he'' hP'' => ?_⟩
      have := hj j hji
      simp [he'', hP''] at this
  · rintro ⟨hfe, hP, hj⟩
    refine ⟨i, lt_of_ffEdge hfe, by simp [hfe, hP], fun j hji => ?_⟩
    cases hfj : ffEdge h j with
    | none => simp
    | some e' => simp [hj j hji e' hfj]

theorem findFF_prefix {h h' : Hist w} (hp : h <+: h') {P : StW w × StW w → Prop} {r : ℕ × StW w × StW w}
    (hr : findFF h P = some r) : findFF h' P = some r := by
  rcases r with ⟨i, e⟩
  obtain ⟨hfe, hP, hj⟩ := findFF_eq_some_iff.1 hr
  have hi := lt_of_ffEdge hfe
  refine findFF_eq_some_iff.2 ⟨by rw [ffEdge_prefix hp hi]; exact hfe, hP, fun j hji e' he' => ?_⟩
  rw [ffEdge_prefix hp (by omega)] at he'
  exact hj j hji e' he'

theorem findFF_some_lt {h : Hist w} {P : StW w × StW w → Prop} {i : ℕ} {e : StW w × StW w}
    (hr : findFF h P = some (i, e)) : i < h.length :=
  lt_of_ffEdge (findFF_eq_some_iff.1 hr).1

/-! ## On a trace -/

section Trace

variable {t : Hist w} {π : Equiv.Perm (StW w)} (ht : ∀ e ∈ t, π (inp e) = out e)
include ht

/-- The forward-first edges of a trace are the edges `(x, π x)` whose first occurrence is
forward, found at `firstIdx t x`. -/
theorem ffEdge_eq_some_iff_of_trace {i : ℕ} {x y : StW w} :
    ffEdge t i = some (x, y) ↔
      x ∈ t.map inp ∧ FFirst t x ∧ i = firstIdx t x ∧ y = π x := by
  constructor
  · intro he
    obtain ⟨h1, hfr⟩ := ffEdge_eq_some_iff.1 he
    obtain ⟨hi, hti⟩ := List.getElem?_eq_some_iff.1 h1
    have hinp : inp t[i] = x := by rw [hti]; rfl
    have hx : x ∈ t.map inp := List.mem_map.2 ⟨_, List.getElem_mem hi, hinp⟩
    have hidx : firstIdx t x = i := by
      refine firstIdx_eq hi hinp fun j hj heq => ?_
      exact hfr _ (mem_take_of_lt hj (by omega)) heq
    have hy : y = π x := by
      have := ht _ (List.getElem_mem hi)
      rw [hinp, hti] at this
      exact this.symm
    refine ⟨hx, (ffirst_iff hx).2 ⟨y, by rw [hidx]; exact h1⟩, hidx.symm, hy⟩
  · rintro ⟨hx, hf, rfl, rfl⟩
    obtain ⟨y, hy, hfr⟩ := hf
    have he := ffirst_entry ht hx ⟨y, hy, hfr⟩
    refine ffEdge_eq_some_iff.2 ⟨?_, hfr⟩
    rw [List.getElem?_eq_getElem (firstIdx_lt hx), he]

theorem ffEdge_firstIdx {x : StW w} (hx : x ∈ t.map inp) (hf : FFirst t x) :
    ffEdge t (firstIdx t x) = some (x, π x) :=
  (ffEdge_eq_some_iff_of_trace ht).2 ⟨hx, hf, rfl, rfl⟩

/-- **Earliest match on a trace.**  If `x` first occurs forward before `m`, `(x, π x)`
satisfies `P`, and any forward-first edge of `t` satisfying `P` is `x`'s, then
`findFF (t.take m) P` finds `x`. -/
theorem findFF_unique {P : StW w × StW w → Prop} {x : StW w} (hx : x ∈ t.map inp) (hf : FFirst t x)
    {m : ℕ} (hm : firstIdx t x < m) (hP : P (x, π x))
    (huniq : ∀ z, z ∈ t.map inp → FFirst t z → P (z, π z) → z = x) :
    findFF (t.take m) P = some (firstIdx t x, x, π x) := by
  refine findFF_eq_some_iff.2 ⟨?_, hP, fun j hj e' he' hP' => ?_⟩
  · rw [ffEdge_take hm]; exact ffEdge_firstIdx ht hx hf
  · rw [ffEdge_take (by omega)] at he'
    rcases e' with ⟨z, y⟩
    obtain ⟨hz, hfz, rfl, rfl⟩ := (ffEdge_eq_some_iff_of_trace ht).1 he'
    have := huniq z hz hfz hP'
    subst this
    omega

end Trace

/-! ## Monotonicity in the history -/

theorem findOut_prefix {h h' : Hist w} (hp : h <+: h') {s : Bool} {b : Blk w} {e : StW w × StW w}
    (he : findOut h s b = some e) : findOut h' s b = some e := by
  unfold findOut at *
  cases hf : findFF h (fun e => half s e.2 = b) with
  | none => simp [hf] at he
  | some r =>
    rw [findFF_prefix hp hf]
    rw [hf] at he
    exact he

theorem absorbedAux_mono {h h' : Hist w} (hp : h <+: h') {fuel fuel' : ℕ} (hf : fuel ≤ fuel')
    {x : StW w} {bs : List (List Fp)} (hb : absorbedAux fuel h x = some bs) :
    absorbedAux fuel' h' x = some bs := by
  induction fuel generalizing h h' fuel' x bs with
  | zero =>
    unfold absorbedAux at hb ⊢
    cases hk : stepK 0 x with
    | some k => rw [hk] at hb; exact hb
    | none => rw [hk] at hb; simp at hb
  | succ n ih =>
    unfold absorbedAux at hb ⊢
    cases hk : stepK 0 x with
    | some k => rw [hk] at hb; exact hb
    | none =>
      rw [hk] at hb
      simp only at hb
      obtain ⟨n', rfl⟩ : ∃ n', fuel' = n' + 1 := ⟨fuel' - 1, by omega⟩
      simp only
      cases hfp : findPred h x with
      | none => rw [hfp] at hb; simp at hb
      | some r =>
        rcases r with ⟨i, e⟩
        rw [hfp] at hb
        have hfp' : findPred h' x = some (i, e) := findFF_prefix hp hfp
        rw [hfp']
        simp only at hb ⊢
        cases hr : absorbedAux n (h.take i) e.1 with
        | none => rw [hr] at hb; simp at hb
        | some bs0 =>
          rw [hr] at hb
          have hi : i < h.length := findFF_some_lt hfp
          have htake : h'.take i = h.take i := by
            rw [List.prefix_iff_eq_take.1 hp, List.take_take, min_eq_left hi.le]
          rw [htake, ih (List.prefix_refl _) (by omega) hr]
          exact hb

/-- Reconstruction only grows with the history. -/
theorem absorbedBlocks_mono' {h h' : Hist w} (hp : h <+: h') {x : StW w} {bs : List (List Fp)}
    (hb : absorbedBlocks h x = some bs) : absorbedBlocks h' x = some bs :=
  absorbedAux_mono hp hp.length_le hb

theorem spongeBack_prefix {h h' : Hist w} (hp : h <+: h') {n : ℕ} {x : StW w} {xs : List (StW w)}
    (hb : spongeBack h n x = some xs) : spongeBack h' n x = some xs := by
  induction n generalizing x xs with
  | zero => rw [spongeBack] at hb ⊢; exact hb
  | succ n ih =>
    rw [spongeBack] at hb ⊢
    obtain ⟨e, he, hr⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.1 hr
    rw [findOut_prefix hp he]
    simp [ih hys]

theorem unsponge_prefix {h h' : Hist w} (hp : h <+: h') {d : Blk w} {w : ℕ} {G : List Fp}
    (hb : unsponge h d w = some G) : unsponge h' d w = some G := by
  unfold unsponge at *
  split_ifs at hb ⊢ with hw
  · exact hb
  · obtain ⟨e, he, hr⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.1 hr
    rw [findOut_prefix hp he]
    simp [spongeBack_prefix hp hys]

theorem injStep_prefix {h h' : Hist w} (hp : h <+: h') {d : Blk w} {gw : Option ℕ}
    {c : Blk w × Option (List Fp)} (hc : injStep h d gw = some c) : injStep h' d gw = some c := by
  cases gw with
  | none => exact hc
  | some w =>
    unfold injStep at *
    obtain ⟨e, he, hr⟩ := Option.bind_eq_some_iff.1 hc
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.1 hr
    rw [findOut_prefix hp he]
    simp [unsponge_prefix hp hG]

theorem mextract_prefix {h h' : Hist w} (hp : h <+: h') {w0 : ℕ} {d : Blk w}
    {shape : List (Bool × Option ℕ)} {r : List Fp × List (Option (List Fp))}
    (hr : mextract h w0 d shape = some r) : mextract h' w0 d shape = some r := by
  induction shape generalizing d r with
  | nil =>
    rw [mextract] at hr ⊢
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.1 hr
    simp [unsponge_prefix hp hG]
  | cons st shape ih =>
    rcases st with ⟨b, gw⟩
    rw [mextract] at hr ⊢
    obtain ⟨c, hc, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨e, he, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
    rw [injStep_prefix hp hc]
    simp only [Option.bind_some]
    rw [findOut_prefix hp he]
    simp [ih hr']

/-- Extraction only grows with the history. -/
theorem extractRows_mono' {h h' : Hist w} (hp : h <+: h') {root : Blk w} {dims : List (ℕ × ℕ)}
    {index : ℕ} {r : List (List Fp)} (hr : extractRows h root dims index = some r) :
    extractRows h' root dims index = some r := by
  unfold extractRows at *
  obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
  simp [mextract_prefix hp hr']

end Verifier.HashW
