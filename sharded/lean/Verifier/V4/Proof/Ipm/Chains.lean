import Verifier.V4.Proof.FieldBasis
import Verifier.V4.Spec.Ideal

/-!
# Chains of samples and their densities

A challenge of the v4 transcript is read from the outputs of a forward chain of permutation
calls: the challenger duplexes, then **pops from the end** of the 6-cell output rate; when the
rate is exhausted it duplexes again with no input, i.e. it calls `π` on the previous output
(`V4/Exec/Challenger.lean`).  So sample `s` (`s = 0, 1, …`) of a challenge round that starts
with a fresh duplex call `x` is cell `5 − s % 6` of state `s / 6` of the chain
`π x, π² x, …` (`sampleCell`).  With chains of `43` states (`iterList π (π x) 42`) this covers
the `257` samples of the query phase (proof of work, then `256` indices), and every other
round (`3` samples for one extension element, `6` for the LogUp pair).

* `chainSet m P`: the chains of `43` states whose first `m` samples satisfy `P`;
* `mem_chainSet_iff`: membership of a list of `43` states;
* `card_chainSet_le`: at most `#{u | P u} · p^(516 − m)` chains (`m ≤ 258`), i.e. density
  `#{u | P u} / p^m`: the samples of a uniform chain are uniform and independent;
* `card_filter_K3`, `card_filter_K3K3`: three (six) samples read as one (two) elements of
  `K3` are uniform (`card_filter_ofCoeffs3`);
* `card_filter_mod_le`: `#{a ∈ Fp | a mod 2^b ∈ S} ≤ |S| · (p / 2^b + 1)` (the bias of
  `sample_bits`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Finset Verifier.OracleComp

/-! ## A generic count -/

open Classical in
/-- Reading `m` distinct coordinates of a uniform function: a predicate of the readings holds
for `#{u | P u} · |F|^(|ι| − m)` functions. -/
theorem card_filter_comp_inj {ι F : Type} [Fintype ι] [DecidableEq ι] [Fintype F]
    {m : ℕ} (e : Fin m → ι) (he : Function.Injective e) (P : (Fin m → F) → Prop)
    [DecidablePred P] :
    (univ.filter fun v : ι → F => P (fun j => v (e j))).card =
      (univ.filter P).card * Fintype.card F ^ (Fintype.card ι - m) := by
  let E : (ι → F) ≃ (Fin m → F) × ({i // i ∉ Set.range e} → F) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) fun _ => F).trans
      (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective e he).symm (Equiv.refl F))
        (Equiv.refl _))
  have hE : ∀ v, (E v).1 = fun j => v (e j) := fun v => rfl
  have h : (univ.filter fun v : ι → F => P (fun j => v (e j))) =
      ((univ.filter P) ×ˢ (univ : Finset ({i // i ∉ Set.range e} → F))).map
        E.symm.toEmbedding := by
    ext v
    rw [mem_map_equiv, Equiv.symm_symm]
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true, hE]
  rw [h, card_map, card_product, card_univ, Fintype.card_fun, Fintype.card_subtype_compl,
    Set.card_range_of_injective he, Fintype.card_fin]

/-! ## Samples of a chain -/

/-- The chain length: `43` states (`k = 42` in `HitsChainBad`). -/
def chainLen : ℕ := 43

theorem chainLen_eq : chainLen = 43 := rfl

/-- Where sample `s` sits: cell `5 − s % 6` of state `s / 6`. -/
def sampleCell (s : ℕ) : ℕ × ℕ := (s / 6, 5 - s % 6)

theorem sampleCell_inj {s s' : ℕ} (h : sampleCell s = sampleCell s') : s = s' := by
  simp only [sampleCell, Prod.mk.injEq] at h
  have h1 := h.1
  have h2 : s % 6 = s' % 6 := by have := Nat.mod_lt s (by norm_num : 6 > 0); have := Nat.mod_lt s' (by norm_num : 6 > 0); omega
  rw [← Nat.div_add_mod s 6, ← Nat.div_add_mod s' 6, h1, h2]

/-- Sample `s` of a chain given as a function (`0` out of range). -/
def sampleG (g : Fin chainLen → St12) (s : ℕ) : Fp :=
  if h : s / 6 < chainLen then g ⟨s / 6, h⟩ ⟨5 - s % 6, by omega⟩ else 0

/-- Sample `s` of a chain given as a list (`0` out of range). -/
def sampleL (l : List St12) (s : ℕ) : Fp :=
  if h : 5 - s % 6 < 6 + 6 then (l.getD (s / 6) 0) ⟨5 - s % 6, h⟩ else 0

theorem sampleL_ofFn (g : Fin chainLen → St12) (s : ℕ) (hs : s / 6 < chainLen) :
    sampleL (List.ofFn g) s = sampleG g s := by
  unfold sampleL sampleG
  rw [dite_eq_left (by omega), dite_eq_left hs, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hs]

/-- The first `m` samples of a chain. -/
def samplesG (m : ℕ) (g : Fin chainLen → St12) : Fin m → Fp := fun s => sampleG g s

open Classical in
/-- **The chains whose first `m` samples satisfy `P`.** -/
noncomputable def chainSet (m : ℕ) (P : (Fin m → Fp) → Prop) : Finset (List St12) :=
  ((univ : Finset (Fin chainLen → St12)).filter fun g => P (samplesG m g)).image List.ofFn

theorem samplesG_eq (g : Fin chainLen → St12) (m : ℕ) (hm : m ≤ 258) :
    samplesG m g = fun s : Fin m => sampleL (List.ofFn g) s.val :=
  funext fun s => (sampleL_ofFn g s.val (by have := s.2; rw [chainLen_eq]; omega)).symm

theorem ofFn_getD (l : List St12) (hl : l.length = chainLen) :
    List.ofFn (fun i : Fin chainLen => l.getD i 0) = l := by
  refine List.ext_getElem (by rw [List.length_ofFn, hl]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    Option.getD_some]

theorem mem_chainSet_iff {m : ℕ} (hm : m ≤ 258) (P : (Fin m → Fp) → Prop) {l : List St12}
    (hl : l.length = chainLen) :
    l ∈ chainSet m P ↔ P fun s : Fin m => sampleL l s.val := by
  classical
  unfold chainSet
  rw [mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    simp only [mem_filter, mem_univ, true_and] at hg
    rw [samplesG_eq g m hm] at hg
    exact hg
  · intro hP
    refine ⟨fun i : Fin chainLen => l.getD i 0, ?_, ofFn_getD l hl⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [samplesG_eq _ m hm, ofFn_getD l hl]
    exact hP

/-- The cell of the curried chain sample `s` reads. -/
def cellIdx (m : ℕ) (hm : m ≤ 258) (s : Fin m) : Fin chainLen × Fin (6 + 6) :=
  (⟨s.val / 6, by have := s.2; rw [chainLen_eq]; omega⟩, ⟨5 - s.val % 6, by omega⟩)

theorem cellIdx_inj (m : ℕ) (hm : m ≤ 258) : Function.Injective (cellIdx m hm) := by
  intro s s' h
  simp only [cellIdx, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Fin.ext (sampleCell_inj (by simp only [sampleCell, Prod.mk.injEq]; exact h))

open Classical in
/-- **Density of a chain set**: at most `#{u | P u} · p^(516 − m)` chains of `43` states. -/
theorem card_chainSet_le {m : ℕ} (hm : m ≤ 258) (P : (Fin m → Fp) → Prop) :
    (chainSet m P).card ≤ (univ.filter P).card * Fintype.card Fp ^ (chainLen * (6 + 6) - m) := by
  refine card_image_le.trans (le_of_eq ?_)
  have hc := card_filter_comp_inj (F := Fp) (cellIdx m hm) (cellIdx_inj m hm) P
  have hι : Fintype.card (Fin chainLen × Fin (6 + 6)) = chainLen * (6 + 6) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hι] at hc
  rw [← hc]
  have hread : ∀ g : Fin chainLen → St12,
      samplesG m g = fun j => (fun c : Fin chainLen × Fin (6 + 6) => g c.1 c.2) (cellIdx m hm j) := by
    intro g
    funext s
    unfold samplesG sampleG
    rw [dite_eq_left (by have := s.2; rw [chainLen_eq]; omega)]
    rfl
  refine card_bij (fun g _ => fun c => g c.1 c.2) (fun g hg => ?_) (fun g _ g' _ h => ?_)
    (fun v hv => ⟨fun q j => v (q, j), ?_, rfl⟩)
  · simp only [mem_filter, mem_univ, true_and] at hg ⊢
    rw [← hread]; exact hg
  · funext q j
    exact congrFun h (q, j)
  · simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rw [hread]; exact hv

/-! ## Samples read as challenges -/

/-- The extension element sampled as samples `o, o + 1, o + 2` (`c0` first). -/
noncomputable def chalAt {m : ℕ} (u : Fin m → Fp) (o : ℕ) : K3 :=
  ofCoeffs3 fun i => if h : o + i.val < m then u ⟨o + i.val, h⟩ else 0

theorem chalAt_zero (u : Fin 3 → Fp) : chalAt u 0 = ofCoeffs3 u := by
  unfold chalAt
  congr 1
  funext i
  rw [dite_eq_left (by omega)]
  exact congrArg u (Fin.ext (by simp))

open Classical in
/-- Three samples read as one element of `K3` are uniform. -/
theorem card_filter_K3 (B : Finset K3) :
    (univ.filter fun u : Fin 3 → Fp => chalAt u 0 ∈ B).card = B.card := by
  have h := card_filter_ofCoeffs3 (· ∈ B)
  rw [filter_mem_eq_inter, univ_inter] at h
  rw [← h]
  exact congrArg Finset.card (filter_congr fun u _ => by rw [chalAt_zero])

theorem chalAt6_fst (u : Fin 6 → Fp) :
    chalAt u 0 = ofCoeffs3 fun i => u (Fin.castAdd 3 i) := by
  unfold chalAt
  congr 1
  funext i
  rw [dite_eq_left (by omega)]
  exact congrArg u (Fin.ext (by simp))

theorem chalAt6_snd (u : Fin 6 → Fp) :
    chalAt u 3 = ofCoeffs3 fun i => u (Fin.natAdd 3 i) := by
  unfold chalAt
  congr 1
  funext i
  rw [dite_eq_left (by omega)]
  exact congrArg u (Fin.ext (by simp; omega))

open Classical in
/-- Six samples read as two elements of `K3` are uniform. -/
theorem card_filter_K3K3 (B : Finset (K3 × K3)) :
    (univ.filter fun u : Fin 6 → Fp => (chalAt u 0, chalAt u 3) ∈ B).card = B.card := by
  let E : (Fin 6 → Fp) ≃ K3 × K3 :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Fp)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) Fp).trans
        (Equiv.prodCongr coeffEquiv3 coeffEquiv3))
  have hE : ∀ u, E u = (chalAt u 0, chalAt u 3) := by
    intro u
    rw [chalAt6_fst, chalAt6_snd, ← coeffEquiv3_apply, ← coeffEquiv3_apply]
    rfl
  have h : (univ.filter fun u : Fin 6 → Fp => (chalAt u 0, chalAt u 3) ∈ B) =
      B.map E.symm.toEmbedding := by
    ext u
    rw [mem_map_equiv, Equiv.symm_symm, mem_filter, hE]
    simp
  rw [h, card_map]

/-! ## The bias of `sample_bits` -/

/-- At most `n / m + 1` numbers below `n` are `r` modulo `m`. -/
theorem card_mod_eq_le (n m r : ℕ) (_hm : 0 < m) :
    ((range n).filter fun a => a % m = r).card ≤ n / m + 1 := by
  calc ((range n).filter fun a => a % m = r).card
      ≤ (range (n / m + 1)).card := by
        refine card_le_card_of_injOn (fun a => a / m) (fun a ha => ?_) (fun a ha b hb h => ?_)
        · simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at ha
          simp only [coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right ha.1.le)
        · simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at ha hb
          simp only at h
          rw [← Nat.div_add_mod a m, ← Nat.div_add_mod b m, h, ha.2, hb.2]
    _ = n / m + 1 := card_range _

open Classical in
/-- **The bias of `sample_bits`**: at most `|S| · (p / 2^b + 1)` field elements have their
low `b` bits in `S`. -/
theorem card_filter_mod_le (b : ℕ) (S : Finset ℕ) {p : ℕ} (hp : Fintype.card Fp = p) :
    (univ.filter fun a : Fp => a.val % 2 ^ b ∈ S).card ≤ S.card * (p / 2 ^ b + 1) := by
  have hval : Function.Injective (fun a : Fp => a.val) := ZMod.val_injective _
  calc (univ.filter fun a : Fp => a.val % 2 ^ b ∈ S).card
      ≤ ((range (Fintype.card Fp)).filter fun n => n % 2 ^ b ∈ S).card := by
        refine card_le_card_of_injOn (fun a => a.val) (fun a ha => ?_) (fun a _ b _ h => hval h)
        simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha
        simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
        exact ⟨by rw [ZMod.card]; exact ZMod.val_lt a, ha⟩
    _ = (S.biUnion fun r => (range (Fintype.card Fp)).filter fun n => n % 2 ^ b = r).card := by
        refine congrArg Finset.card (Finset.ext fun n => ?_)
        simp only [mem_filter, mem_range, mem_biUnion]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨_, h2, h1, rfl⟩
        · rintro ⟨r, hr, h1, rfl⟩; exact ⟨h1, hr⟩
    _ ≤ ∑ r ∈ S, ((range (Fintype.card Fp)).filter fun n => n % 2 ^ b = r).card :=
        card_biUnion_le
    _ = ∑ r ∈ S, ((range p).filter fun n => n % 2 ^ b = r).card := by rw [hp]
    _ ≤ ∑ _r ∈ S, (p / 2 ^ b + 1) :=
        sum_le_sum fun r _ => card_mod_eq_le _ _ _ (by positivity)
    _ = S.card * (p / 2 ^ b + 1) := by rw [sum_const, smul_eq_mul]

end Verifier.V4.Ipm
