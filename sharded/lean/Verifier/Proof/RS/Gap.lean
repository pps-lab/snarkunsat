import Verifier.Proof.RS.Level

/-!
# The proximity gap for parametrized families, unique-decoding regime

The combinatorial core of `correlated_agreement_weighted` (`Verifier.Proof.RS.Basic`), stated
for a family of words `x ↦ (U x).eval z` with `U x ∈ K[Z]` of degree `≤ l`.

`gap_core`: if more than `2·l·|D|` parameters `z` have their word within `e` errors of a
polynomial `P z` of degree `< k` (`2e + k < |D|`), then there is a set `S ⊆ D` containing the
agreement set of one of them, on which every coefficient `x ↦ (U x).coeff j` agrees with a
polynomial of degree `< k`.

Proof.  Run the generic error locators of `Verifier.Proof.RS.Level` twice.

1. On `D`: outside the roots of `Δ₁` (at most `l·r₁ ≤ l·e` parameters) every good word has
   exactly `r₁` errors, located by `B₁`.  Let `R₀ = {x ∈ D | B₁ x = 0}`: those are errors of
   all such words, so `|R₀| ≤ r₁`.
2. On `D' = D \ R₀`, with the surviving parameters: `r₂`, `Δ₂`, `B₂` as before.  No `B₂ x`
   (`x ∈ D'`) is identically zero: otherwise `x` would be an error of every surviving word, so
   the nonzero `B₁ x` would have more than `l·r₁` roots.  Counting pairs (error position,
   parameter) both ways, `r₂ · #params ≤ |D'| · l·r₂`, so `r₂ = 0` as soon as there are more
   than `l·|D|` surviving parameters — which the hypothesis guarantees.
3. So all surviving words agree with their `P z` on all of `D'`; as there are more than `l`
   of them, interpolating on `D'` shows each coefficient `x ↦ (U x).coeff j` is a polynomial
   of degree `< k` on `D'` (`coeff_agree_of_agree`).  Every surviving word's agreement set
   lies in `D'` (it avoids `R₀`).
-/

namespace Verifier.RS

open Polynomial Finset

variable {K : Type*} [Field K]

variable [DecidableEq K]

/-- A nonzero polynomial vanishes at no more parameters than its degree. -/
theorem card_filter_eval_eq_zero_le {p : K[X]} (hp : p ≠ 0) (s : Finset K) :
    (s.filter fun z => p.eval z = 0).card ≤ p.natDegree := by
  refine card_le_degree_of_subset_roots fun z hz => ?_
  rw [mem_roots hp]
  exact (Finset.mem_filter.1 hz).2

/-- **Agreement on a common set.**  If more than `l` of the words `x ↦ (U x).eval z` agree with
polynomials of degree `< k` on all of `S` (`k ≤ |S|`), then so does every coefficient
`x ↦ (U x).coeff j`. -/
theorem coeff_agree_of_agree (S : Finset K) {k l : ℕ} (hk : k ≤ S.card) (U : K → K[X])
    (hU : ∀ x, (U x).natDegree ≤ l) (G : Finset K) (hG : l < G.card) (P : K → K[X])
    (hP : ∀ z ∈ G, (P z).degree < k)
    (hagree : ∀ z ∈ G, ∀ x ∈ S, (U x).eval z = (P z).eval x) (j : ℕ) :
    ∃ p : K[X], p.degree < k ∧ ∀ x ∈ S, (U x).coeff j = p.eval x := by
  have hinj : Set.InjOn (id : K → K) S := Set.injOn_id _
  let Q : ℕ → K[X] := fun j => Lagrange.interpolate S id (fun x => (U x).coeff j)
  have hPz : ∀ z ∈ G, P z = ∑ j ∈ range (l + 1), z ^ j • Q j := by
    intro z hz
    have hfun : (fun x => (U x).eval z) = ∑ j ∈ range (l + 1), z ^ j • fun x => (U x).coeff j := by
      funext x
      rw [Finset.sum_apply, eval_eq_sum_range' (Nat.lt_succ_of_le (hU x))]
      exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    have h1 := Lagrange.eq_interpolate_of_eval_eq (r := fun x => (U x).eval z) hinj
      (lt_of_lt_of_le (hP z hz) (by exact_mod_cast hk)) (fun x hx => (hagree z hz x hx).symm)
    rw [h1, hfun, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  -- the high coefficients of every `Q j` vanish
  have hhigh : ∀ i, k ≤ i → ∀ j ≤ l, (Q j).coeff i = 0 := by
    intro i hi
    let R : K[X] := ∑ j ∈ range (l + 1), C ((Q j).coeff i) * X ^ j
    have hR : R = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R G (fun z hz => ?_) ?_
      · have h0 : (P z).coeff i = 0 :=
          coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (hP z hz) (by exact_mod_cast hi))
        rw [hPz z hz, finsetSum_coeff] at h0
        simp only [R, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
        rw [← h0]
        exact Finset.sum_congr rfl fun j _ => by rw [coeff_smul, smul_eq_mul, mul_comm]
      · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_) hG
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_X_pow]
        exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    intro j hj
    have := congr_arg (fun p => p.coeff j) hR
    simp only [R, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb])
      (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) h)] at this
    simpa using this
  by_cases hj : j ≤ l
  · refine ⟨Q j, ?_, fun x hx => ?_⟩
    · rw [degree_lt_iff_coeff_zero]
      intro i hi
      exact hhigh i hi j hj
    · exact (Lagrange.eval_interpolate_at_node (fun x => (U x).coeff j) hinj hx).symm
  · refine ⟨0, by rw [degree_zero]; exact WithBot.bot_lt_coe k, fun x _ => ?_⟩
    rw [eval_zero, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hU x) (by omega))]

omit [Field K] [DecidableEq K] in
/-- Double counting of pairs `(x, z)` with `B x` vanishing at `z`. -/
theorem sum_card_filter_comm (D G : Finset K) (Q : K → K → Prop) [∀ x z, Decidable (Q x z)] :
    ∑ z ∈ G, (D.filter fun x => Q x z).card = ∑ x ∈ D, (G.filter fun z => Q x z).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- **The proximity gap, unique-decoding regime** (see the module docstring). -/
theorem gap_core (D : Finset K) {k e l : ℕ} (he : 2 * e + k < D.card) (U : K → K[X])
    (hU : ∀ x, (U x).natDegree ≤ l) (G : Finset K) (P : K → K[X])
    (hP : ∀ z ∈ G, (P z).degree < k) (hE : ∀ z ∈ G, (errs D U (P z) z).card ≤ e)
    (hG : 2 * l * D.card < G.card) :
    ∃ S ⊆ D, (∃ z ∈ G, D.filter (fun x => (U x).eval z = (P z).eval x) ⊆ S) ∧
      ∀ j, ∃ p : K[X], p.degree < k ∧ ∀ x ∈ S, (U x).coeff j = p.eval x := by
  classical
  -- level 1, on `D`
  obtain ⟨r₁, hr₁, Δ₁, hΔ₁, hdΔ₁, B₁, hdB₁, hB₁⟩ := level D he U hU G P hP hE
  set G₁ := G.filter fun z => Δ₁.eval z ≠ 0 with hG₁_def
  have hG₁ : G.card ≤ G₁.card + l * r₁ := by
    have h1 : G₁.card + (G.filter fun z => ¬ Δ₁.eval z ≠ 0).card = G.card :=
      Finset.card_filter_add_card_filter_not (s := G) (fun z => Δ₁.eval z ≠ 0)
    have h2 : (G.filter fun z => ¬ Δ₁.eval z ≠ 0).card ≤ l * r₁ := by
      simp only [not_not]
      exact (card_filter_eval_eq_zero_le hΔ₁ G).trans hdΔ₁
    omega
  have hmem₁ : ∀ z ∈ G₁, z ∈ G ∧ Δ₁.eval z ≠ 0 := fun z hz => Finset.mem_filter.1 hz
  set D' := D.filter fun x => B₁ x ≠ 0 with hD'_def
  set R₀ := D.filter fun x => ¬ B₁ x ≠ 0 with hR₀_def
  have hDcard : D'.card + R₀.card = D.card :=
    Finset.card_filter_add_card_filter_not (s := D) (fun x => B₁ x ≠ 0)
  have hR₀sub : ∀ z ∈ G₁, R₀ ⊆ errs D U (P z) z := by
    intro z hz x hx
    have hx' := Finset.mem_filter.1 hx
    refine ((hB₁ z (hmem₁ z hz).1 (hmem₁ z hz).2).2 x).1 ?_
    rw [not_not.1 hx'.2, eval_zero]
  -- arithmetic consequences of the hypothesis
  have hle₁ : l * r₁ ≤ l * e := Nat.mul_le_mul_left l hr₁
  have hle₂ : 2 * (l * e) ≤ l * D.card := by
    have := Nat.mul_le_mul_left l (show 2 * e ≤ D.card by omega)
    linarith [mul_comm l (2 * e), mul_assoc 2 l e, mul_comm 2 l]
  have hGl : 2 * (l * D.card) < G.card := by rw [← mul_assoc]; exact hG
  have hG₁pos : 0 < G₁.card := by omega
  obtain ⟨z₁, hz₁⟩ := Finset.card_pos.1 hG₁pos
  have hR₀card : R₀.card ≤ r₁ :=
    (Finset.card_le_card (hR₀sub z₁ hz₁)).trans
      (hB₁ z₁ (hmem₁ z₁ hz₁).1 (hmem₁ z₁ hz₁).2).1.le
  -- level 2, on `D' = D \ R₀`
  have herrs' : ∀ z, errs D' U (P z) z = (errs D U (P z) z).filter fun x => B₁ x ≠ 0 := by
    intro z; ext x
    simp only [errs, D', Finset.mem_filter]
    tauto
  have hE' : ∀ z ∈ G₁, (errs D' U (P z) z).card ≤ r₁ - R₀.card := by
    intro z hz
    have h1 := Finset.card_filter_add_card_filter_not
      (s := errs D U (P z) z) (fun x => B₁ x ≠ 0)
    have h2 : ((errs D U (P z) z).filter fun x => ¬ B₁ x ≠ 0) = R₀ := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, h⟩
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, h⟩
      · intro hx
        exact ⟨hR₀sub z hz hx, (Finset.mem_filter.1 hx).2⟩
    have h3 := (hB₁ z (hmem₁ z hz).1 (hmem₁ z hz).2).1
    rw [herrs', ← h3]
    rw [h2] at h1
    omega
  have he' : 2 * (r₁ - R₀.card) + k < D'.card := by omega
  obtain ⟨r₂, hr₂, Δ₂, hΔ₂, hdΔ₂, B₂, hdB₂, hB₂⟩ :=
    level D' he' U hU G₁ P (fun z hz => hP z (hmem₁ z hz).1) hE'
  set G₂ := G₁.filter fun z => Δ₂.eval z ≠ 0 with hG₂_def
  have hG₂ : G₁.card ≤ G₂.card + l * r₂ := by
    have h1 : G₂.card + (G₁.filter fun z => ¬ Δ₂.eval z ≠ 0).card = G₁.card :=
      Finset.card_filter_add_card_filter_not (s := G₁) (fun z => Δ₂.eval z ≠ 0)
    have h2 : (G₁.filter fun z => ¬ Δ₂.eval z ≠ 0).card ≤ l * r₂ := by
      simp only [not_not]
      exact (card_filter_eval_eq_zero_le hΔ₂ G₁).trans hdΔ₂
    omega
  have hmem₂ : ∀ z ∈ G₂, z ∈ G₁ ∧ Δ₂.eval z ≠ 0 := fun z hz => Finset.mem_filter.1 hz
  have hle₃ : l * r₂ ≤ l * e := Nat.mul_le_mul_left l (by omega)
  have hbig : l * D.card < G₂.card := by omega
  have hle₄ : l * r₁ ≤ l * D.card := Nat.mul_le_mul_left l (by omega)
  have hle₅ : l * D'.card ≤ l * D.card := Nat.mul_le_mul_left l (by omega)
  -- no `B₂ x` vanishes identically on `D'`
  have hB₂ne : ∀ x ∈ D', B₂ x ≠ 0 := by
    intro x hx h0
    have hB₁x : B₁ x ≠ 0 := (Finset.mem_filter.1 hx).2
    have hsub : G₂ ⊆ G₂.filter fun z => (B₁ x).eval z = 0 := by
      intro z hz
      refine Finset.mem_filter.2 ⟨hz, ?_⟩
      have hz₁ := hmem₁ z (hmem₂ z hz).1
      have hx₂ : x ∈ errs D' U (P z) z :=
        ((hB₂ z (hmem₂ z hz).1 (hmem₂ z hz).2).2 x).1 (by rw [h0, eval_zero])
      rw [herrs'] at hx₂
      exact ((hB₁ z hz₁.1 hz₁.2).2 x).2 (Finset.mem_filter.1 hx₂).1
    have := (Finset.card_le_card hsub).trans
      ((card_filter_eval_eq_zero_le hB₁x G₂).trans (hdB₁ x))
    omega
  -- so the generic number of errors on `D'` is zero
  have hr₂0 : r₂ = 0 := by
    by_contra hne
    have hcount : r₂ * G₂.card ≤ D'.card * (l * r₂) := by
      calc r₂ * G₂.card = ∑ z ∈ G₂, (errs D' U (P z) z).card := by
            rw [Finset.sum_congr rfl fun z hz => (hB₂ z (hmem₂ z hz).1 (hmem₂ z hz).2).1,
              Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ z ∈ G₂, (D'.filter fun x => (B₂ x).eval z = 0).card := by
            refine Finset.sum_congr rfl fun z hz => congr_arg Finset.card ?_
            ext x
            have := (hB₂ z (hmem₂ z hz).1 (hmem₂ z hz).2).2 x
            constructor
            · intro hx
              exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, this.2 hx⟩
            · intro hx
              exact this.1 (Finset.mem_filter.1 hx).2
        _ = ∑ x ∈ D', (G₂.filter fun z => (B₂ x).eval z = 0).card :=
            sum_card_filter_comm D' G₂ (fun x z => (B₂ x).eval z = 0)
        _ ≤ ∑ x ∈ D', l * r₂ := Finset.sum_le_sum fun x hx =>
            (card_filter_eval_eq_zero_le (hB₂ne x hx) G₂).trans (hdB₂ x)
        _ = D'.card * (l * r₂) := by rw [Finset.sum_const, smul_eq_mul]
    have hpos : 0 < r₂ := Nat.pos_of_ne_zero hne
    have : G₂.card ≤ D'.card * l := by
      have h' : r₂ * G₂.card ≤ r₂ * (D'.card * l) := by
        calc r₂ * G₂.card ≤ D'.card * (l * r₂) := hcount
          _ = r₂ * (D'.card * l) := by ring
      exact Nat.le_of_mul_le_mul_left h' hpos
    rw [mul_comm] at this
    omega
  -- every surviving word agrees with its polynomial on all of `D'`
  have hagree : ∀ z ∈ G₂, ∀ x ∈ D', (U x).eval z = (P z).eval x := by
    intro z hz x hx
    by_contra hne
    have h0 := (hB₂ z (hmem₂ z hz).1 (hmem₂ z hz).2).1
    rw [hr₂0, Finset.card_eq_zero] at h0
    have : x ∈ errs D' U (P z) z := Finset.mem_filter.2 ⟨hx, hne⟩
    rw [h0] at this
    exact Finset.notMem_empty x this
  have hG₂pos : 0 < G₂.card := by omega
  obtain ⟨z₂, hz₂⟩ := Finset.card_pos.1 hG₂pos
  refine ⟨D', Finset.filter_subset _ _, ⟨z₂, (hmem₁ z₂ (hmem₂ z₂ hz₂).1).1, ?_⟩, ?_⟩
  · intro x hx
    have hx' := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨hx'.1, fun h0 => ?_⟩
    have : x ∈ R₀ := Finset.mem_filter.2 ⟨hx'.1, not_not.2 h0⟩
    have := Finset.mem_filter.1 (hR₀sub z₂ (hmem₂ z₂ hz₂).1 this)
    exact this.2 hx'.2
  · intro j
    refine coeff_agree_of_agree D' (by omega) U hU G₂ ?_ P
      (fun z hz => hP z (hmem₁ z (hmem₂ z hz).1).1) hagree j
    rcases Nat.eq_zero_or_pos D.card with h | h
    · omega
    · have : l ≤ l * D.card := Nat.le_mul_of_pos_right l h
      omega

end Verifier.RS
