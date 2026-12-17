import Verifier.V4.Proof.Pcs.Claims

/-!
# One committed polynomial per column, from the second outcome of FRI soundness (`K3`)

When every opened height of a shard's PCS check is close (`Close`), the committed columns are,
on more than `3/4` of their domains, evaluations of polynomials of degree `≤ 2^h/2` with the
claimed values at the opening points.  Per committed column `(a, b, c)` of height `h`
(`colPoly_spec`): one base-field polynomial (`descend_K3`) of degree `≤ 2^{h−1}`, whose value
at every claimed opening point of that column is the claimed value, and which agrees with the
column on `7·T`, `|T| > 3/4·2^h`.  `honest_col`: a column committed as the honest LDE of a
matrix (`ldeMatrix_spec`, `Proof/Numeric/Lde.lean`) has as its polynomial the interpolant of the matrix's column.

All of this holds for any opening claims.
-/

namespace Verifier.V4.Pcs

open Verifier.Fri Verifier.V4.Fri Finset Polynomial Soundness.Model

/-! ## One polynomial per committed column -/

section ColPoly

variable {rounds : List RoundClaim} {C : Committed} {P : Pcs K3}

theorem mem_termsAt_getD {h k : ℕ} (hk : k < (termsAt rounds h).length) :
    (termsAt rounds h).getD k default ∈ termsAt rounds h := by
  rw [getD_eq_getElem_list hk]; exact List.getElem_mem _

/-- The base field is closed under the points of the domains. -/
theorem dom_base {h : ℕ} (hh : h ≤ 32) {y : K3} (hy : y ∈ (dom h : Finset K3)) :
    ∃ a : Fp, ι3 7 * y = ι3 a := by
  obtain ⟨m, -, rfl⟩ := exists_idx_of_mem_dom hh hy
  exact ⟨7 * ωF h ^ reverseBits m h, by rw [map_mul, map_pow]; rfl⟩

/-- **One polynomial per committed column** `(a, b, c)` of height `h`. -/
theorem colPoly_spec (hop : P.op = openingsOf rounds C) (hs : P.shift = ι3 7) (hclose : Close P)
    {h : ℕ} (hh : h ∈ P.H) (h1 : 1 ≤ h) (h32 : h ≤ 32) (a b c : ℕ) :
    ∃ G : Fp[X], G.natDegree ≤ 2 ^ (h - 1) ∧
      (∀ t ∈ termsAt rounds h, t.a = a → t.b = b → t.c = c →
        (G.map ι3).eval t.z.toK3 = t.v.toK3) ∧
      ((∃ t ∈ termsAt rounds h, t.a = a ∧ t.b = b ∧ t.c = c) →
        ∃ T ⊆ (dom h : Finset K3), 3 * 2 ^ h < 4 * T.card ∧
          ∀ y ∈ T, colFun (C.input a b) h c (ι3 7 * y) = (G.map ι3).eval (ι3 7 * y)) := by
  classical
  by_cases hex : ∃ t ∈ termsAt rounds h, t.a = a ∧ t.b = b ∧ t.c = c
  swap
  · exact ⟨0, by simp, fun t ht ha hb hc => absurd ⟨t, ht, ha, hb, hc⟩ hex, fun h' => absurd h' hex⟩
  obtain ⟨t0, ht0, ha0, hb0, hc0⟩ := hex
  obtain ⟨k0, hk0, hk0e⟩ := List.mem_iff_getElem.1 ht0
  obtain ⟨T, hTsub, hTcard, -, G, hG, huniq⟩ := hclose h hh
  rw [hop] at hG huniq
  rw [hs] at hG
  have hdeg2 : 2 ^ h / 2 = 2 ^ (h - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
    rw [pow_succ, Nat.mul_div_cancel _ two_pos, Nat.add_sub_cancel]
  have hk0' : k0 < (openingsOf rounds C).m h := hk0
  obtain ⟨hGdeg, -, hGcol⟩ := hG k0 hk0'
  have hcol0 : (openingsOf rounds C).col h k0 = colFun (C.input a b) h c := by
    simp only [openingsOf, getD_eq_getElem_list hk0, hk0e, ha0, hb0, hc0]
  -- descend to the base field
  have hTc : 2 ^ h / 2 < T.card := by omega
  obtain ⟨G', hGG', hG'deg⟩ := descend_K3 hTc hGdeg (f := colFun (C.input a b) h c)
    (fun y hy => by rw [← hcol0]; exact hGcol y hy)
    (fun y hy => by
      obtain ⟨m, hm, rfl⟩ := exists_idx_of_mem_dom h32 (hTsub hy)
      refine ⟨7 * ωF h ^ reverseBits m h, (C.input a b m).getD c 0, ?_, ?_⟩
      · rw [map_mul, map_pow]; rfl
      · rw [colFun_pt h32 _ _ hm]; rfl)
  refine ⟨G', ?_, fun t ht hta htb htc => ?_, fun _ => ⟨T, hTsub, hTcard, fun y hy => ?_⟩⟩
  · rw [← hdeg2]; exact natDegree_le_of_degree_le hG'deg
  · obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.1 ht
    have hk' : k < (openingsOf rounds C).m h := hk
    have hcolk : (openingsOf rounds C).col h k = colFun (C.input a b) h c := by
      simp only [openingsOf, getD_eq_getElem_list hk, hke, hta, htb, htc]
    have hGk := huniq k hk' k0 hk0' (hcolk.trans hcol0.symm)
    have := (hG k hk').2.1
    rw [hGk, hGG'] at this
    simpa only [openingsOf, getD_eq_getElem_list hk, hke] using this
  · rw [← hGG', ← hcol0]; exact hGcol y hy

end ColPoly

open Classical in
/-- The committed polynomial of column `(a, b, c)` of height `h` (`0` when `Close` does not
apply). -/
noncomputable def colPoly (rounds : List RoundClaim) (C : Committed) (P : Pcs K3) (h a b c : ℕ) :
    Fp[X] :=
  if hc : P.op = openingsOf rounds C ∧ P.shift = ι3 7 ∧ Close P ∧ h ∈ P.H ∧ 1 ≤ h ∧ h ≤ 32 then
    Classical.choose (colPoly_spec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 a b c)
  else 0

section ColPolyProps

variable {rounds : List RoundClaim} {C : Committed} {P : Pcs K3}

theorem colPoly_natDegree (h a b c : ℕ) : (colPoly rounds C P h a b c).natDegree ≤ 2 ^ (h - 1) := by
  unfold colPoly
  split_ifs with hc
  · exact (Classical.choose_spec
      (colPoly_spec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 a b c)).1
  · simp

theorem colPoly_eval (hop : P.op = openingsOf rounds C) (hs : P.shift = ι3 7) (hclose : Close P)
    {h : ℕ} (hh : h ∈ P.H) (h1 : 1 ≤ h) (h32 : h ≤ 32) {t : Term} (ht : t ∈ termsAt rounds h) :
    ((colPoly rounds C P h t.a t.b t.c).map ι3).eval t.z.toK3 = t.v.toK3 := by
  have hc : P.op = openingsOf rounds C ∧ P.shift = ι3 7 ∧ Close P ∧ h ∈ P.H ∧ 1 ≤ h ∧ h ≤ 32 :=
    ⟨hop, hs, hclose, hh, h1, h32⟩
  unfold colPoly
  rw [dite_eq_left hc]
  exact (Classical.choose_spec
    (colPoly_spec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 t.a t.b t.c)).2.1 t ht
    rfl rfl rfl

theorem colPoly_agree (hop : P.op = openingsOf rounds C) (hs : P.shift = ι3 7) (hclose : Close P)
    {h : ℕ} (hh : h ∈ P.H) (h1 : 1 ≤ h) (h32 : h ≤ 32) {t : Term} (ht : t ∈ termsAt rounds h) :
    ∃ T ⊆ (dom h : Finset K3), 3 * 2 ^ h < 4 * T.card ∧
      ∀ y ∈ T, colFun (C.input t.a t.b) h t.c (ι3 7 * y) =
        ((colPoly rounds C P h t.a t.b t.c).map ι3).eval (ι3 7 * y) := by
  have hc : P.op = openingsOf rounds C ∧ P.shift = ι3 7 ∧ Close P ∧ h ∈ P.H ∧ 1 ≤ h ∧ h ≤ 32 :=
    ⟨hop, hs, hclose, hh, h1, h32⟩
  unfold colPoly
  rw [dite_eq_left hc]
  exact (Classical.choose_spec
    (colPoly_spec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 t.a t.b t.c)).2.2
    ⟨t, ht, rfl, rfl, rfl⟩

end ColPolyProps

/-! ## The claimed terms -/

theorem term_mem {rounds : List RoundClaim} {a b : ℕ} (ha : a < rounds.length)
    (hb : b < (rounds.getD a default).mats.length) {mat : MatClaim}
    (hmat : (rounds.getD a default).mats.getD b default = mat) {p : EF3 × Array EF3}
    (hp : p ∈ mat.points) {c : ℕ} (hc : c < p.2.size) :
    (⟨a, b, c, mat.logSize + logBlowup, p.1, p.2.getD c EF3.zero⟩ : Term) ∈
      termsAt rounds (mat.logSize + logBlowup) := by
  simp only [termsAt, List.mem_filter, beq_self_eq_true, and_true]
  simp only [termList, roundTerms, List.mem_flatMap, List.mem_range]
  refine ⟨a, ha, b, hb, ?_⟩
  rw [hmat]
  simp only [matTerms, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨p, hp, c, hc, rfl⟩

/-! ## Honest preprocessed columns -/

/-- **A column committed honestly** (its rows are the LDE of `rows`): the committed polynomial
of the column is the interpolant of `rows`, so its values on the trace subgroup are the rows'
entries. -/
theorem honest_col {rounds : List RoundClaim} {C : Committed} {P : Pcs K3}
    (hop : P.op = openingsOf rounds C) (hs : P.shift = ι3 7) (hclose : Close P) {logN : ℕ}
    (hlog : logN < 32) (hh : logN + 1 ∈ P.H) {t : Term} (ht : t ∈ termsAt rounds (logN + 1))
    {rows : Array (Array FE)} {width : ℕ} (hc : t.c < width)
    (hrows : ∀ m < 2 ^ (logN + 1),
      C.input t.a t.b m = rowF ((ldeMatrix rows width logN).getD m #[])) :
    ∀ j < 2 ^ logN, (colPoly rounds C P (logN + 1) t.a t.b t.c).eval (ωF logN ^ j) =
      ((rows.getD j #[]).getD t.c FE.zero).toF := by
  classical
  -- the interpolants of the columns
  have hQ : ∀ c, ∃ Q : Fp[X], Q.degree < 2 ^ logN ∧ ∀ j < 2 ^ logN,
      Q.eval (ωF logN ^ j) = ((rows.getD j #[]).getD c FE.zero).toF := by
    intro c
    obtain ⟨Q, hQd, hQe⟩ := Verifier.Numeric.exists_interp (rows.map fun r => r.getD c FE.zero)
      (logN := logN) (by omega)
    exact ⟨Q, hQd, fun j hj => by rw [hQe j hj, Verifier.Numeric.ldeMatrix_column]⟩
  choose Q hQd hQe using hQ
  obtain ⟨-, hlde⟩ := Verifier.Numeric.ldeMatrix_spec rows width hlog Q (fun c _ => hQd c)
    (fun c _ j hj => hQe c j hj)
  obtain ⟨T, hTsub, hTcard, hTag⟩ := colPoly_agree hop hs hclose hh (by omega) (by omega) ht
  set G := colPoly rounds C P (logN + 1) t.a t.b t.c
  have hGdeg : (G.map ι3).degree ≤ (2 ^ logN : ℕ) := by
    refine (degree_map_le).trans ?_
    have := colPoly_natDegree (rounds := rounds) (C := C) (P := P) (logN + 1) t.a t.b t.c
    rw [Nat.add_sub_cancel] at this
    exact (degree_le_natDegree).trans (by exact_mod_cast this)
  have hQdeg : ((Q t.c).map ι3).degree ≤ (2 ^ logN : ℕ) := by
    refine (degree_map_le).trans (le_of_lt ?_)
    exact_mod_cast hQd t.c
  have hTc : 2 ^ logN < T.card := by rw [pow_succ] at hTcard; omega
  have hcol : ∀ y ∈ T, colFun (C.input t.a t.b) (logN + 1) t.c (ι3 7 * y) =
      ((Q t.c).map ι3).eval (ι3 7 * y) := by
    intro y hy
    obtain ⟨m, hm, rfl⟩ := exists_idx_of_mem_dom (by omega) (hTsub hy)
    rw [colFun_pt (by omega) _ _ hm, entryK, hrows m hm, rowF_getD, (hlde m hm).2 t.c hc, eval_map,
      ← Polynomial.eval₂_hom, map_mul, map_pow]
    rfl
  have hGQ : G.map ι3 = (Q t.c).map ι3 :=
    Openings.deep_unique seven_ne_zero_K3 hTc hGdeg hQdeg (fun y hy => hTag y hy) hcol
  have hGQ' : G = Q t.c := Polynomial.map_injective ι3 ι3_injective hGQ
  intro j hj
  rw [hGQ', hQe t.c j hj]


end Verifier.V4.Pcs
