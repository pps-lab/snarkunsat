import Verifier.V4.Proof.Iop
import Verifier.Proof.CountingLogUp

/-!
# LogUp over `K3`: bad shared pairs `(α_L, β_L)` are rare

The v4 copy of `Verifier/Proof/CountingLogUp.lean` over the cubic field: group the
occurrences by key `(bus, tuple)`; the denominator of an occurrence with key `k` is
`α_L + φ_k(β_L)` with `φ_k(β) = (b+1)β⁴ − combine_β(t)`; bus tuple widths are fixed and
`≤ 4` (`busLen`), so distinct keys have distinct
fingerprint polynomials of degree `≤ 4`.  If some key is unbalanced, then off the
`≤ 4(M−1)` roots of the fingerprint differences the cleared sum is a nonzero polynomial in
`α_L` of degree `< M`.  Hence `#bad ≤ 6 · #occurrences · |K3|` (`card_bad_logup`).
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

/-- The fingerprint of a key. -/
noncomputable def fp (k : ℕ × List Fp) (β : K3) : K3 := ((k.1 + 1 : ℕ) : K3) * β ^ 4 - combineK3 β k.2

theorem denom_eq (aL bL : K3) (o : Occ) : denom aL bL o = aL + fp o.key bL := by
  unfold denom fp Occ.key; ring

/-- `combine` of a reversed tuple, as a polynomial in `β`. -/
noncomputable def rcPoly : List Fp → K3[X]
  | [] => 0
  | e :: r => C (ι3 e) + rcPoly r * X

theorem eval_rcPoly (β : K3) (r : List Fp) :
    (rcPoly r).eval β = r.foldr (fun e acc => ι3 e + acc * β) 0 := by
  induction r with
  | nil => simp [rcPoly]
  | cons e r ih => simp [rcPoly, ih]

theorem combineK3_eq_eval (β : K3) (t : List Fp) : combineK3 β t = (rcPoly t.reverse).eval β := by
  rw [eval_rcPoly, combineK3, List.foldl_eq_foldr_reverse]

theorem coeff_rcPoly_eq_zero (r : List Fp) (n : ℕ) (hn : r.length ≤ n) : (rcPoly r).coeff n = 0 := by
  induction r generalizing n with
  | nil => simp [rcPoly]
  | cons e r ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [rcPoly, coeff_add, coeff_C, coeff_mul_X]
    rw [ite_eq_right (Nat.succ_ne_zero n), ih n (by simp at hn; omega), add_zero]

theorem rcPoly_injective (r r' : List Fp) (hl : r.length = r'.length) (h : rcPoly r = rcPoly r') :
    r = r' := by
  induction r generalizing r' with
  | nil => cases r' <;> simp_all
  | cons e r ih =>
    cases r' with
    | nil => simp at hl
    | cons e' r' =>
      simp only [rcPoly] at h
      have h0 := congrArg (fun p => p.coeff 0) h
      simp only [coeff_add, coeff_C_zero, coeff_mul_X_zero, add_zero] at h0
      have he : e = e' := ι3.injective h0
      subst he
      have h1 : rcPoly r * X = rcPoly r' * X := add_left_cancel h
      rw [ih r' (by simpa using hl) (mul_right_cancel₀ X_ne_zero h1)]

/-- The fingerprint as a polynomial in `β`. -/
noncomputable def fpPoly (k : ℕ × List Fp) : K3[X] :=
  C ((k.1 + 1 : ℕ) : K3) * X ^ 4 - rcPoly k.2.reverse

theorem eval_fpPoly (k : ℕ × List Fp) (β : K3) : (fpPoly k).eval β = fp k β := by
  simp [fpPoly, fp, combineK3_eq_eval]

theorem natDegree_fpPoly_le (k : ℕ × List Fp) (hk : KeyWF k) : (fpPoly k).natDegree ≤ 4 := by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) ?_)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  apply coeff_rcPoly_eq_zero
  rw [List.length_reverse, hk.2]
  have := busLen_le k.1
  omega

theorem natCast_K_inj (a b : ℕ) (ha : a < goldilocks) (hb : b < goldilocks)
    (h : (a : K3) = (b : K3)) : a = b := by
  rw [← map_natCast ι3 a, ← map_natCast ι3 b] at h
  have h' := ι3.injective h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

theorem fpPoly_injective (k k' : ℕ × List Fp) (hk : KeyWF k) (hk' : KeyWF k')
    (h : fpPoly k = fpPoly k') : k = k' := by
  have hc := congrArg (fun p => p.coeff 4) h
  have hz : ∀ k : ℕ × List Fp, KeyWF k → (rcPoly k.2.reverse).coeff 4 = 0 := fun k hk =>
    coeff_rcPoly_eq_zero _ _ (by rw [List.length_reverse, hk.2]; exact Verifier.busLen_le _)
  simp only [fpPoly, coeff_sub, coeff_C_mul_X_pow, hz k hk, hz k' hk', sub_zero] at hc
  have hg : (3 : ℕ) < goldilocks := by unfold goldilocks; norm_num
  have hb : k.1 = k'.1 := by
    have := natCast_K_inj _ _ (by have := hk.1; omega) (by have := hk'.1; omega) hc
    omega
  have hr : rcPoly k.2.reverse = rcPoly k'.2.reverse := by
    simp only [fpPoly, hb] at h
    exact sub_right_injective h
  have ht := rcPoly_injective _ _ (by simp [hk.2, hk'.2, hb]) hr
  exact Prod.ext hb (List.reverse_injective ht)

/-! ## Grouping the LogUp sum by key -/

theorem netCount_cons (o : Occ) (os : List Occ) (b : ℕ) (t : List Fp) :
    netCount (o :: os) b t = (if o.key = (b, t) then o.mult else 0) + netCount os b t := by
  unfold netCount Occ.key
  by_cases h : o.bus = b ∧ o.tuple = t
  · simp [h]
  · rw [List.filter_cons, ite_eq_right (by simpa using h), ite_eq_right (by simpa [Prod.ext_iff] using h),
      zero_add]

theorem sum_occs_eq (occs : List Occ) (S : Finset (ℕ × List Fp)) (hS : ∀ o ∈ occs, o.key ∈ S)
    (c : ℕ × List Fp → K3) :
    (occs.map fun o => ι3 o.mult * c o.key).sum = ∑ k ∈ S, ι3 (netCount occs k.1 k.2) * c k := by
  induction occs with
  | nil => simp [netCount]
  | cons o os ih =>
    rw [List.map_cons, List.sum_cons, ih fun o' ho' => hS o' (List.mem_cons_of_mem _ ho')]
    simp only [netCount_cons, map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    have : ∀ k : ℕ × List Fp, ι3 (if o.key = (k.1, k.2) then o.mult else 0) * c k =
        if o.key = k then ι3 o.mult * c k else 0 := fun k => by split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq, ite_eq_left (hS o List.mem_cons_self)]

/-! ## The cleared sum -/

/-- `Σ_k net_k Π_{k'≠k} (X + φ_{k'}(β))`. -/
noncomputable def Qpoly (occs : List Occ) (S : Finset (ℕ × List Fp)) (β : K3) : K3[X] :=
  ∑ k ∈ S, C (ι3 (netCount occs k.1 k.2)) * ∏ k' ∈ S.erase k, (X + C (fp k' β))

theorem natDegree_Qpoly_le (occs : List Occ) (S : Finset (ℕ × List Fp)) (β : K3) :
    (Qpoly occs S β).natDegree ≤ S.card - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun k' _ => natDegree_X_add_C (fp k' β), Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_erase_of_mem hk]

theorem eval_Qpoly (occs : List Occ) (S : Finset (ℕ × List Fp)) (β α : K3) :
    (Qpoly occs S β).eval α =
      ∑ k ∈ S, ι3 (netCount occs k.1 k.2) * ∏ k' ∈ S.erase k, (α + fp k' β) := by
  simp [Qpoly, eval_finsetSum, eval_prod]

theorem eval_Qpoly_self (occs : List Occ) (S : Finset (ℕ × List Fp)) (β : K3) (k0 : ℕ × List Fp)
    (hk0 : k0 ∈ S) :
    (Qpoly occs S β).eval (-fp k0 β) =
      ι3 (netCount occs k0.1 k0.2) * ∏ k' ∈ S.erase k0, (-fp k0 β + fp k' β) := by
  rw [eval_Qpoly, Finset.sum_eq_single_of_mem k0 hk0]
  intro k hk hne
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hk0⟩) (neg_add_cancel _),
    mul_zero]

/-- If all denominators are nonzero and the LogUp sum vanishes, so does the cleared sum. -/
theorem eval_Qpoly_eq_zero (occs : List Occ) (S : Finset (ℕ × List Fp))
    (hS : ∀ o ∈ occs, o.key ∈ S) (hS' : ∀ k ∈ S, ∃ o ∈ occs, o.key = k) (α β : K3)
    (hd : ∀ o ∈ occs, denom α β o ≠ 0)
    (hsum : (occs.map fun o => ι3 o.mult / denom α β o).sum = 0) :
    (Qpoly occs S β).eval α = 0 := by
  have hf : ∀ k ∈ S, α + fp k β ≠ 0 := by
    intro k hk
    obtain ⟨o, ho, rfl⟩ := hS' k hk
    simpa [denom_eq] using hd o ho
  have h1 : (occs.map fun o => ι3 o.mult / denom α β o) =
      occs.map fun o => ι3 o.mult * (fun k => (α + fp k β)⁻¹) o.key := by
    refine List.map_congr_left fun o _ => ?_
    rw [denom_eq, div_eq_mul_inv]
  have hsum2 : ∑ k ∈ S, ι3 (netCount occs k.1 k.2) * (α + fp k β)⁻¹ = 0 :=
    (sum_occs_eq occs S hS (fun k => (α + fp k β)⁻¹)).symm.trans
      ((congrArg List.sum h1).symm.trans hsum)
  rw [eval_Qpoly]
  calc ∑ k ∈ S, ι3 (netCount occs k.1 k.2) * ∏ k' ∈ S.erase k, (α + fp k' β)
      = ∑ k ∈ S, ι3 (netCount occs k.1 k.2) * (α + fp k β)⁻¹ * ∏ k' ∈ S, (α + fp k' β) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.mul_prod_erase S (fun k' => α + fp k' β) hk, mul_assoc,
          inv_mul_cancel_left₀ (hf k hk)]
    _ = 0 := by rw [← Finset.sum_mul, hsum2, zero_mul]

/-! ## The count -/

theorem netCount_ne_zero_mem (occs : List Occ) (b : ℕ) (t : List Fp) (h : netCount occs b t ≠ 0) :
    ∃ o ∈ occs, o.key = (b, t) := by
  by_contra hno
  apply h
  unfold netCount
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro o ho
    simp only [decide_eq_true_eq]
    intro ⟨h1, h2⟩
    exact hno ⟨o, ho, by simp [Occ.key, h1, h2]⟩

open Classical in
/-- **LogUp over `K3`**: at most `6 · #occurrences · |K3|` pairs `(α_L, β_L)` are bad. -/
theorem card_bad_logup (occs : List Occ) (hwf : ∀ o ∈ occs, o.WF) :
    (Finset.univ.filter fun x : K3 × K3 => ¬ GoodLogUp occs x.1 x.2).card ≤
      6 * occs.length * Fintype.card K3 := by
  classical
  set S : Finset (ℕ × List Fp) := (occs.map Occ.key).toFinset with hSdef
  have hS : ∀ o ∈ occs, o.key ∈ S := fun o ho => by
    rw [hSdef, List.mem_toFinset]; exact List.mem_map_of_mem ho
  have hS' : ∀ k ∈ S, ∃ o ∈ occs, o.key = k := fun k hk => by
    rw [hSdef, List.mem_toFinset, List.mem_map] at hk; exact hk
  have hSwf : ∀ k ∈ S, KeyWF k := fun k hk => by
    obtain ⟨o, ho, rfl⟩ := hS' k hk; exact hwf o ho
  have hM : S.card ≤ occs.length := (List.toFinset_card_le _).trans (by simp)
  -- the `α_L` killing some denominator
  let Den : K3 → Finset K3 := fun β => S.image fun k => -fp k β
  have hDen : ∀ α β, ¬ (∀ o ∈ occs, denom α β o ≠ 0) → α ∈ Den β := by
    intro α β h
    simp only [ne_eq, not_forall, not_not, exists_prop] at h
    obtain ⟨o, ho, h0⟩ := h
    refine Finset.mem_image.mpr ⟨o.key, hS o ho, ?_⟩
    rw [denom_eq] at h0
    exact (eq_neg_of_add_eq_zero_left h0).symm
  have hDcard : ∀ β, (Den β).card ≤ S.card := fun β => Finset.card_image_le
  rw [card_filter_prod_snd]
  by_cases h0 : NetZero occs
  · calc ∑ β, (Finset.univ.filter fun α => ¬ GoodLogUp occs (α, β).1 (α, β).2).card
        ≤ ∑ _β : K3, S.card := by
          refine Finset.sum_le_sum fun β _ => le_trans (Finset.card_le_card ?_) (hDcard β)
          intro α hα
          refine hDen α β fun hd => (Finset.mem_filter.mp hα).2 ⟨hd, fun _ => h0⟩
      _ = Fintype.card K3 * S.card := by simp
      _ ≤ 6 * occs.length * Fintype.card K3 := by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · simp only [NetZero, not_forall] at h0
    obtain ⟨b, t, hnet⟩ := h0
    set k0 : ℕ × List Fp := (b, t)
    have hk0 : k0 ∈ S := by
      obtain ⟨o, ho, hk⟩ := netCount_ne_zero_mem occs b t hnet
      rw [show k0 = o.key from hk.symm]; exact hS o ho
    let B1 : Finset K3 := (S.erase k0).biUnion fun k => (fpPoly k - fpPoly k0).roots.toFinset
    have hB1 : B1.card ≤ 4 * (S.card - 1) := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ k ∈ S.erase k0, (fpPoly k - fpPoly k0).roots.toFinset.card
          ≤ ∑ _k ∈ S.erase k0, 4 := by
            refine Finset.sum_le_sum fun k hk => (Multiset.toFinset_card_le _).trans
              ((card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_)))
            · exact natDegree_fpPoly_le k (hSwf k (Finset.mem_of_mem_erase hk))
            · exact natDegree_fpPoly_le k0 (hSwf k0 hk0)
        _ = 4 * (S.card - 1) := by simp [Finset.card_erase_of_mem hk0, mul_comm]
    -- off `B1`, the cleared sum is a nonzero polynomial
    have hQ : ∀ β, β ∉ B1 → Qpoly occs S β ≠ 0 := by
      intro β hβ hQ0
      have h := congrArg (fun p => p.eval (-fp k0 β)) hQ0
      simp only [eval_Qpoly_self occs S β k0 hk0, eval_zero, mul_eq_zero,
        Finset.prod_eq_zero_iff] at h
      rcases h with h | ⟨k, hk, hk'⟩
      · exact hnet ((map_eq_zero ι3).mp h)
      · apply hβ
        refine Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
        have hne : fpPoly k - fpPoly k0 ≠ 0 := fun h => by
          have := fpPoly_injective k k0 (hSwf k (Finset.mem_of_mem_erase hk)) (hSwf k0 hk0)
            (sub_eq_zero.mp h)
          exact (Finset.mem_erase.mp hk).1 this
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_fpPoly, eval_fpPoly]
        linear_combination hk'
    have hfib : ∀ β, (Finset.univ.filter fun α =>
        ¬ GoodLogUp occs (α, β).1 (α, β).2).card ≤
        (if β ∈ B1 then Fintype.card K3 else 0) + (S.card + (S.card - 1)) := by
      intro β
      by_cases hβ : β ∈ B1
      · rw [ite_eq_left hβ]; exact (Finset.card_le_univ _).trans (Nat.le_add_right _ _)
      · rw [ite_eq_right hβ, zero_add]
        have hsub : (Finset.univ.filter fun α =>
            ¬ GoodLogUp occs (α, β).1 (α, β).2) ⊆
            Den β ∪ (Qpoly occs S β).roots.toFinset := by
          intro α hα
          have hbad := (Finset.mem_filter.mp hα).2
          by_cases hd : ∀ o ∈ occs, denom α β o ≠ 0
          · refine Finset.mem_union_right _ ?_
            rw [Multiset.mem_toFinset, mem_roots (hQ β hβ), IsRoot]
            refine eval_Qpoly_eq_zero occs S hS hS' α β hd ?_
            by_contra hs
            exact hbad ⟨hd, fun h => absurd h hs⟩
          · exact Finset.mem_union_left _ (hDen α β hd)
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (add_le_add (hDcard β) ?_))
        exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (natDegree_Qpoly_le occs S β))
    refine (Finset.sum_le_sum fun β _ => hfib β).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul]
    have hM1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨k0, hk0⟩
    calc B1.card * Fintype.card K3 + Fintype.card K3 * (S.card + (S.card - 1))
        ≤ 4 * (S.card - 1) * Fintype.card K3 + Fintype.card K3 * (S.card + (S.card - 1)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hB1) _
      _ = Fintype.card K3 * (4 * (S.card - 1) + (S.card + (S.card - 1))) := by ring
      _ ≤ Fintype.card K3 * (6 * occs.length) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * occs.length * Fintype.card K3 := by ring

end Verifier.V4
