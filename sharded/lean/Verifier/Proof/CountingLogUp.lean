import Verifier.Proof.CountingAux

/-!
# LogUp: bad `(α_L, β_L)` pairs are rare

Group the occurrences by key `(bus, tuple)`; the denominator of an occurrence with key `k`
is `α_L + φ_k(β_L)` for the fingerprint `φ_k(β) = (b+1)β⁴ − combine_β(t)`.  Because every
bus has a fixed tuple length `≤ 4` (`busLen`, read off the AIR data), distinct keys have
distinct fingerprint polynomials `fpPoly`.

If some key `k₀` is unbalanced, then for `β` outside the `≤ 4(M−1)` roots of the
`fpPoly k − fpPoly k₀`, the cleared LogUp sum `Qpoly` is a nonzero polynomial in `α_L` of
degree `< M` (it is nonzero at `−φ_{k₀}(β)`); so, per such `β`, at most `M` values of `α_L`
make a denominator vanish and at most `M − 1` more make the sum vanish.
-/

namespace Verifier

open Polynomial Soundness.Model

/-! ## Keys and fingerprints -/

/-- The tuple width of each bus. -/
def busLen : ℕ → ℕ
  | 0 => 4
  | 1 => 3
  | _ => 1

/-- The shape every occurrence of the AIRs has. -/
def Occ.WF (o : Occ) : Prop := o.bus ≤ 2 ∧ o.tuple.length = busLen o.bus

def Occ.key (o : Occ) : ℕ × List Fp := (o.bus, o.tuple)

def KeyWF (k : ℕ × List Fp) : Prop := k.1 ≤ 2 ∧ k.2.length = busLen k.1

theorem busLen_le (b : ℕ) : busLen b ≤ 4 := by
  unfold busLen; split <;> omega

/-- The fingerprint of a key. -/
def fp (k : ℕ × List Fp) (β : K) : K := ((k.1 + 1 : ℕ) : K) * β ^ 4 - combineK β k.2

theorem denom_eq (ch : ChallengesK) (o : Occ) : denom ch o = ch.alphaL + fp o.key ch.betaL := by
  unfold denom fp Occ.key; ring

/-- `combine` of a reversed tuple, as a polynomial in `β`. -/
noncomputable def rcPoly : List Fp → K[X]
  | [] => 0
  | e :: r => C (ι e) + rcPoly r * X

theorem eval_rcPoly (β : K) (r : List Fp) :
    (rcPoly r).eval β = r.foldr (fun e acc => ι e + acc * β) 0 := by
  induction r with
  | nil => simp [rcPoly]
  | cons e r ih => simp [rcPoly, ih]

theorem combineK_eq_eval (β : K) (t : List Fp) : combineK β t = (rcPoly t.reverse).eval β := by
  rw [eval_rcPoly, combineK, List.foldl_eq_foldr_reverse]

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
      have he : e = e' := ι.injective h0
      subst he
      have h1 : rcPoly r * X = rcPoly r' * X := add_left_cancel h
      rw [ih r' (by simpa using hl) (mul_right_cancel₀ X_ne_zero h1)]

/-- The fingerprint as a polynomial in `β`. -/
noncomputable def fpPoly (k : ℕ × List Fp) : K[X] :=
  C ((k.1 + 1 : ℕ) : K) * X ^ 4 - rcPoly k.2.reverse

theorem eval_fpPoly (k : ℕ × List Fp) (β : K) : (fpPoly k).eval β = fp k β := by
  simp [fpPoly, fp, combineK_eq_eval]

theorem natDegree_fpPoly_le (k : ℕ × List Fp) (hk : KeyWF k) : (fpPoly k).natDegree ≤ 4 := by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) ?_)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  apply coeff_rcPoly_eq_zero
  rw [List.length_reverse, hk.2]
  have := busLen_le k.1
  omega

theorem natCast_K_inj (a b : ℕ) (ha : a < goldilocks) (hb : b < goldilocks)
    (h : (a : K) = (b : K)) : a = b := by
  rw [← map_natCast ι a, ← map_natCast ι b] at h
  have h' := ι.injective h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

theorem fpPoly_injective (k k' : ℕ × List Fp) (hk : KeyWF k) (hk' : KeyWF k')
    (h : fpPoly k = fpPoly k') : k = k' := by
  have hc := congrArg (fun p => p.coeff 4) h
  have hz : ∀ k : ℕ × List Fp, KeyWF k → (rcPoly k.2.reverse).coeff 4 = 0 := fun k hk =>
    coeff_rcPoly_eq_zero _ _ (by rw [List.length_reverse, hk.2]; exact busLen_le _)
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
    (c : ℕ × List Fp → K) :
    (occs.map fun o => ι o.mult * c o.key).sum = ∑ k ∈ S, ι (netCount occs k.1 k.2) * c k := by
  induction occs with
  | nil => simp [netCount]
  | cons o os ih =>
    rw [List.map_cons, List.sum_cons, ih fun o' ho' => hS o' (List.mem_cons_of_mem _ ho')]
    simp only [netCount_cons, map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    have : ∀ k : ℕ × List Fp, ι (if o.key = (k.1, k.2) then o.mult else 0) * c k =
        if o.key = k then ι o.mult * c k else 0 := fun k => by split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq, ite_eq_left (hS o List.mem_cons_self)]

/-! ## The cleared sum -/

/-- `Σ_k net_k Π_{k'≠k} (X + φ_{k'}(β))`. -/
noncomputable def Qpoly (occs : List Occ) (S : Finset (ℕ × List Fp)) (β : K) : K[X] :=
  ∑ k ∈ S, C (ι (netCount occs k.1 k.2)) * ∏ k' ∈ S.erase k, (X + C (fp k' β))

theorem natDegree_Qpoly_le (occs : List Occ) (S : Finset (ℕ × List Fp)) (β : K) :
    (Qpoly occs S β).natDegree ≤ S.card - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun k' _ => natDegree_X_add_C (fp k' β), Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_erase_of_mem hk]

theorem eval_Qpoly (occs : List Occ) (S : Finset (ℕ × List Fp)) (β α : K) :
    (Qpoly occs S β).eval α =
      ∑ k ∈ S, ι (netCount occs k.1 k.2) * ∏ k' ∈ S.erase k, (α + fp k' β) := by
  simp [Qpoly, eval_finsetSum, eval_prod]

theorem eval_Qpoly_self (occs : List Occ) (S : Finset (ℕ × List Fp)) (β : K) (k0 : ℕ × List Fp)
    (hk0 : k0 ∈ S) :
    (Qpoly occs S β).eval (-fp k0 β) =
      ι (netCount occs k0.1 k0.2) * ∏ k' ∈ S.erase k0, (-fp k0 β + fp k' β) := by
  rw [eval_Qpoly, Finset.sum_eq_single_of_mem k0 hk0]
  intro k hk hne
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hk0⟩) (neg_add_cancel _),
    mul_zero]

/-- If all denominators are nonzero and the LogUp sum vanishes, so does the cleared sum. -/
theorem eval_Qpoly_eq_zero (occs : List Occ) (S : Finset (ℕ × List Fp))
    (hS : ∀ o ∈ occs, o.key ∈ S) (hS' : ∀ k ∈ S, ∃ o ∈ occs, o.key = k) (α β : K)
    (hd : ∀ o ∈ occs, denom ⟨α, β, 0, 0⟩ o ≠ 0)
    (hsum : (occs.map fun o => ι o.mult / denom ⟨α, β, 0, 0⟩ o).sum = 0) :
    (Qpoly occs S β).eval α = 0 := by
  have hf : ∀ k ∈ S, α + fp k β ≠ 0 := by
    intro k hk
    obtain ⟨o, ho, rfl⟩ := hS' k hk
    simpa [denom_eq] using hd o ho
  have h1 : (occs.map fun o => ι o.mult / denom ⟨α, β, 0, 0⟩ o) =
      occs.map fun o => ι o.mult * (fun k => (α + fp k β)⁻¹) o.key := by
    refine List.map_congr_left fun o _ => ?_
    rw [denom_eq, div_eq_mul_inv]
  have hsum2 : ∑ k ∈ S, ι (netCount occs k.1 k.2) * (α + fp k β)⁻¹ = 0 :=
    (sum_occs_eq occs S hS (fun k => (α + fp k β)⁻¹)).symm.trans
      ((congrArg List.sum h1).symm.trans hsum)
  rw [eval_Qpoly]
  calc ∑ k ∈ S, ι (netCount occs k.1 k.2) * ∏ k' ∈ S.erase k, (α + fp k' β)
      = ∑ k ∈ S, ι (netCount occs k.1 k.2) * (α + fp k β)⁻¹ * ∏ k' ∈ S, (α + fp k' β) := by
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

theorem card_bad_logup [Fintype K] (occs : List Occ) (hwf : ∀ o ∈ occs, o.WF)
    {_ : DecidablePred fun x : K × K => ¬ GoodLogUp occs ⟨x.1, x.2, 0, 0⟩} :
    (Finset.univ.filter fun x : K × K => ¬ GoodLogUp occs ⟨x.1, x.2, 0, 0⟩).card ≤
      6 * occs.length * Fintype.card K := by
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
  let Den : K → Finset K := fun β => S.image fun k => -fp k β
  have hDen : ∀ α β, ¬ (∀ o ∈ occs, denom ⟨α, β, 0, 0⟩ o ≠ 0) → α ∈ Den β := by
    intro α β h
    simp only [ne_eq, not_forall, not_not, exists_prop] at h
    obtain ⟨o, ho, h0⟩ := h
    refine Finset.mem_image.mpr ⟨o.key, hS o ho, ?_⟩
    rw [denom_eq] at h0
    exact (eq_neg_of_add_eq_zero_left h0).symm
  have hDcard : ∀ β, (Den β).card ≤ S.card := fun β => Finset.card_image_le
  rw [card_filter_prod_snd]
  by_cases h0 : NetZero occs
  · calc ∑ β, (Finset.univ.filter fun α => ¬ GoodLogUp occs ⟨(α, β).1, (α, β).2, 0, 0⟩).card
        ≤ ∑ _β : K, S.card := by
          refine Finset.sum_le_sum fun β _ => le_trans (Finset.card_le_card ?_) (hDcard β)
          intro α hα
          refine hDen α β fun hd => (Finset.mem_filter.mp hα).2 ⟨hd, fun _ => h0⟩
      _ = Fintype.card K * S.card := by simp
      _ ≤ 6 * occs.length * Fintype.card K := by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · simp only [NetZero, not_forall] at h0
    obtain ⟨b, t, hnet⟩ := h0
    set k0 : ℕ × List Fp := (b, t)
    have hk0 : k0 ∈ S := by
      obtain ⟨o, ho, hk⟩ := netCount_ne_zero_mem occs b t hnet
      rw [show k0 = o.key from hk.symm]; exact hS o ho
    let B1 : Finset K := (S.erase k0).biUnion fun k => (fpPoly k - fpPoly k0).roots.toFinset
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
      · exact hnet ((map_eq_zero ι).mp h)
      · apply hβ
        refine Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
        have hne : fpPoly k - fpPoly k0 ≠ 0 := fun h => by
          have := fpPoly_injective k k0 (hSwf k (Finset.mem_of_mem_erase hk)) (hSwf k0 hk0)
            (sub_eq_zero.mp h)
          exact (Finset.mem_erase.mp hk).1 this
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_fpPoly, eval_fpPoly]
        linear_combination hk'
    have hfib : ∀ β, (Finset.univ.filter fun α =>
        ¬ GoodLogUp occs ⟨(α, β).1, (α, β).2, 0, 0⟩).card ≤
        (if β ∈ B1 then Fintype.card K else 0) + (S.card + (S.card - 1)) := by
      intro β
      by_cases hβ : β ∈ B1
      · rw [ite_eq_left hβ]; exact (Finset.card_le_univ _).trans (Nat.le_add_right _ _)
      · rw [ite_eq_right hβ, zero_add]
        have hsub : (Finset.univ.filter fun α =>
            ¬ GoodLogUp occs ⟨(α, β).1, (α, β).2, 0, 0⟩) ⊆
            Den β ∪ (Qpoly occs S β).roots.toFinset := by
          intro α hα
          have hbad := (Finset.mem_filter.mp hα).2
          by_cases hd : ∀ o ∈ occs, denom ⟨α, β, 0, 0⟩ o ≠ 0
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
    calc B1.card * Fintype.card K + Fintype.card K * (S.card + (S.card - 1))
        ≤ 4 * (S.card - 1) * Fintype.card K + Fintype.card K * (S.card + (S.card - 1)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hB1) _
      _ = Fintype.card K * (4 * (S.card - 1) + (S.card + (S.card - 1))) := by ring
      _ ≤ Fintype.card K * (6 * occs.length) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * occs.length * Fintype.card K := by ring

/-! ## The AIR occurrences are well formed -/

theorem lookups_tupleWidth (i : ℕ) (hi : i < 5) :
    ∀ l ∈ (airs.getD i default).lookups, ∀ t ∈ l.tuples, l.bus ≤ 2 ∧ t.length = busLen l.bus := by
  interval_cases i <;> decide

theorem allOccs_wf (db : ℕ → ℕ) (main pre : ℕ → ℕ → ℕ → Fp) (idStart idEnd : ℕ) :
    ∀ o ∈ allOccs db main pre idStart idEnd, o.WF := by
  intro o ho
  simp only [allOccs, tableOccs, rowOccs, List.mem_flatMap, List.mem_range, List.mem_map] at ho
  obtain ⟨i, hi, j, hj, l, hl, ⟨t, mu⟩, htm, rfl⟩ := ho
  have := lookups_tupleWidth i hi l hl t (List.of_mem_zip htm).1
  simpa [Occ.WF] using this

end Verifier
