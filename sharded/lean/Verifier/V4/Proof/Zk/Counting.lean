import Verifier.V4.Proof.Zk.Rowwise
import Verifier.V4.Proof.Zk.Budget

/-!
# Bad challenges of the sharded ZK verifier, round by round

The ZK copy of `V4/Proof/Counting.lean` (and the parts of `CountingLogUp.lean` that read the
bus widths), each count for **arbitrary** data committed before the round:

* `card_bad_logup_zk`, `card_bad_logup_round_zk` — the LogUp pair over the ZK buses
  (`zkBusLen`: four buses, widths `1, 4, 4, 1`): at most `logupNumerator n S · |K3|` pairs;
* `card_bad_shared_round_zkAirs` — the shared triple `(α_L, β_L, γ)` of the ZK verifier
  (`SharedRoundGoodZk`): at most `(logupNumerator n S + 1)·|K3|²` triples (the non-ZK-airs
  `card_bad_shared_round_zk'` of `MaskRound.lean`, instantiated at the ZK AIRs);
* `card_bad_alpha_round_zk` — a ZK shard's `α`: at most `alphaNumeratorZk S = Σ_i
  #zkConstraints_i` values;
* `card_bad_zeta_round_zk` — a ZK shard's `ζ`, for committed polynomials of degree
  `≤ 2^{D i}` with `D i ≤ db i + 1` (the extended height; `db` the row shape's trace height):
  at most `zetaNumeratorZk S = Σ_i 4·2^{db_i + 1}` values, from the degree bound
  `natDegree_idPolyZk_le` (`degMulZk ≤ 3`, four chunks), not from `logChunks`;
* `round_margin_zk` — for a run passing `ZkShardedRun.Checks`, every numerator `e` has
  `e · 2^134 < |K3|` (shared: `(6N + 1)`, `N ≤ 2^55` by `zkLogupSizeOK`; `α`: `≤ 200`;
  `ζ`: `≤ 20·2^32`), via `Zk/Budget.lean`;
* `ZkShardedRun.good_iff_rounds_zk`, `goodAlphaZk_iff_round`, `goodZetaZk_iff_round`.
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Polynomial Soundness.Model Verifier Verifier.V4 Finset

/-! ## The numerators -/

/-- The number of ZK constraints of a shard. -/
def alphaNumeratorZk (S : ShardShape) : ℕ :=
  ∑ i ∈ range S.airs.length, (zkConstraints (S.air i)).length

/-- Four times the total **extended** height of a ZK shard (`S.db` the trace heights). -/
def zetaNumeratorZk (S : ShardShape) : ℕ :=
  ∑ i ∈ range S.airs.length, 4 * 2 ^ (S.db i + 1)

/-! ## LogUp over the ZK buses -/

/-- A key of the ZK lookup multiset: bus `≤ 3`, tuple of the bus's width. -/
def KeyWFZk (k : ℕ × List Fp) : Prop := k.1 ≤ 3 ∧ k.2.length = zkBusLen k.1

theorem natDegree_fpPoly_le_zk (k : ℕ × List Fp) (hk : KeyWFZk k) : (fpPoly k).natDegree ≤ 4 := by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) ?_)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  apply coeff_rcPoly_eq_zero
  rw [List.length_reverse, hk.2]
  have := zkBusLen_le k.1
  omega

theorem fpPoly_injective_zk (k k' : ℕ × List Fp) (hk : KeyWFZk k) (hk' : KeyWFZk k')
    (h : fpPoly k = fpPoly k') : k = k' := by
  have hc := congrArg (fun p => p.coeff 4) h
  have hz : ∀ k : ℕ × List Fp, KeyWFZk k → (rcPoly k.2.reverse).coeff 4 = 0 := fun k hk =>
    coeff_rcPoly_eq_zero _ _ (by rw [List.length_reverse, hk.2]; exact zkBusLen_le _)
  simp only [fpPoly, coeff_sub, coeff_C_mul_X_pow, hz k hk, hz k' hk', sub_zero] at hc
  have hg : (4 : ℕ) < goldilocks := by unfold goldilocks; norm_num
  have hb : k.1 = k'.1 := by
    have := natCast_K_inj _ _ (by have := hk.1; omega) (by have := hk'.1; omega) hc
    omega
  have hr : rcPoly k.2.reverse = rcPoly k'.2.reverse := by
    simp only [fpPoly, hb] at h
    exact sub_right_injective h
  have ht := rcPoly_injective _ _ (by simp [hk.2, hk'.2, hb]) hr
  exact Prod.ext hb (List.reverse_injective ht)

open Classical in
/-- **LogUp over `K3`, ZK buses**: at most `6 · #occurrences · |K3|` pairs `(α_L, β_L)` are
bad (`card_bad_logup` with the ZK bus widths). -/
theorem card_bad_logup_zk (occs : List Occ)
    (hwf : ∀ o ∈ occs, o.bus ≤ 3 ∧ o.tuple.length = zkBusLen o.bus) :
    (Finset.univ.filter fun x : K3 × K3 => ¬ GoodLogUp occs x.1 x.2).card ≤
      6 * occs.length * Fintype.card K3 := by
  classical
  set S : Finset (ℕ × List Fp) := (occs.map Occ.key).toFinset with hSdef
  have hS : ∀ o ∈ occs, o.key ∈ S := fun o ho => by
    rw [hSdef, List.mem_toFinset]; exact List.mem_map_of_mem ho
  have hS' : ∀ k ∈ S, ∃ o ∈ occs, o.key = k := fun k hk => by
    rw [hSdef, List.mem_toFinset, List.mem_map] at hk; exact hk
  have hSwf : ∀ k ∈ S, KeyWFZk k := fun k hk => by
    obtain ⟨o, ho, rfl⟩ := hS' k hk; exact hwf o ho
  have hM : S.card ≤ occs.length := (List.toFinset_card_le _).trans (by simp)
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
            · exact natDegree_fpPoly_le_zk k (hSwf k (Finset.mem_of_mem_erase hk))
            · exact natDegree_fpPoly_le_zk k0 (hSwf k0 hk0)
        _ = 4 * (S.card - 1) := by simp [Finset.card_erase_of_mem hk0, mul_comm]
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
          have := fpPoly_injective_zk k k0 (hSwf k (Finset.mem_of_mem_erase hk)) (hSwf k0 hk0)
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

theorem jointOccs_wf_zk (n : ℕ) (S : ℕ → ShardShape) (O : ℕ → Oracles)
    (hairs : ∀ k < n, ∃ w, (S k).airs = zkShardAirs w) :
    ∀ o ∈ jointOccs n S O, o.bus ≤ 3 ∧ o.tuple.length = zkBusLen o.bus := by
  intro o ho
  simp only [jointOccs, shardOccs, shardOccsOf, tableOccs, rowOccs, List.mem_flatMap,
    List.mem_range, List.mem_map] at ho
  obtain ⟨k, hk, i, hi, j, hj, l, hl, ⟨t, mu⟩, htm, rfl⟩ := ho
  obtain ⟨w, hw⟩ := hairs k hk
  have hi' : i < (zkShardAirs w).length := hw ▸ hi
  have hl' : l ∈ ((zkShardAirs w).getD i default).lookups := by
    simpa [ShardShape.air, hw] using hl
  have := iop_tupleWidth hi' l hl' t (List.of_mem_zip htm).1
  simpa using this

open Classical in
/-- **The shared LogUp pair, ZK AIRs.**  For any ZK shapes and main/preprocessed polynomials
of all `n` shards, at most `logupNumerator n S · |K3|` pairs `(α_L, β_L)` are bad. -/
theorem card_bad_logup_round_zk (n : ℕ) (S : ℕ → ShardShape) (main pre : ℕ → ℕ → ℕ → Fp[X])
    (hairs : ∀ k < n, ∃ w, (S k).airs = zkShardAirs w) :
    (univ.filter fun x : K3 × K3 => ¬ LogUpRoundGood n S main pre x.1 x.2).card ≤
      logupNumerator n S * Fintype.card K3 := by
  have h := card_bad_logup_zk _ (jointOccs_wf_zk n S
    (fun k => ⟨main k, pre k, fun _ _ => 0, fun _ _ _ => 0⟩) hairs)
  rw [jointOccs_length] at h
  exact h

open Classical in
/-- **The shared round of the ZK verifier `(α_L, β_L, γ)`, ZK AIRs.**  For any ZK shapes and
main/preprocessed polynomials of all `n` shards, at most `(logupNumerator n S + 1)·|K3|²`
triples are bad for `SharedRoundGoodZk`: the LogUp pair is bad, or `γ` is bad for the LogUp
sum against the mask sum (`card_bad_shared_round3`). -/
theorem card_bad_shared_round_zkAirs (n : ℕ) (S : ℕ → ShardShape) (main pre : ℕ → ℕ → ℕ → Fp[X])
    (hairs : ∀ k < n, ∃ w, (S k).airs = zkShardAirs w) :
    (univ.filter fun x : K3 × K3 × K3 =>
      ¬ SharedRoundGoodZk n S main pre x.1 x.2.1 x.2.2).card ≤
      (logupNumerator n S + 1) * Fintype.card K3 ^ 2 := by
  have h := card_bad_shared_round3 (fun y : K3 × K3 => ¬ LogUpRoundGood n S main pre y.1 y.2)
    (card_bad_logup_round_zk n S main pre hairs)
    (fun y => logupSum (jointOccs n S fun k => ⟨main k, pre k, fun _ _ => 0,
      fun _ _ _ => 0⟩) y.1 y.2) (maskSum n S main)
  refine (card_le_card fun x hx => ?_).trans (h.trans (le_of_eq (by ring)))
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  unfold SharedRoundGoodZk at hx
  rw [not_and_or, not_gammaRoundGood_iff] at hx
  exact hx

/-! ## A ZK shard's `α` -/

/-- The ZK constraint values on row `j` of instance `i`, given the data of the `α` round. -/
noncomputable def alphaRowsZk (S : ShardShape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3)
    (aL bL γ : K3) (i j : ℕ) : List K3 :=
  rowValuesZk ⟨main, pre, perm, fun _ _ _ => 0⟩ S τ ⟨aL, bL, γ, 0, 0⟩ i j

theorem alphaRoundGoodZk_iff (S : ShardShape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3)
    (aL bL γ a : K3) :
    AlphaRoundGoodZk S main pre perm τ aL bL γ a ↔
      ∀ i < S.airs.length, (∀ j < 2 ^ S.db i,
        hornerFold a (alphaRowsZk S main pre perm τ aL bL γ i j) = 0) →
        ∀ j < 2 ^ S.db i, ∀ v ∈ alphaRowsZk S main pre perm τ aL bL γ i j, v = 0 := by
  unfold AlphaRoundGoodZk GoodAlphaZk alphaRowsZk rowValuesZk
  simp only [polyAssignZk_round ⟨main, pre, perm, fun _ _ _ => 0⟩ S τ ⟨aL, bL, γ, a, 0⟩]

open Classical in
/-- A row of instance `i` with a nonzero ZK constraint value, if there is one. -/
noncomputable def badRowZk (S : ShardShape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3)
    (aL bL γ : K3) (i : ℕ) : ℕ :=
  if h : ∃ j < 2 ^ S.db i, ¬ ∀ v ∈ alphaRowsZk S main pre perm τ aL bL γ i j, v = 0 then
    h.choose else 0

open Classical in
/-- **A ZK shard's constraint batching.**  For any shared triple and any data of the shard
committed before `α`, at most `alphaNumeratorZk S` values of `α` are bad. -/
theorem card_bad_alpha_round_zk (S : ShardShape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3)
    (aL bL γ : K3) :
    (univ.filter fun a : K3 => ¬ AlphaRoundGoodZk S main pre perm τ aL bL γ a).card ≤
      alphaNumeratorZk S := by
  classical
  set rv := alphaRowsZk S main pre perm τ aL bL γ with hrv
  set br := badRowZk S main pre perm τ aL bL γ with hbr
  have h := card_filter_le_of_exists S.airs.length (fun _ => 1)
    (fun i => (zkConstraints (S.air i)).length)
    (fun i _ a => hornerFold a (rv i (br i)) = 0 ∧ ¬ ∀ v ∈ rv i (br i), v = 0)
    (fun i _ j _ => ?_) (fun a => ¬ AlphaRoundGoodZk S main pre perm τ aL bL γ a) (fun a ha => ?_)
  · simpa [alphaNumeratorZk] using h
  · have := card_bad_fold_le (rv i (br i))
    simpa [hrv, alphaRowsZk, rowValuesZk] using this
  · rw [alphaRoundGoodZk_iff] at ha
    simp only [not_forall, exists_prop] at ha
    obtain ⟨i, hi, hall, j, hj, hv⟩ := ha
    have hex : ∃ j < 2 ^ S.db i, ¬ ∀ v ∈ rv i j, v = 0 :=
      ⟨j, hj, fun h => by obtain ⟨v, hv1, hv2⟩ := hv; exact hv2 (h v hv1)⟩
    have hb : br i = hex.choose := dite_eq_left hex
    refine ⟨i, hi, 0, Nat.one_pos, ?_, ?_⟩
    · rw [hb]; exact hall _ hex.choose_spec.1
    · rw [hb]; exact hex.choose_spec.2

/-! ## A ZK shard's `ζ` -/

section
variable (O : Oracles) (S : ShardShape) {w : Bool} (hairs : S.airs = zkShardAirs w) (i : ℕ)
  (hi : i < S.airs.length)
include hairs hi

/-- The folded ZK numerator: `degMulZk ≤ 3` at committed degree `≤ 2^{db+1}`. -/
theorem natDegree_numPolyZk_le (τ : ℕ → K3) (ch : ChallengesK3Zk)
    (hmain : ∀ c, (O.main i c).natDegree ≤ 2 ^ (S.db i + 1))
    (hpre : ∀ c, (O.pre i c).natDegree ≤ 2 ^ (S.db i + 1))
    (hperm : ∀ k, (O.perm i k).natDegree ≤ 2 ^ (S.db i + 1)) :
    (numPolyZk O S τ ch i).natDegree ≤ 3 * 2 ^ (S.db i + 1) := by
  unfold numPolyZk
  refine natDegree_hornerFold_le _ _ _ fun p hp => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  have hi' : i < (zkShardAirs w).length := hairs ▸ hi
  have h3 := iop_degMulZk hi' e (by simpa [ShardShape.air, hairs] using he)
  have hd : 2 ^ S.db i ≤ 2 ^ (S.db i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Expr.natDegree_eval_le_zk _ _
    (natDegree_polyAssignZk_le O S τ ch i _ hd hmain hpre hperm) e).trans
    (Nat.mul_le_mul_right _ h3)

/-- **The ZK identity polynomial has degree `≤ 4·2^{db+1}`** (in fact `≤ 6·2^{db}`): numerator
`≤ 3·2^{db+1}`, `Z_H·Q ≤ 2^{db} + 5·2^{db}` with four chunks of degree `≤ 2^{db+1}`. -/
theorem natDegree_idPolyZk_le (τ : ℕ → K3) (ch : ChallengesK3Zk)
    (hmain : ∀ c, (O.main i c).natDegree ≤ 2 ^ (S.db i + 1))
    (hpre : ∀ c, (O.pre i c).natDegree ≤ 2 ^ (S.db i + 1))
    (hperm : ∀ k, (O.perm i k).natDegree ≤ 2 ^ (S.db i + 1))
    (hquot : ∀ c k, (O.quot i c k).natDegree ≤ 2 ^ (S.db i + 1)) :
    (idPolyZk O S τ ch i).natDegree ≤ 4 * 2 ^ (S.db i + 1) := by
  have hp : 2 ^ (S.db i + 1) = 2 * 2 ^ S.db i := by rw [pow_succ]; ring
  unfold idPolyZk
  refine (natDegree_sub_le _ _).trans
    (max_le ((natDegree_numPolyZk_le O S hairs i hi τ ch hmain hpre hperm).trans
      (Nat.mul_le_mul_right _ (by norm_num))) ?_)
  refine natDegree_mul_le.trans ?_
  have h1 : (X ^ 2 ^ S.db i - 1 : K3[X]).natDegree ≤ 2 ^ S.db i :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have h2 : (quotPolyZk O S i).natDegree ≤ 5 * 2 ^ S.db i := by
    unfold quotPolyZk
    exact natDegree_sum_zpPoly3_mul_le_four (S.db i) (quotColK3 O i) fun c _ =>
      natDegree_ext3_le (fun k => O.quot i c k) _ fun k => hp ▸ hquot c k
  omega

end

theorem idPolyZk_zeta (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (aL bL γ a z : K3) (i : ℕ) :
    idPolyZk O S τ ⟨aL, bL, γ, a, z⟩ i = idPolyZk O S τ ⟨aL, bL, γ, a, 0⟩ i := by
  have h : polyAssignZk O S τ ⟨aL, bL, γ, a, z⟩ i = polyAssignZk O S τ ⟨aL, bL, γ, a, 0⟩ i := by
    funext v
    cases v <;> rfl
  unfold idPolyZk numPolyZk
  rw [h]

open Classical in
/-- **A ZK shard's out-of-domain point.**  For any data of the shard committed before `ζ`
whose polynomials have degree `≤ 2^{D i}` with `D i ≤ db i + 1` (`LowDegree`; `db` the row
shape's trace heights, so `D` may be the extended `degree_bits`), at most `zetaNumeratorZk S`
values of `ζ` are bad. -/
theorem card_bad_zeta_round_zk (S : ShardShape) {w : Bool} (hairs : S.airs = zkShardAirs w)
    (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3) (quot : ℕ → ℕ → ℕ → Fp[X]) (aL bL γ a : K3)
    (D : ℕ → ℕ) (hD : ∀ i < S.airs.length, D i ≤ S.db i + 1)
    (hdeg : LowDegree S.airs.length D ⟨main, pre, perm, quot⟩) :
    (univ.filter fun z : K3 => ¬ ZetaRoundGoodZk S main pre perm τ quot aL bL γ a z).card ≤
      zetaNumeratorZk S := by
  classical
  let I : ℕ → K3[X] := fun i => idPolyZk ⟨main, pre, perm, quot⟩ S τ ⟨aL, bL, γ, a, 0⟩ i
  have hle : ∀ i < S.airs.length, ∀ d, d ≤ 2 ^ D i → d ≤ 2 ^ (S.db i + 1) := fun i hi d hd =>
    hd.trans (Nat.pow_le_pow_right (by norm_num) (hD i hi))
  have h := card_filter_le_of_exists S.airs.length (fun _ => 1) (fun i => 4 * 2 ^ (S.db i + 1))
    (fun i _ z => (I i).eval z = 0 ∧ I i ≠ 0) (fun i hi _ _ => ?_)
    (fun z => ¬ ZetaRoundGoodZk S main pre perm τ quot aL bL γ a z) (fun z hz => ?_)
  · simpa [zetaNumeratorZk] using h
  · by_cases h0 : I i = 0
    · simp [h0]
    · refine (card_filter_le_natDegree (I i) h0 _ fun z hz => hz.1).trans ?_
      exact natDegree_idPolyZk_le _ S hairs i hi _ _
        (fun c => hle i hi _ (hdeg.main i hi c)) (fun c => hle i hi _ (hdeg.pre i hi c))
        (fun k => hle i hi _ (hdeg.perm i hi k)) (fun c k => hle i hi _ (hdeg.quot i hi c k))
  · simp only [ZetaRoundGoodZk, GoodZetaZk, not_forall, exists_prop] at hz
    obtain ⟨i, hi, h0, hne⟩ := hz
    refine ⟨i, hi, 0, Nat.one_pos, ?_, ?_⟩
    · show (idPolyZk _ S τ ⟨aL, bL, γ, a, 0⟩ i).eval z = 0
      rw [← idPolyZk_zeta _ S τ aL bL γ a z]; exact h0
    · show idPolyZk _ S τ ⟨aL, bL, γ, a, 0⟩ i ≠ 0
      rw [← idPolyZk_zeta _ S τ aL bL γ a z]; exact hne

/-- The extended `degree_bits` of a ZK shard are at most its trace heights plus one: the `D` of
`card_bad_zeta_round_zk` for the canonical decodings at the extended heights. -/
theorem ZkShard.db_le_tdb_add_one (sh : ZkShard) (i : ℕ) : sh.db i ≤ sh.rowShape.db i + 1 := by
  show sh.db i ≤ sh.db i - 1 + 1
  omega

/-! ## The round predicates are the conditions of `ZkShardedRun.Good` -/

theorem goodZetaZk_iff_round (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3Zk) :
    GoodZetaZk O S τ ch ↔
      ZetaRoundGoodZk S O.main O.pre O.perm τ O.quot ch.alphaL ch.betaL ch.gamma ch.alpha
        ch.zeta := Iff.rfl

/-- **`ZkShardedRun.Good` is the conjunction of the round predicates**, each applied to the
data committed before its challenge. -/
theorem ZkShardedRun.good_iff_rounds_zk (r : ZkShardedRun) (O : ℕ → Oracles) :
    r.Good O ↔
      SharedRoundGoodZk r.shards.length (fun k => (r.shard k).rowShape) (fun k => (O k).main)
        (fun k => (O k).pre) r.shared.alphaL.toK3 r.shared.betaL.toK3 r.shared.gamma.toK3 ∧
      (∀ k < r.shards.length, AlphaRoundGoodZk (r.shard k).rowShape (O k).main (O k).pre
        (O k).perm (r.shard k).terminalK3 (r.ch k).shared.alphaL.toK3
        (r.ch k).shared.betaL.toK3 (r.ch k).shared.gamma.toK3 (r.ch k).alpha.toK3) ∧
      (∀ k < r.shards.length, ZetaRoundGoodZk (r.shard k).rowShape (O k).main (O k).pre
        (O k).perm (r.shard k).terminalK3 (O k).quot (r.ch k).shared.alphaL.toK3
        (r.ch k).shared.betaL.toK3 (r.ch k).shared.gamma.toK3 (r.ch k).alpha.toK3
        (r.ch k).zeta.toK3) :=
  ⟨fun h => ⟨h.shared, h.alpha, h.zeta⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-! ## The margin: every round's error is below `2^-134` -/

theorem zkLookupRows_eq_sum (airs : List Air) (db : Array ℕ) :
    zkLookupRows airs db =
      ∑ i ∈ range airs.length, (airs.getD i default).occsPerRow * 2 ^ (db.getD i 0 - 1) := by
  unfold zkLookupRows
  rw [foldl_add_eq_sum (fun i => (airs.getD i default).occsPerRow * 2 ^ (db.getD i 0 - 1)),
    zero_add, Bridge.list_sum_range]

theorem zkLogupSize_sum (shards : List ZkShard) :
    (shards.map fun sh => (sh.spec, sh.proof)).foldl
        (fun acc (x : ZkShardSpec × ZkBatchProof) => acc + zkLookupRows x.1.zkAirs x.2.degreeBits) 0 =
      ∑ k ∈ range shards.length,
        zkLookupRows (shards.getD k default).spec.zkAirs
          (shards.getD k default).proof.degreeBits := by
  rw [List.foldl_map]
  rw [foldl_add_eq_sum (fun sh : ZkShard => zkLookupRows sh.spec.zkAirs sh.proof.degreeBits),
    zero_add]
  rw [← Bridge.list_sum_range]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
    rfl

/-- A ZK shard's lookup occurrences, counted from its row shape (trace heights), are
`zkLookupRows` of its batch. -/
theorem rowShape_lookups_eq (sh : ZkShard) :
    ∑ i ∈ range sh.rowShape.airs.length, 2 ^ sh.rowShape.db i * (sh.rowShape.air i).occsPerRow =
      zkLookupRows sh.spec.zkAirs sh.proof.degreeBits := by
  rw [zkLookupRows_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show 2 ^ (sh.proof.degreeBits[i]! - 1) * (sh.spec.zkAirs.getD i default).occsPerRow = _
  rw [Array.getElem!_eq_getD, Nat.mul_comm]
  rfl

/-- **The ZK LogUp size cap** (`zkLogupSizeOK`): the lookup occurrences of all shards at their
trace heights number at most `2^55`. -/
theorem jointLookups_le_zk (r : ZkShardedRun) (hc : r.Checks) :
    ∑ k ∈ range r.shards.length, ∑ i ∈ range (r.shard k).rowShape.airs.length,
      2 ^ (r.shard k).rowShape.db i * ((r.shard k).rowShape.air i).occsPerRow ≤ 2 ^ 55 := by
  have h := hc.logupSize
  have h' : (r.shards.map fun sh => (sh.spec, sh.proof)).foldl
      (fun acc (x : ZkShardSpec × ZkBatchProof) => acc + zkLookupRows x.1.zkAirs x.2.degreeBits) 0
      ≤ 2 ^ 55 := of_decide_eq_true h
  rw [zkLogupSize_sum] at h'
  refine le_trans (le_of_eq ?_) h'
  exact Finset.sum_congr rfl fun k _ => rowShape_lookups_eq (r.shard k)

/-- The LogUp numerator of a ZK run is `6 · N` with `N ≤ 2^55`. -/
theorem logupNumerator_le_zk (r : ZkShardedRun) (hc : r.Checks) :
    logupNumerator r.shards.length (fun k => (r.shard k).rowShape) ≤ 6 * 2 ^ 55 := by
  have hle := jointLookups_le_zk r hc
  unfold logupNumerator
  beta_reduce
  omega

theorem alphaNumeratorZk_le (sh : ZkShard) : alphaNumeratorZk sh.rowShape ≤ 200 :=
  alpha_sum_le_zk (iop_shardAirs_length_le sh.spec.withInput) _ fun _ hi => iop_constraints_le hi

theorem zetaNumeratorZk_le {inputDb : ℕ} (sh : ZkShard)
    (h : zkShapeOK inputDb sh.spec sh.proof = true) : zetaNumeratorZk sh.rowShape ≤ 20 * 2 ^ 32 := by
  have hdb := (zkShapeFactsIop_of h).db_le
  refine zeta_sum_le_zk (iop_shardAirs_length_le sh.spec.withInput) (fun i => sh.rowShape.db i + 1)
    fun i hi => ?_
  have := hdb i hi
  show sh.proof.degreeBits[i]! - 1 + 1 ≤ 32
  omega

/-- **The margin of the ZK verifier.**  For a run passing the non-PCS checks, every round's
numerator `e` satisfies `e · 2^134 < |K3|`: the shared triple `(logupNumerator + 1)`
(`(6N + 1)`, `N ≤ 2^55`, the cap `zkLogupSizeOK`), each shard's `α` (`≤ 200`) and `ζ`
(`≤ 20·2^32`, the extended heights `≤ 31`). -/
theorem round_margin_zk (r : ZkShardedRun) (hc : r.Checks) :
    (logupNumerator r.shards.length (fun k => (r.shard k).rowShape) + 1) * 2 ^ 134 <
      Fintype.card K3 ∧
    ∀ k < r.shards.length,
      alphaNumeratorZk (r.shard k).rowShape * 2 ^ 134 < Fintype.card K3 ∧
      zetaNumeratorZk (r.shard k).rowShape * 2 ^ 134 < Fintype.card K3 :=
  ⟨lt_card_of_le_add_one (logupNumerator_le_zk r hc), fun _ hk =>
    ⟨alpha_margin_zk (alphaNumeratorZk_le _),
      zeta_margin_zk (zetaNumeratorZk_le _ (hc.shape _ (r.shard_mem hk)))⟩⟩

end Verifier.V4.Zk
