import Verifier.V4.Proof.Zk.Pcs.SoundW
import Verifier.V4.Proof.Zk.Pcs.Claims

/-!
# Exec ⟹ math for one ZK shard: `pcs_exec_zk`, `pcs_sound_zk`

The ZK analogues of `pcs_exec_v4` / `pcs_sound_v4` (`Pcs/ExecFacts.lean`).  For a ZK shard `sh`
that passes `zkShapeOK`, whose claims `zkOpeningClaims sh ζ` merge with the random-codeword
openings into `rounds` (`mergeHidden … = some rounds`), whose hiding PCS check
`zkPcsVerify rounds sh.proof.openingProof` accepts from challenger state `c` against `f`, and
committed contents `C` that agree with the run's **hiding** Merkle checks
(`Committed.AgreesZk`): `ExecFactsZk` — the FRI layer's `Pcs` of the run (`pcsOf … proof.toFri C`, the
salts forgotten) is consistent, every sampled query index passes, `L ≤ 32`, `L` is the
largest opened height, arities in `{1, 2, 3}`, the committed layers are read from `C.fri`,
the terms of each height are the `zkTerms` of the instances of that height (`503` in all in
shard 0, `380` elsewhere), the batching and folding bad sets are within `|K3| · 2^-140`, and
a `β_r` outside the folding bad set is good.  `pcs_sound_zk` is the FRI layer's `sound_K3` for that `Pcs`.

Where the hypotheses come from: `hS` (`zkShapeOK`) and `hm` (`mergeHidden`) are checks of
`zkVerifyProg`; `hacc` is the PCS step of `zkVerifyBatchProg`; `hC` is supplied by Merkle
extraction of the salted leaves (`Zk/Pcs/Salted.lean`: `hiding_extract`, `rowF_of_salted`,
and for `com_F` `zkCommit_binding`), outside the collision event.
-/

set_option autoImplicit false

namespace Verifier.V4.ZkPcs

open Verifier.V4.Pcs Verifier.Fri Verifier.V4.Fri Finset Soundness.Model
  _root_.Verifier.V4.Challenger

/-- The permutation calls of the hiding PCS check. -/
def zkPcsLog (f : S12 → S12) (c : Challenger) (rounds : List RoundClaim) (proof : ZkFriProof) :
    List (S12 × S12) :=
  ((zkPcsVerify rounds proof).run c).log f

/-- **The committed rows are what the hiding Merkle checks open** (`Committed.Agrees` for
`hidingMerkleVerify`). -/
abbrev _root_.Verifier.V4.Pcs.Committed.AgreesZk (C : Committed) (f : S12 → S12)
    (W : List (S12 × S12)) (rounds : List RoundClaim) (proof : ZkFriProof) : Prop :=
  C.AgreesW hidI hidS f W rounds proof

/-- The claims of a ZK shard open some matrix. -/
theorem zk_rounds_ne {sh : ZkShard} {zeta : EF3} {rounds : List RoundClaim}
    (hm : mergeHidden (zkOpeningClaims sh zeta) sh.proof.hiddenOpenings = some rounds) :
    (!rounds.all (·.mats.isEmpty)) = true := by
  obtain ⟨hM, rfl⟩ := mergeHidden_eq hm
  have hk : 0 < sh.spec.zkAirs.length := by
    unfold ZkShardSpec.zkAirs zkShardAirs; split_ifs <;> simp
  obtain ⟨rs, hr⟩ : ∃ rs, zkOpeningClaims sh zeta =
      ⟨sh.proof.randomCommit.getD #[], (List.range sh.spec.zkAirs.length).map fun i =>
        (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.random.getD #[])]⟩ :
          MatClaim)⟩ :: rs := by
    unfold zkOpeningClaims; cases sh.preRoot <;> exact ⟨_, rfl⟩
  set r0 : RoundClaim := ⟨sh.proof.randomCommit.getD #[], (List.range sh.spec.zkAirs.length).map
    fun i => (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.random.getD #[])]⟩ :
      MatClaim)⟩ with hr0def
  have hh : 0 < sh.proof.hiddenOpenings.toList.length := by
    rw [Array.length_toList, hM.size, hr]; simp
  obtain ⟨h0, hs, hh0⟩ := List.exists_cons_of_length_pos hh
  have hr0 : r0.mats.length = sh.spec.zkAirs.length := by simp [r0]
  have hmem : (r0, h0) ∈ (zkOpeningClaims sh zeta).zip sh.proof.hiddenOpenings.toList := by
    rw [hr, hh0]; simp
  have hsz := hM.mats _ hmem
  simp only [Bool.not_eq_true', List.all_eq_false, List.mem_map, Prod.exists]
  refine ⟨mergeRnd r0 h0, ⟨r0, h0, hmem, rfl⟩, ?_⟩
  simp only [mergeRnd, List.isEmpty_iff, List.map_eq_nil_iff, List.zip_eq_nil_iff,
    Array.toList_eq_nil_iff]
  simp only at hsz
  rintro (h | h)
  · rw [h] at hr0; simp at hr0; omega
  · rw [h] at hsz; simp at hsz; omega

/-- **What an accepting hiding PCS check of a ZK shard gives the FRI layer.** -/
structure ExecFactsZk (f : S12 → S12) (c : Challenger) (sh : ZkShard) (rounds : List RoundClaim)
    (C : Committed) : Prop where
  consistent : (pcsOf f c rounds sh.proof.openingProof.toFri C).Consistent
  pass : ∀ j < numQueries,
    (pcsChallenges f c rounds sh.proof.openingProof.toFri).idxs.getD j 0 ∈
      (pcsOf f c rounds sh.proof.openingProof.toFri C).passIdx omegaK3
  L_le : (pcsOf f c rounds sh.proof.openingProof.toFri C).run.L ≤ 32
  L_eq : (pcsOf f c rounds sh.proof.openingProof.toFri C).run.L = maxHeight rounds
  arity : ∀ r < (pcsOf f c rounds sh.proof.openingProof.toFri C).run.R,
    1 ≤ (pcsOf f c rounds sh.proof.openingProof.toFri C).run.la r ∧
      (pcsOf f c rounds sh.proof.openingProof.toFri C).run.la r ≤ 3
  g_eq : ∀ r, (pcsOf f c rounds sh.proof.openingProof.toFri C).run.g r =
    readG (C.fri r) ((pcsOf f c rounds sh.proof.openingProof.toFri C).run.height r)
      ((pcsOf f c rounds sh.proof.openingProof.toFri C).run.la r)
  terms : ∀ h, (pcsOf f c rounds sh.proof.openingProof.toFri C).op.m h =
    ∑ i ∈ (range sh.spec.zkAirs.length).filter (fun i => sh.proof.degreeBits[i]! + 1 = h),
      zkTerms (sh.spec.zkAirs.getD i default) sh.preRoot.isSome
  terms_total : ∀ H : Finset ℕ,
    ∑ h ∈ H, (pcsOf f c rounds sh.proof.openingProof.toFri C).op.m h ≤
      if sh.spec.withInput then 503 else 380
  alpha_budget : ((pcsOf f c rounds sh.proof.openingProof.toFri C).op.alphaBadSet
      (pcsOf f c rounds sh.proof.openingProof.toFri C).shift
      (pcsOf f c rounds sh.proof.openingProof.toFri C).H).card * 2 ^ 140 ≤
    Fintype.card K3
  beta_budget : ∀ gOf : ℕ → ℕ → K3 → K3, (betaBadSet gOf
      (pcsOf f c rounds sh.proof.openingProof.toFri C).run.input
      (pcsOf f c rounds sh.proof.openingProof.toFri C).run.L).card * 2 ^ 140 ≤
    Fintype.card K3
  beta_good : ∀ r < (pcsOf f c rounds sh.proof.openingProof.toFri C).run.R,
    ∀ gOf : ℕ → ℕ → K3 → K3,
    readG (C.fri r) ((pcsOf f c rounds sh.proof.openingProof.toFri C).run.height r)
        ((pcsOf f c rounds sh.proof.openingProof.toFri C).run.la r) =
      gOf ((pcsOf f c rounds sh.proof.openingProof.toFri C).run.height r)
        ((pcsOf f c rounds sh.proof.openingProof.toFri C).run.la r) →
    (pcsOf f c rounds sh.proof.openingProof.toFri C).run.beta r ∉ betaBadSet gOf
      (pcsOf f c rounds sh.proof.openingProof.toFri C).run.input
      (pcsOf f c rounds sh.proof.openingProof.toFri C).run.L →
    (pcsOf f c rounds sh.proof.openingProof.toFri C).run.BetaGood r

/-- **The ZK batching bad set is within `|K3| · 2^-140`** (`F ≤ 503`, heights `≤ 33`). -/
theorem alpha_budget_zk {inputDb : ℕ} (sh : ZkShard) (zeta : EF3)
    (hS : zkShapeOK inputDb sh.spec sh.proof = true) {rounds : List RoundClaim}
    (hm : mergeHidden (zkOpeningClaims sh zeta) sh.proof.hiddenOpenings = some rounds)
    (C : Committed) (h32 : maxHeight rounds ≤ 32) :
    ((openingsOf rounds C).alphaBadSet (ι3 7) (heightsOf rounds)).card * 2 ^ 140 ≤
      Fintype.card K3 := by
  refine alphaBadSet_budget_K3_503 _ _ _ (fun h hh => ?_) ?_
  · obtain ⟨rnd, hr, mat, hmt, rfl⟩ := mem_heightsOf.1 hh
    have := le_maxHeight hr hmt
    omega
  · refine (sum_termsAt_zk_le sh zeta (zkShapeSizes_of hS) hm _).trans ?_
    split_ifs <;> norm_num

/-- **Direction 1: Exec ⟹ math** (one ZK shard). -/
theorem pcs_exec_zk {f : S12 → S12} {c : Challenger} {inputDb : ℕ} {sh : ZkShard} {zeta : EF3}
    {rounds : List RoundClaim}
    (hS : zkShapeOK inputDb sh.spec sh.proof = true)
    (hm : mergeHidden (zkOpeningClaims sh zeta) sh.proof.hiddenOpenings = some rounds)
    (hacc : (((zkPcsVerify rounds sh.proof.openingProof).run c).eval f).1 = true)
    (C : Committed)
    (hC : C.AgreesZk f (zkPcsLog f c rounds sh.proof.openingProof) rounds sh.proof.openingProof) :
    ExecFactsZk f c sh rounds C := by
  rw [zkPcsVerify_eq] at hacc
  have A := pcsVerifyZ_spec hidI hidS hacc
  have hne := zk_rounds_ne hm
  obtain ⟨hcons, hpass⟩ := pcs_consistent_passZ hidI hidS hacc hne C hC
  obtain ⟨hv, hsz, -⟩ := run_factsZ hidI hidS A C
  set P := pcsOf f c rounds sh.proof.openingProof.toFri C with hP
  have hLeq : P.run.L = maxHeight rounds := A.logMax_eq hne
  have hL32 : P.run.L ≤ 32 := A.logMax_le
  have harity : ∀ r < P.run.R, 1 ≤ P.run.la r ∧ P.run.la r ≤ 3 := by
    intro r hr
    have hr' : r < (logAritiesOf (toFriR sh.proof.openingProof)).size := by rw [hsz]; exact hr
    have := A.arity_range _ (Array.getElem_mem hr')
    show 1 ≤ (logAritiesOf (toFriR sh.proof.openingProof)).getD r 0 ∧
      (logAritiesOf (toFriR sh.proof.openingProof)).getD r 0 ≤ 3
    rw [getD_eq_getElem_arr hr']
    exact this
  refine ⟨hcons, hpass, hL32, hLeq, harity, fun r => rfl,
    fun h => card_termsAt_zk sh zeta (zkShapeSizes_of hS) hm h,
    fun H => sum_termsAt_zk_le sh zeta (zkShapeSizes_of hS) hm H, ?_, ?_, ?_⟩
  · exact alpha_budget_zk sh zeta hS hm C (hLeq ▸ hL32)
  · exact fun gOf => betaBadSet_budget_K3 gOf _ hL32
  · intro r hr gOf hg hβ
    exact betaGood_of_not_mem hv hr hg (harity r hr) hβ

/-- **FRI soundness for a ZK shard's PCS check** (the FRI layer's `sound_K3`): with good challenges, either
at most `3/4` of the query indices pass, or every opened height is close. -/
theorem pcs_sound_zk {f : S12 → S12} {c : Challenger} {inputDb : ℕ} {sh : ZkShard} {zeta : EF3}
    {rounds : List RoundClaim}
    (hS : zkShapeOK inputDb sh.spec sh.proof = true)
    (hm : mergeHidden (zkOpeningClaims sh zeta) sh.proof.hiddenOpenings = some rounds)
    (hacc : (((zkPcsVerify rounds sh.proof.openingProof).run c).eval f).1 = true)
    (C : Committed)
    (hC : C.AgreesZk f (zkPcsLog f c rounds sh.proof.openingProof) rounds sh.proof.openingProof)
    (hg : (pcsOf f c rounds sh.proof.openingProof.toFri C).Good) :
    4 * ((pcsOf f c rounds sh.proof.openingProof.toFri C).passIdx omegaK3).card ≤
        3 * 2 ^ (pcsOf f c rounds sh.proof.openingProof.toFri C).run.L ∨
      Close (pcsOf f c rounds sh.proof.openingProof.toFri C) := by
  have E := pcs_exec_zk hS hm hacc C hC
  exact sound_K3 _ E.consistent hg E.L_le

end Verifier.V4.ZkPcs
