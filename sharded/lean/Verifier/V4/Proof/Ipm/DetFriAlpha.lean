import Verifier.V4.Proof.Ipm.DetOps

/-!
# Det step: FRI's batching challenge is good (`fri_alpha_good`)

At FRI's `α` call `D.fri` (absorbed length `lenFri k =
lenZeta k + cObs w`, `length_encClaims`): `roundChains = chal1Set (badFriAlpha h bs)` (the
earlier branches of `roundChains` fail: not shared, length `≠ lenAlpha, lenZeta`); `not_bad` and
`mem_chal1Set_iff` give `FRI α ∉ guard1 (badFriAlpha h bs)` (`D.fri_eq`); by `batch_ops`
(`DetOps.lean`, with `c := D.fri`, `hafter := D.fri_after`) `badFriAlpha h bs` is
`(X.P k).op.alphaBadSet (ι3 7) (heightsOf (X.OC k))`, which is within the guard by
`E.alpha_budget`.  `pcsOf`'s fields: `alpha = (pcsChallenges …).alpha.toK3`,
`op = openingsOf …`, `shift = ι3 7`, `H = heightsOf …` (all `rfl`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Verifier.Fri Soundness.Model

/-- The absorbed length at FRI's `α`. -/
theorem len_encF (X : Ctx) {k : ℕ} (hk : k < X.n) :
    (X.encF k).length = lenFri (X.sh k).spec.airs.length := by
  have hS := X.shape hk
  have hco := X.commits hk
  have F := shapeFacts_of hS
  have hlen := len_encPreAlpha (X.sh k) X.R.shared (main_size hco) (perm_size hco) F.term_size
    (terms_some hS)
  unfold Ctx.encF Ctx.encZ Ctx.encA
  rw [List.length_append, List.length_append, hlen, encCommit_one (quot_size hco),
    show (encClaims (X.OC k)).length = cObs (X.sh k).spec.withInput from
      length_encClaims (shapeSizes_of hS) _]
  have hw : ((X.sh k).spec.airs.length == 5) = (X.sh k).spec.withInput := by
    show ((shardAirs (X.sh k).spec.withInput).length == 5) = _
    cases (X.sh k).spec.withInput <;> rfl
  simp [Digest.toList, lenFri, lenZeta, hw]

/-- **The role of a call after FRI's `α`**: a batch transcript of shard `k`'s instance count,
not the cross-shard transcript. -/
theorem fri_role (X : Ctx) {k : ℕ} (hk : k < X.n) {bs : List (List Fp)}
    (hA : X.encF k <+: bs.flatten) :
    bK bs.flatten 0 = (X.sh k).spec.airs.length ∧ ¬ IsShared bs.flatten ∧ IsBatch bs.flatten ∧
      lenFri (bK bs.flatten 0) ≤ bs.flatten.length := by
  have hAp : X.encA k <+: bs.flatten :=
    (List.prefix_append _ _).trans ((List.prefix_append _ _).trans hA)
  have hkk : bK bs.flatten 0 = (X.sh k).spec.airs.length :=
    (batch_fields X hk (X.t) hAp).2.1
  have h45 : bK bs.flatten 0 = 4 ∨ bK bs.flatten 0 = 5 := by
    rw [hkk]
    show (shardAirs (X.sh k).spec.withInput).length = 4 ∨
      (shardAirs (X.sh k).spec.withInput).length = 5
    cases (X.sh k).spec.withInput
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨hkk, fun hsh => ?_, h45, ?_⟩
  · have hv : (rd bs.flatten 0).val = shardTag := by
      rw [hsh.1]; apply val_small; unfold shardTag; norm_num
    unfold bK at h45
    rw [hv] at h45
    unfold shardTag at h45
    omega
  · rw [hkk, ← len_encF X hk]
    exact hA.length_le

/-- `lenAlpha < lenZeta < lenFri`. -/
theorem lenZeta_lt_lenFri (k : ℕ) : lenAlpha k < lenZeta k ∧ lenZeta k < lenFri k := by
  refine ⟨by unfold lenZeta; omega, ?_⟩
  unfold lenFri
  have : 0 < cObs (k == 5) := by cases (k == 5) <;> decide
  omega

/-- **FRI's batching challenge is outside its bad set.** -/
theorem fri_alpha_good (X : Ctx) {k : ℕ} (hk : k < X.n) (D : ShardCalls X k)
    (hR : RootsBefore X k D) (E : ExecFactsV4 X.f (X.c k) (X.sh k) (X.ch k).zeta (X.C k)) :
    (X.P k).alpha ∉ (X.P k).op.alphaBadSet (X.P k).shift (X.P k).H := by
  have hF : X.encF k <+: D.fri.bs.flatten := by rw [D.fri.flat]
  obtain ⟨hkk, hsh, hb, -⟩ := fri_role X hk hF
  have hlen : D.fri.bs.flatten.length = lenFri (bK D.fri.bs.flatten 0) := by
    rw [hkk, D.fri.flat, len_encF X hk]
  have hlt := lenZeta_lt_lenFri (bK D.fri.bs.flatten 0)
  have hnb := (not_bad X.ht X.hnc X.hc D.fri.chain D.fri.inT).2.1
  have hrc : roundChains (X.t.take (firstIdx X.t D.fri.x)) D.fri.bs =
      chal1Set (badFriAlpha (X.hist D.fri.x) D.fri.bs) := by
    unfold roundChains
    simp only []
    rw [ite_eq_right hsh, ite_eq_left hb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlen]
    rfl
  rw [hrc, mem_chal1Set_iff, ← D.fri_eq] at hnb
  obtain ⟨hops, hH, -⟩ := batch_ops X hk D hR D.fri (List.prefix_refl _) D.fri_after
  have hbad : badFriAlpha (X.hist D.fri.x) D.fri.bs =
      (X.P k).op.alphaBadSet (X.P k).shift (X.P k).H := by
    unfold badFriAlpha
    simp only []
    rw [hops, hH]
    rfl
  rw [hbad, guard1, ite_eq_left (show ((X.P k).op.alphaBadSet (X.P k).shift (X.P k).H).card * 2 ^ 134 ≤
    Fintype.card K3 from mul_two_pow_134_le E.alpha_budget)] at hnb
  exact hnb

end Verifier.V4.Ipm
