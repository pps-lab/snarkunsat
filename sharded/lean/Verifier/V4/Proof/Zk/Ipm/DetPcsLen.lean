import Verifier.V4.Proof.Zk.Ipm.DetRoundsAux
import Verifier.V4.Proof.Zk.Ipm.Claims
import Verifier.V4.Proof.Zk.Pcs.Det
import Verifier.V4.Proof.Ipm.DetPowAux

/-!
# The ZK PCS half: the setting's facts and the absorbed lengths

Helpers for `fri_good_zk` and `not_far_zk` (`DetPcs.lean`), the ZK analogues of the pieces of
`Ipm/DetFriAlpha.lean`, `DetFriBeta.lean`, `DetPowAux.lean`:

* the setting `CtxZk` (its history helpers are `R3`'s, `DetRoundsAux.lean`): the commitment
  sizes (`zkCommitsOK`); the hiding PCS check's facts (`execZ`: `ExecFactsZk`; `accZ`: `PcsAcceptsZ`);
* the absorbed lengths at FRI's `α`, `β_r` and the proof of work (`lenFriZk`, `+ 6(r + 1)`,
  `+ 7R + 4`), from `R3.len_encZ_zk` and `length_encClaims_zk`;
* the role of a call after FRI's `α` (`fri_role_zk`) and the FRI branches of `roundChainsZk`.
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk.ZE2

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm Verifier.V4.ZkPcs
open Verifier.V4 Verifier OracleComp Verifier.Fri Verifier.V4.Fri

/-! ## The setting

The `CtxZk` history helpers are `R3`'s (`DetRoundsAux.lean`). -/

/-- The one-root sizes `zkCommitsOK` checks. -/
structure CommitSizes (pf : ZkBatchProof) : Prop where
  main : pf.mainCommit.size = 1
  quot : pf.quotientCommit.size = 1
  perm : (pf.permutationCommit.getD #[]).size = 1
  rand : (pf.randomCommit.getD #[]).size = 1
  fri : ∀ r < pf.openingProof.commitPhaseCommits.size,
    (pf.openingProof.commitPhaseCommits.getD r #[]).size = 1

theorem commitSizes_of {pf : ZkBatchProof} (h : zkCommitsOK pf = true) : CommitSizes pf := by
  unfold zkCommitsOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun r hr => ?_⟩
  rw [getD_eq_getElem_arr hr]
  simpa using h5 r hr

theorem arr_getElem! {a : Array (Array Digest)} {j : ℕ} (hj : j < a.size) :
    a[j]! = a.getD j #[] := by
  rw [getElem!_pos a j hj, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj,
    Option.getD_some]

section Facts

variable (X : CtxZk) {k : ℕ} (hk : k < X.n)
include hk

theorem shapeZ : zkShapeOK (X.o.logHeight + 1) (X.sh k).spec (X.sh k).proof = true :=
  (CtxZkFacts.run_shard_pair X hk).1

theorem sizesZ : CommitSizes (X.sh k).proof := commitSizes_of (CtxZkFacts.run_shard_pair X hk).2.1

theorem preZ : (X.sh k).preRoot.isSome = (X.sh k).spec.withInput :=
  (CtxZkFacts.run_shard_pair X hk).2.2

/-- **The facts of the accepted hiding PCS check** of shard `k`, in the setting. -/
theorem execZ : ExecFactsZk X.f (X.c k) (X.sh k) (X.OC k) (X.C k) :=
  pcs_exec_zk (shapeZ X hk) (CtxZkFacts.batch_merge X hk) (CtxZkFacts.batch_pcs_acc X hk).1 (X.C k)
    (CtxZkFacts.agrees X hk)

theorem accZ : PcsAcceptsZ hidI hidS X.f (X.c k) (X.OC k) (X.pf k) :=
  pcsVerifyZ_spec hidI hidS (CtxZkFacts.batch_pcs_acc X hk).1

theorem fri_size {r : ℕ} (hr : r < X.nR k) : ((X.pf k).commitPhaseCommits.getD r #[]).size = 1 :=
  (sizesZ X hk).fri r hr

/-! ## Lengths -/

theorem len_encClaims : (encClaims (X.OC k)).length = cObsZk (X.sh k).spec.withInput :=
  length_encClaims_zk (rowSizesZk_of (zkShapeSizes_of (shapeZ X hk))) (preZ X hk)
    (hidSize_of_shape (zkShapeSizes_of (shapeZ X hk)).hidden) (CtxZkFacts.batch_merge X hk)

omit hk in
theorem zkAirs_w (s : ZkShardSpec) : (s.zkAirs.length == 5) = s.withInput := by
  rw [zkAirs_length_eq]; cases s.withInput <;> rfl

theorem len_encF : (X.encF k).length = lenFriZk (X.sh k).spec.zkAirs.length := by
  unfold CtxZk.encF
  rw [List.length_append, R3.len_encZ_zk X hk, len_encClaims X hk, lenFriZk, zkAirs_w]

theorem len_roots : ∀ n ≤ X.nR k,
    ((List.range n).flatMap fun j => encCommit (X.pf k).commitPhaseCommits[j]!).length = 6 * n
  | 0, _ => rfl
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.length_append, len_roots n (by omega),
      List.flatMap_singleton, arr_getElem! hn,
      PowAux.len_encCommit_one (fri_size X hk hn)]
    ring

theorem len_encB {r : ℕ} (hr : r < X.nR k) :
    (X.encB k r).length = lenFriZk (X.sh k).spec.zkAirs.length + 6 * (r + 1) := by
  unfold CtxZk.encB
  rw [List.length_append, len_encF X hk, len_roots X hk _ hr]

/-! ## The binding read at offset `0` -/

omit hk in
theorem encA_prefix_encZ (k : ℕ) : X.encA k <+: X.encZ k := by
  unfold CtxZk.encZ; rw [List.append_assoc]; exact List.prefix_append _ _

omit hk in
theorem encZ_prefix_encF (k : ℕ) : X.encZ k <+: X.encF k := by
  unfold CtxZk.encF; exact List.prefix_append _ _

omit hk in
theorem encA_prefix_encF (k : ℕ) : X.encA k <+: X.encF k :=
  (encA_prefix_encZ X k).trans (encZ_prefix_encF X k)

omit hk in
theorem encF_prefix_encB (k r : ℕ) : X.encF k <+: X.encB k r := by
  unfold CtxZk.encB; exact List.prefix_append _ _

omit hk in
theorem encF_prefix_encP (k : ℕ) : X.encF k <+: X.encP k := by
  unfold CtxZk.encP; rw [List.append_assoc]; exact List.prefix_append _ _

theorem bK_of {A : List Fp} (hA : X.encA k <+: A) :
    bK A 0 = (X.sh k).spec.zkAirs.length ∧ bW A 0 = (X.sh k).spec.withInput := by
  obtain ⟨rest, rfl⟩ := hA
  have e : X.encA k ++ rest = [] ++ (encBindingZk (X.sh k).spec (X.sh k).proof (X.sh k).preRoot ++
      ((encEF X.R.run.shared.alphaL ++ encEF X.R.run.shared.betaL ++ encEF X.R.run.shared.gamma ++
        encCommit ((X.sh k).proof.permutationCommit.getD #[]) ++
        (X.sh k).proof.lookupTerminals.toList.flatMap encTerm) ++ rest)) := by
    unfold CtxZk.encA encPreAlphaZk; simp [List.append_assoc]
  rw [e]
  exact ⟨bK_bindZk [] _ _ _ _ (sizesZ X hk).main, bW_bindZk [] _ _ _ _ (sizesZ X hk).main⟩

omit hk in
theorem len_lt (m : ℕ) : lenAlphaZk m < lenZetaZk m ∧ lenZetaZk m < lenFriZk m := by
  refine ⟨by unfold lenZetaZk; omega, ?_⟩
  unfold lenFriZk
  have := cObsZk_pos (m == 5)
  omega

/-- **The role of a call after FRI's `α`**: a batch transcript of shard `k`'s instance count,
not the cross-shard transcript (`R3.batch_kind_zk`). -/
theorem fri_role {bs : List (List Fp)} (hA : X.encF k <+: bs.flatten) :
    bK bs.flatten 0 = (X.sh k).spec.zkAirs.length ∧ ¬ IsSharedZk bs.flatten ∧
      IsBatch bs.flatten :=
  R3.batch_kind_zk X hk ((encA_prefix_encF X k).trans hA)

end Facts

/-! ## The FRI branches of the round chains -/

theorem roundChainsZk_fri {h : Hist 6} {bs : List (List Fp)} (hs : ¬ IsSharedZk bs.flatten)
    (hb : IsBatch bs.flatten) (hl : bs.flatten.length = lenFriZk (bK bs.flatten 0)) :
    roundChainsZk h bs = chal1Set (badFriAlphaZk h bs) := by
  have hlt := len_lt (bK bs.flatten 0)
  unfold roundChainsZk
  simp only [ite_eq_right hs, ite_eq_left hb, ite_eq_right (show bs.flatten.length ≠
    lenAlphaZk (bK bs.flatten 0) by omega), ite_eq_right (show bs.flatten.length ≠
    lenZetaZk (bK bs.flatten 0) by omega), ite_eq_left hl]

theorem roundChainsZk_beta {h : Hist 6} {bs : List (List Fp)} (hs : ¬ IsSharedZk bs.flatten)
    (hb : IsBatch bs.flatten) {r : ℕ}
    (hl : bs.flatten.length = lenFriZk (bK bs.flatten 0) + 6 * (r + 1)) :
    roundChainsZk h bs = chal1Set (badBetaZk h bs r) := by
  have hlt := len_lt (bK bs.flatten 0)
  unfold roundChainsZk
  simp only [ite_eq_right hs, ite_eq_left hb, ite_eq_right (show bs.flatten.length ≠
    lenAlphaZk (bK bs.flatten 0) by omega), ite_eq_right (show bs.flatten.length ≠
    lenZetaZk (bK bs.flatten 0) by omega), ite_eq_right (show bs.flatten.length ≠
    lenFriZk (bK bs.flatten 0) by omega), ite_eq_left (show lenFriZk (bK bs.flatten 0) <
    bs.flatten.length ∧ (bs.flatten.length - lenFriZk (bK bs.flatten 0)) % 6 = 0 by omega),
    show (bs.flatten.length - lenFriZk (bK bs.flatten 0)) / 6 - 1 = r by omega]

end Verifier.V4.Zk.ZE2
