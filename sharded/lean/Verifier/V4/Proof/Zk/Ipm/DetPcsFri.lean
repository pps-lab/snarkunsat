import Verifier.V4.Proof.Zk.Ipm.DetPcsOps
import Verifier.V4.Proof.Ipm.DetFriBeta

/-!
# The ZK PCS half: FRI's challenges are good (`fri_good_zk`)

The ZK copies of `Ipm/DetFriAlpha.lean`'s `fri_alpha_good` and `Ipm/DetFriBeta.lean`'s
`fri_beta_good`.  At FRI's `α` call (`lenFriZk`) the round chains are `chal1Set
(badFriAlphaZk h bs)`, which is the shard's `alphaBadSet` (`batch_ops_zk`); at `β_r`
(`lenFriZk + 6(r + 1)`) they are `chal1Set (badBetaZk h bs r)`, the shard's `betaBadSet` for
the layer read with `friAtZk` from the commit-phase root `r` (decoded from the absorbed list,
created before the call), which is `(X.C k).fri r` (`extractC_prefix`).  Budgets and
`beta_good`: `ExecFactsZk` (`execZ`).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk.ZE2

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm Verifier.V4.ZkPcs
open Verifier.V4 Verifier OracleComp Verifier.Fri Verifier.V4.Fri

section Shard

variable (X : CtxZk) {k : ℕ} (hk : k < X.n)
include hk

/-- **FRI's batching challenge is outside its bad set.** -/
theorem fri_alpha_good_zk (D : ShardCallsZk X k) (hR : RootsBeforeZk X k D) :
    (X.P k).alpha ∉ (X.P k).op.alphaBadSet (X.P k).shift (X.P k).H := by
  have E := execZ X hk
  have hF : X.encF k <+: D.fri.bs.flatten := by rw [D.fri.flat]
  obtain ⟨hkk, hsh, hb⟩ := fri_role X hk hF
  have hlen : D.fri.bs.flatten.length = lenFriZk (bK D.fri.bs.flatten 0) := by
    rw [hkk, D.fri.flat, len_encF X hk]
  have hnb := (R3.not_bad_zk X.ht X.hnc X.hc D.fri.chain D.fri.inT).2.1
  rw [roundChainsZk_fri hsh hb hlen, mem_chal1Set_iff, ← D.fri_eq] at hnb
  obtain ⟨hops, hH, -⟩ := batch_ops_zk X hk D hR D.fri (List.prefix_refl _) D.fri_after
  have hbad : badFriAlphaZk (X.hist D.fri.x) D.fri.bs =
      (X.P k).op.alphaBadSet (X.P k).shift (X.P k).H := by
    unfold badFriAlphaZk
    simp only []
    rw [hops, hH]
    rfl
  rw [show X.t.take (firstIdx X.t D.fri.x) = X.hist D.fri.x from rfl, hbad, guard1,
    ite_eq_left (show ((X.P k).op.alphaBadSet (X.P k).shift (X.P k).H).card * 2 ^ 134 ≤
      Fintype.card K3 from mul_two_pow_134_le E.alpha_budget)] at hnb
  exact hnb

/-- The commit-phase root `r` decoded from the list `β_r` absorbed. -/
theorem friRootAtZk_encB {r : ℕ} (hr : r < X.nR k)
    (hkk : bK (X.encB k r) 0 = (X.sh k).spec.zkAirs.length) :
    friRootAtZk (X.encB k r) r = rootOf ((X.pf k).commitPhaseCommits.getD r #[]) := by
  have hc1 := fri_size X hk hr
  unfold friRootAtZk
  rw [hkk]
  unfold CtxZk.encB
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← len_encF X hk,
    show (X.encF k).length + 6 * r = (X.encF k).length +
      (((List.range r).flatMap fun j => encCommit (X.pf k).commitPhaseCommits[j]!).length + 0) by
      rw [len_roots X hk r hr.le, Nat.add_zero], blkAt_append, blkAt_append,
    arr_getElem! hr, encCommit_one hc1, ← List.append_nil (List.map _ _), blkAt_digest]
  exact (rootOf_one hc1).symm

/-- **Every folding challenge is good.** -/
theorem fri_beta_good_zk (D : ShardCallsZk X k) (hR : RootsBeforeZk X k D) :
    ∀ r < (X.P k).run.R, (X.P k).run.BetaGood r := by
  have E := execZ X hk
  intro r hr
  have hr' : r < X.nR k := hr
  set c := D.beta r hr' with hc
  have hB : X.encF k <+: c.bs.flatten := by rw [c.flat]; exact encF_prefix_encB X k r
  obtain ⟨hkk, hsh, hb⟩ := fri_role X hk hB
  have hlen : c.bs.flatten.length = lenFriZk (bK c.bs.flatten 0) + 6 * (r + 1) := by
    rw [hkk, c.flat, len_encB X hk hr']
  have hnb := (R3.not_bad_zk X.ht X.hnc X.hc c.chain c.inT).2.1
  rw [roundChainsZk_beta hsh hb hlen, mem_chal1Set_iff, ← D.beta_eq r hr'] at hnb
  obtain ⟨hops, -, hmax⟩ := batch_ops_zk X hk D hR c (encF_prefix_encB X k r)
    (D.fri_after.trans (D.beta_after r hr').1)
  have hfa : friAlphaZk (X.hist c.x) c.bs = (X.P k).alpha := by
    have ho := outAt_chain X.ht X.hnc c.chain c.inT D.fri.chain (D.beta_after r hr').1 D.fri.last
    rw [D.fri.flat, len_encF X hk] at ho
    unfold friAlphaZk
    rw [hkk, show X.hist c.x = X.t.take (firstIdx X.t c.x) from rfl, ho, chalOf_eq, ← D.fri_eq]
    rfl
  have hL : maxHeight (X.OC k) = (X.P k).run.L := E.L_eq.symm
  set gOf : ℕ → ℕ → K3 → K3 := fun n la =>
    readG (fun j => friAtZk (X.hist c.x) (friRootAtZk c.bs.flatten r) la (n - la) j) n la with hgOf
  have hbad : badBetaZk (X.hist c.x) c.bs r = betaBadSet gOf (X.P k).run.input (X.P k).run.L := by
    unfold badBetaZk
    simp only []
    rw [hops, hfa, hmax, hL]
    rfl
  rw [show X.t.take (firstIdx X.t c.x) = X.hist c.x from rfl, hbad, guard1,
    ite_eq_left (show (betaBadSet gOf (X.P k).run.input (X.P k).run.L).card * 2 ^ 134 ≤
      Fintype.card K3 from mul_two_pow_134_le (E.beta_budget gOf))] at hnb
  refine E.beta_good r hr gOf ?_ hnb
  show readG ((X.C k).fri r) (heightOf (X.pf k).toFri r) (laOf (X.pf k).toFri r) =
    readG (fun j => friAtZk (X.hist c.x) (friRootAtZk c.bs.flatten r) (laOf (X.pf k).toFri r)
      (heightOf (X.pf k).toFri r - laOf (X.pf k).toFri r) j) (heightOf (X.pf k).toFri r)
        (laOf (X.pf k).toFri r)
  congr 1
  funext j
  obtain ⟨i, hi⟩ := hR.fri r hr'
  rw [c.flat, friRootAtZk_encB X hk hr' (by rw [← c.flat]; exact hkk), ← heightOf_succ]
  unfold friAtZk
  rw [extractC_prefix (R3.hist_prefix X c.x) hi]
  rfl

/-- **FRI's challenges are good.** -/
theorem fri_good_zkX (D : ShardCallsZk X k) (hR : RootsBeforeZk X k D) : (X.P k).Good :=
  ⟨fri_alpha_good_zk X hk D hR, fri_beta_good_zk X hk D hR⟩

end Shard

end Verifier.V4.Zk.ZE2
