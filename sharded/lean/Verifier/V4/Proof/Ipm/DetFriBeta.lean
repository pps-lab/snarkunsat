import Verifier.V4.Proof.Ipm.DetFriAlpha

/-!
# Det step: FRI's folding challenges are good (`fri_beta_good`)

At the call `D.beta r hr` of `β_r` (absorbed length
`lenFri k + 6(r + 1)`; the earlier branches of `roundChains` fail):
`roundChains = chal1Set (badBeta h bs r)`; `not_bad`, `mem_chal1Set_iff`, `D.beta_eq` give
`β_r ∉ guard1 (badBeta h bs r)`.  `badBeta h bs r = betaBadSet gOf (X.P k).run.input
(X.P k).run.L` with `gOf n la := readG (fun j => friAt h (friRootAt A r) la (n - la) j) n la`:
`friAlpha h bs` is FRI's `α` (`outAt_chain`, `D.fri_eq`), the openings are the shard's
(`batch_ops`), `maxHeight = L` (`E.L_eq`).  Guard: `E.beta_budget gOf`.  Conclude with
`E.beta_good r _ gOf hg` where `hg`: `(X.C k).fri r = fun j => friAt h (friRootAt A r) (la r)
(height r - la r) j` — the commit-phase root `r` decoded from `A` (`friRootAt`, every commitment
one root: `fri_commit_size`, `encCommit_one`) is `rootOf (commitPhaseCommits.getD r #[])`,
created before `h` (`hR.fri r hr`; `extractC_prefix`), and `heightOf pf (r + 1) =
heightOf pf r - laOf pf r`.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Verifier.Fri Soundness.Model

theorem heightOf_succ (proof : FriProof) (r : ℕ) :
    heightOf proof (r + 1) = heightOf proof r - laOf proof r := by
  unfold heightOf; rw [Finset.sum_range_succ, Nat.sub_sub]

theorem commit_getElem! (pf : FriProof) {r : ℕ} (hr : r < pf.commitPhaseCommits.size) :
    pf.commitPhaseCommits[r]! = pf.commitPhaseCommits.getD r #[] := by
  rw [getElem!_pos pf.commitPhaseCommits r hr, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hr]
  rfl

theorem len_encCommitPh (X : Ctx) {k : ℕ} (hk : k < X.n) {j : ℕ} (hj : j < X.nR k) :
    (encCommit (X.pf k).commitPhaseCommits[j]!).length = 6 := by
  have hc1 : ((X.pf k).commitPhaseCommits.getD j #[]).size = 1 :=
    fri_commit_size (X.commits hk) j hj
  rw [commit_getElem! _ hj, encCommit_one hc1]
  simp [Digest.toList]

theorem len_friBlocks (X : Ctx) {k : ℕ} (hk : k < X.n) : ∀ r ≤ X.nR k,
    ((List.range r).flatMap fun j => encCommit (X.pf k).commitPhaseCommits[j]!).length = 6 * r
  | 0, _ => rfl
  | r + 1, hr => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      len_friBlocks X hk r (by omega), List.flatMap_singleton, len_encCommitPh X hk (by omega)]
    ring

/-- The absorbed length at `β_r`. -/
theorem len_encB (X : Ctx) {k : ℕ} (hk : k < X.n) {r : ℕ} (hr : r < X.nR k) :
    (X.encB k r).length = lenFri (X.sh k).spec.airs.length + 6 * (r + 1) := by
  unfold Ctx.encB
  rw [List.length_append, len_encF X hk, len_friBlocks X hk (r + 1) hr]

/-- The commit-phase root `r` decoded from the list `β_r` absorbed. -/
theorem friRootAt_encB (X : Ctx) {k : ℕ} (hk : k < X.n) {r : ℕ} (hr : r < X.nR k)
    (hkk : bK (X.encB k r) 0 = (X.sh k).spec.airs.length) :
    friRootAt (X.encB k r) r = rootOf ((X.pf k).commitPhaseCommits.getD r #[]) := by
  have hc1 : ((X.pf k).commitPhaseCommits.getD r #[]).size = 1 :=
    fri_commit_size (X.commits hk) r hr
  unfold friRootAt
  rw [hkk]
  unfold Ctx.encB
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← len_encF X hk,
    show (X.encF k).length + 6 * r = (X.encF k).length +
      (((List.range r).flatMap fun j => encCommit (X.pf k).commitPhaseCommits[j]!).length + 0) by
      rw [len_friBlocks X hk r hr.le, Nat.add_zero], blkAt_append, blkAt_append, commit_getElem! _ hr,
    encCommit_one hc1, ← List.append_nil (List.map _ _), blkAt_digest]
  exact (rootOf_one hc1).symm

/-- **Every folding challenge is good.** -/
theorem fri_beta_good (X : Ctx) {k : ℕ} (hk : k < X.n) (D : ShardCalls X k)
    (hR : RootsBefore X k D) (E : ExecFactsV4 X.f (X.c k) (X.sh k) (X.ch k).zeta (X.C k)) :
    ∀ r < (X.P k).run.R, (X.P k).run.BetaGood r := by
  intro r hr
  have hr' : r < X.nR k := hr
  set c := D.beta r hr' with hc
  have hB : X.encF k <+: c.bs.flatten := by
    rw [c.flat]; unfold Ctx.encB; exact List.prefix_append _ _
  obtain ⟨hkk, hsh, hb, -⟩ := fri_role X hk hB
  have hlen : c.bs.flatten.length = lenFri (bK c.bs.flatten 0) + 6 * (r + 1) := by
    rw [hkk, c.flat, len_encB X hk hr']
  have hlt := lenZeta_lt_lenFri (bK c.bs.flatten 0)
  have hnb := (not_bad X.ht X.hnc X.hc c.chain c.inT).2.1
  have hrc : roundChains (X.t.take (firstIdx X.t c.x)) c.bs =
      chal1Set (badBeta (X.hist c.x) c.bs r) := by
    unfold roundChains
    simp only []
    rw [ite_eq_right hsh, ite_eq_left hb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left ⟨by omega, by omega⟩,
      show (c.bs.flatten.length - lenFri (bK c.bs.flatten 0)) / 6 - 1 = r by omega]
    rfl
  rw [hrc, mem_chal1Set_iff, ← D.beta_eq r hr'] at hnb
  obtain ⟨hops, -, hmax⟩ := batch_ops X hk D hR c
    (by unfold Ctx.encB; exact List.prefix_append _ _) (D.fri_after.trans (D.beta_after r hr').1)
  have hfa : friAlpha (X.hist c.x) c.bs = (X.P k).alpha := by
    have ho := outAt_chain X.ht X.hnc c.chain c.inT D.fri.chain (D.beta_after r hr').1 D.fri.last
    rw [D.fri.flat, len_encF X hk] at ho
    unfold friAlpha
    rw [hkk, show X.hist c.x = X.t.take (firstIdx X.t c.x) from rfl, ho, chalOf_eq, ← D.fri_eq]
    rfl
  have hL : maxHeight (X.OC k) = (X.P k).run.L := E.L_eq.symm
  set gOf : ℕ → ℕ → K3 → K3 := fun n la =>
    readG (fun j => friAt (X.hist c.x) (friRootAt c.bs.flatten r) la (n - la) j) n la with hgOf
  have hbad : badBeta (X.hist c.x) c.bs r = betaBadSet gOf (X.P k).run.input (X.P k).run.L := by
    unfold badBeta
    simp only []
    rw [hops, hfa, hmax, hL]
    rfl
  rw [hbad, guard1, ite_eq_left (show (betaBadSet gOf (X.P k).run.input (X.P k).run.L).card * 2 ^ 134 ≤
    Fintype.card K3 from mul_two_pow_134_le (E.beta_budget gOf))] at hnb
  refine E.beta_good r hr gOf ?_ hnb
  show readG ((X.C k).fri r) (heightOf (X.pf k) r) (laOf (X.pf k) r) =
    readG (fun j => friAt (X.hist c.x) (friRootAt c.bs.flatten r) (laOf (X.pf k) r)
      (heightOf (X.pf k) r - laOf (X.pf k) r) j) (heightOf (X.pf k) r) (laOf (X.pf k) r)
  congr 1
  funext j
  obtain ⟨i, hi⟩ := hR.fri r hr'
  rw [c.flat, friRootAt_encB X hk hr' (by rw [← c.flat]; exact hkk), ← heightOf_succ]
  unfold friAt
  rw [extractC_prefix (X.hist_prefix c.x) hi]
  rfl

end Verifier.V4.Ipm
