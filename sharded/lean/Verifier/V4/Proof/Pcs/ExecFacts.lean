import Verifier.V4.Proof.Pcs.Claims

/-!
# Exec ⟹ math for one v4 shard: `pcs_exec_v4`, `pcs_sound_v4`

For a shard `sh` that passes `shapeOK`, whose PCS check
`pcsVerify (openingClaims sh ζ) sh.proof.openingProof` accepts from challenger state `c`
against `f`, and committed contents `C` that agree with the run's Merkle checks:
`ExecFactsV4` — the `Fri.Pcs` of the run is consistent, every sampled query index passes,
`L ≤ 32`, `L` is the largest opened height, the arities are in `{1,2,3}`, the committed layers
are read from `C.fri`, the terms of each height are the `friTerms3` of the instances of that
height, the batching and folding bad sets are within `|K3| · 2^-140`, and a `β_r` outside the
folding bad set is good.  `pcs_sound_v4` is `sound_K3` for that `Pcs`.
-/

namespace Verifier.V4.Pcs

open Verifier.Fri Verifier.V4.Fri Finset Soundness.Model

/-- **What an accepting PCS check of a shard gives the FRI analysis.** -/
structure ExecFactsV4 (f : S12 → S12) (c : Challenger) (sh : Shard) (zeta : EF3)
    (C : Committed) : Prop where
  consistent : (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).Consistent
  pass : ∀ j < numQueries,
    (pcsChallenges f c (openingClaims sh zeta) sh.proof.openingProof).idxs.getD j 0 ∈
      (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).passIdx omegaK3
  L_le : (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.L ≤ 32
  L_eq : (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.L =
    maxHeight (openingClaims sh zeta)
  arity : ∀ r < (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.R,
    1 ≤ (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.la r ∧
      (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.la r ≤ 3
  g_eq : ∀ r, (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.g r =
    readG (C.fri r) ((pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.height r)
      ((pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.la r)
  terms : ∀ h, (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).op.m h =
    ∑ i ∈ (range sh.spec.airs.length).filter (fun i => sh.proof.degreeBits[i]! + 1 = h),
      friTerms3 (sh.spec.airs.getD i default)
  alpha_budget : ((pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).op.alphaBadSet
      (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).shift
      (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).H).card * 2 ^ 140 ≤
    Fintype.card K3
  beta_budget : ∀ gOf : ℕ → ℕ → K3 → K3, (betaBadSet gOf
      (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.input
      (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.L).card * 2 ^ 140 ≤
    Fintype.card K3
  beta_good : ∀ r < (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.R,
    ∀ gOf : ℕ → ℕ → K3 → K3,
    readG (C.fri r) ((pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.height r)
        ((pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.la r) =
      gOf ((pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.height r)
        ((pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.la r) →
    (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.beta r ∉ betaBadSet gOf
      (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.input
      (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.L →
    (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.BetaGood r

/-- **Direction 1: Exec ⟹ math** (one shard).  If the shard's PCS check accepts from
challenger state `c` against `f`, `shapeOK` holds, and the committed rows `C` are what the
run's Merkle checks open, the `Fri.Pcs` of the run satisfies `ExecFactsV4`. -/
theorem pcs_exec_v4 {f : S12 → S12} {c : Challenger} {cnf : Cnf} {sh : Shard} {zeta : EF3}
    (hS : shapeOK cnf sh.spec sh.proof = true)
    (hacc : (((pcsVerify (openingClaims sh zeta) sh.proof.openingProof).run c).eval f).1 = true)
    (C : Committed)
    (hC : C.Agrees f (pcsLog f c (openingClaims sh zeta) sh.proof.openingProof)
      (openingClaims sh zeta) sh.proof.openingProof) :
    ExecFactsV4 f c sh zeta C := by
  have A := pcsVerify_spec hacc
  obtain ⟨hcons, hpass⟩ := pcs_consistent_pass hacc (openingClaims_ne sh zeta) C hC
  obtain ⟨hv, hsz, -⟩ := run_facts A C
  set P := pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C with hP
  have hLeq : P.run.L = maxHeight (openingClaims sh zeta) :=
    A.logMax_eq (openingClaims_ne sh zeta)
  have hL32 : P.run.L ≤ 32 := A.logMax_le
  have harity : ∀ r < P.run.R, 1 ≤ P.run.la r ∧ P.run.la r ≤ 3 := by
    intro r hr
    have hr' : r < (logAritiesOf sh.proof.openingProof).size := by rw [hsz]; exact hr
    have := A.arity_range _ (Array.getElem_mem hr')
    show 1 ≤ (logAritiesOf sh.proof.openingProof).getD r 0 ∧
      (logAritiesOf sh.proof.openingProof).getD r 0 ≤ 3
    rw [getD_eq_getElem_arr hr']
    exact this
  refine ⟨hcons, hpass, hL32, hLeq, harity, fun r => rfl,
    fun h => card_termsAt_openingClaims sh zeta hS h, ?_, ?_, ?_⟩
  · exact alpha_budget_v4 sh zeta hS C (hLeq ▸ hL32)
  · exact fun gOf => betaBadSet_budget_K3 gOf _ hL32
  · intro r hr gOf hg hβ
    exact betaGood_of_not_mem hv hr hg (harity r hr) hβ

/-- **FRI soundness for a shard's PCS check** (`sound_K3`): with good challenges, either
at most `3/4` of the query indices pass, or every opened height is close. -/
theorem pcs_sound_v4 {f : S12 → S12} {c : Challenger} {cnf : Cnf} {sh : Shard} {zeta : EF3}
    (hS : shapeOK cnf sh.spec sh.proof = true)
    (hacc : (((pcsVerify (openingClaims sh zeta) sh.proof.openingProof).run c).eval f).1 = true)
    (C : Committed)
    (hC : C.Agrees f (pcsLog f c (openingClaims sh zeta) sh.proof.openingProof)
      (openingClaims sh zeta) sh.proof.openingProof)
    (hg : (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).Good) :
    4 * ((pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).passIdx omegaK3).card ≤
        3 * 2 ^ (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C).run.L ∨
      Close (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C) := by
  have E := pcs_exec_v4 hS hacc C hC
  exact sound_K3 _ E.consistent hg E.L_le

end Verifier.V4.Pcs
