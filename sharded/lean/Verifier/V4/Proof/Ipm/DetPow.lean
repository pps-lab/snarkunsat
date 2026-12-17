import Verifier.V4.Proof.Ipm.DetPowAux

/-!
# Det step: the PCS object is not far (`not_far`)

If at most `3/4` of the `2^L` query indices of shard `k`'s
PCS object passed, the proof-of-work call `D.pow` (absorbed length `lenFri k + 7R + 4`) would
start a query chain: `queryChains h bs = querySet (pcsAt h bs).run.L ((pcsAt h bs).passIdx
omegaK3)` (`IsBatch`, the length conditions), and `mem_querySet_of` (`NotBad.lean`) with
`L ≤ 32` (`E.L_le`), the proof of work (`D.pow_eq`), and the indices (`D.idx_eq`, every index
passes: `E.pass`) — contradicting `not_bad`.

The main step: `pcsAt h bs` has the same `run.L` and `passIdx` as `X.P k`.  Field by field (`Pass`
reads `g r`, `beta r`, `la r` only for `r < R`): `roundsOf A = R`; `lasOf A r = laOf pf r`
(the arities are absorbed after the final polynomial, `encQs`; `(logAritiesOf pf).size = R`,
`run_facts`); `L` (`logMaxOf`); `g r` (commit-phase roots decoded from `A`, created before
`h`: `hR.fri` moved to `D.pow` by `Ctx.rootIdx_mono`, `extractC_prefix`); `beta r`
(`outAt_chain` with `D.pow_after`, `D.beta_eq`); `final` (`efAt` of the final polynomial,
`PcsAccepts.final_size`); `op`, `H` (`batch_ops`); `alpha` (`friAlpha`, `outAt_chain`,
`D.fri_eq`); `shift` (`ι3 7`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Verifier.Fri Verifier.V4.Fri
open Soundness.Model

open PowAux in
/-- **The PCS object at the proof-of-work call is the shard's**, as far as the passing query
indices and `L` go. -/
theorem pcsAt_pow (X : Ctx) {k : ℕ} (hk : k < X.n) (D : ShardCalls X k) (hR : RootsBefore X k D) :
    (pcsAt (X.hist D.pow.x) D.pow.bs).passIdx omegaK3 = (X.P k).passIdx omegaK3 ∧
      (pcsAt (X.hist D.pow.x) D.pow.bs).run.L = (X.P k).run.L := by
  have hA : D.pow.bs.flatten = X.encP k := D.pow.flat
  obtain ⟨-, hsz, -⟩ := acc_facts X hk
  have hRnd : (pcsAt (X.hist D.pow.x) D.pow.bs).run.R = X.nR k := by
    rw [pcsAt_R, hA, roundsOf_encP X hk]
  have hla : ∀ r, (pcsAt (X.hist D.pow.x) D.pow.bs).run.la r = laOf (X.pf k) r := by
    intro r
    rw [pcsAt_la, hA, roundsOf_encP X hk]
    split_ifs with hr
    · exact lasOf_encP X hk hr
    · unfold laOf
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      rfl
  have hL : (pcsAt (X.hist D.pow.x) D.pow.bs).run.L = logMaxOf (X.pf k) := by
    have hV := (run_facts (pcsVerify_spec (X.pcs_acc hk)) (X.C k)).1
    rw [pcsAt_L, ← pcsAt_R, hRnd]
    simp only [hla]
    exact hV
  -- the earlier outputs of the chain
  have hfri : (pcsAt (X.hist D.pow.x) D.pow.bs).alpha = (X.P k).alpha := by
    have ho : outAt (X.hist D.pow.x) D.pow.bs D.fri.bs.flatten.length = X.π D.fri.x :=
      outAt_chain X.ht X.hnc D.pow.chain D.pow.inT D.fri.chain D.pow_after.1 D.fri.last
    rw [D.fri.flat, len_encF X hk] at ho
    rw [pcsAt_alpha, P_alpha, D.fri_eq, hA, bK_encP X hk, ho, chalOf_eq]
  have hops := batch_ops X hk D hR D.pow (encF_prefix_encP X)
    (Call.Before.trans D.fri_after D.pow_after.1)
  have hop : (pcsAt (X.hist D.pow.x) D.pow.bs).op = (X.P k).op := by
    rw [pcsAt_op, P_op]; exact hops.1
  refine ⟨passIdx_congr (by rw [hL]; rfl) hla (by rw [pcsAt_input, P_input, hop, hfri])
    hRnd ?_ ?_ ?_ hop rfl (by rw [pcsAt_H, P_H]; exact hops.2.1) omegaK3, by rw [hL]; rfl⟩
  · intro r hr
    rw [hRnd] at hr
    obtain ⟨i, hi⟩ := X.rootIdx_mono (X.before_lt (D.pow_after.2 r hr)).le (hR.fri r hr)
    rw [pcsAt_g, P_g, hA, friRoot_encP X hk hr]
    simp only [hla, hL, friAt_prefix (X.hist_prefix D.pow.x) hi]
    rfl
  · intro r hr
    rw [hRnd] at hr
    have ho : outAt (X.hist D.pow.x) D.pow.bs (D.beta r hr).bs.flatten.length =
        X.π (D.beta r hr).x :=
      outAt_chain X.ht X.hnc D.pow.chain D.pow.inT (D.beta r hr).chain (D.pow_after.2 r hr)
        (D.beta r hr).last
    rw [(D.beta r hr).flat, len_encB X hk hr] at ho
    rw [pcsAt_beta, P_beta, D.beta_eq r hr, hA, bK_encP X hk, ho, chalOf_eq]
  · rw [pcsAt_final, P_final, hA, bK_encP X hk, roundsOf_encP X hk, efAt_encP_final X hk]

open PowAux in
/-- **Shard `k`'s PCS object is not far** (else the proof-of-work call hits a query chain). -/
theorem not_far (X : Ctx) {k : ℕ} (hk : k < X.n) (D : ShardCalls X k) (hR : RootsBefore X k D)
    (E : ExecFactsV4 X.f (X.c k) (X.sh k) (X.ch k).zeta (X.C k)) :
    ¬ 4 * ((X.P k).passIdx omegaK3).card ≤ 3 * 2 ^ (X.P k).run.L := by
  intro hfar
  obtain ⟨-, -, hq⟩ := not_bad X.ht X.hnc X.hc D.pow.chain D.pow.inT
  change iterList X.π (X.π D.pow.x) 42 ∉ queryChains (X.hist D.pow.x) D.pow.bs at hq
  apply hq
  obtain ⟨hpass, hL⟩ := pcsAt_pow X hk D hR
  have hA : D.pow.bs.flatten = X.encP k := D.pow.flat
  have hcond : IsBatch D.pow.bs.flatten ∧ lenFri (bK D.pow.bs.flatten 0) + 4 ≤
      D.pow.bs.flatten.length ∧
      (D.pow.bs.flatten.length - lenFri (bK D.pow.bs.flatten 0) - 4) % 7 = 0 := by
    rw [hA, len_encP X hk, bK_encP X hk]
    refine ⟨?_, by omega, by omega⟩
    unfold IsBatch
    rw [bK_encP X hk]
    exact airs_len _
  unfold queryChains
  rw [ite_eq_left hcond, hpass, hL]
  refine mem_querySet_of _ _ _ E.L_le hfar D.pow_eq fun j hj => ?_
  rw [P_L, ← D.idx_eq j hj]
  exact E.pass j hj

end Verifier.V4.Ipm
