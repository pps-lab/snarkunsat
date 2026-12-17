import Verifier.V4.Proof.Zk.Ipm.DetPcsFri

/-!
# The ZK PCS half: the PCS object is not far (`not_far_zk`)

The ZK copy of `Ipm/DetPow.lean` and `DetPowAux.lean`.  If at most `3/4` of the `2^L` query
indices of shard `k`'s PCS object passed, the proof-of-work call `D.pow` (absorbed length
`lenFriZk m + 7R + 4`) would start a query chain: `queryChainsZk h bs = querySet (pcsAtZk h
bs).run.L ((pcsAtZk h bs).passIdx omegaK3)` and `mem_querySet_of`, with `L ≤ 32`, the proof of
work (`D.pow_eq`) and the indices (`D.idx_eq`, all passing: `ExecFactsZk.pass`) — contradicting
`not_bad_zk`.  `pcsAtZk h bs` has `X.P k`'s `L` and passing indices (`PowAux.passIdx_congr`):
rounds, arities and final polynomial read off `encQs` (the salt-free projection `toFri`),
commit-phase layers from the roots decoded from the absorbed list (created before the call,
read with `friAtZk` as `X.C k` reads them), `β_r` and FRI's `α` from the chain's outputs, the
openings from `batch_ops_zk`.
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk.ZE2

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm Verifier.V4.ZkPcs
open Verifier.V4 Verifier OracleComp Verifier.Fri Verifier.V4.Fri Finset

/-! ## The fields of `pcsAtZk` and of `X.P k` -/

section Fields

variable (h : Hist 6) (bs : List (List Fp))

theorem pcsAtZk_R : (pcsAtZk h bs).run.R = roundsOfZk bs.flatten := rfl

theorem pcsAtZk_la (r : ℕ) : (pcsAtZk h bs).run.la r =
    if r < roundsOfZk bs.flatten then lasOfZk bs.flatten r else 0 := rfl

theorem pcsAtZk_L : (pcsAtZk h bs).run.L =
    (∑ r ∈ range (roundsOfZk bs.flatten), (pcsAtZk h bs).run.la r) + logBlowup := rfl

theorem pcsAtZk_g (r : ℕ) : (pcsAtZk h bs).run.g r =
    readG (fun j => friAtZk h (friRootAtZk bs.flatten r) ((pcsAtZk h bs).run.la r)
      ((pcsAtZk h bs).run.L - ∑ t ∈ range (r + 1), (pcsAtZk h bs).run.la t) j)
      ((pcsAtZk h bs).run.L - ∑ t ∈ range r, (pcsAtZk h bs).run.la t) ((pcsAtZk h bs).run.la r) :=
  rfl

theorem pcsAtZk_beta (r : ℕ) : (pcsAtZk h bs).run.beta r =
    chalOf (outAt h bs (lenFriZk (bK bs.flatten 0) + 6 * (r + 1))) := rfl

theorem pcsAtZk_final : (pcsAtZk h bs).run.final =
    efAt bs.flatten (lenFriZk (bK bs.flatten 0) + 6 * roundsOfZk bs.flatten) := rfl

theorem pcsAtZk_input : (pcsAtZk h bs).run.input =
    fun hh => (pcsAtZk h bs).op.batched (ι3 7) (pcsAtZk h bs).alpha hh := by
  unfold pcsAtZk; dsimp only

theorem pcsAtZk_op : (pcsAtZk h bs).op = (batchDataZk h bs).ops ((batchDataZk h bs).C h) := rfl

theorem pcsAtZk_alpha : (pcsAtZk h bs).alpha =
    chalOf (outAt h bs (lenFriZk (bK bs.flatten 0))) := rfl

theorem pcsAtZk_H : (pcsAtZk h bs).H = heightsOf (batchDataZk h bs).OC := rfl

variable (X : CtxZk) (k : ℕ)

theorem PZ_L : (X.P k).run.L = logMaxOf (X.pf k).toFri := rfl

theorem PZ_R : (X.P k).run.R = X.nR k := rfl

theorem PZ_la (r : ℕ) : (X.P k).run.la r = laOf (X.pf k).toFri r := rfl

theorem PZ_g (r : ℕ) : (X.P k).run.g r =
    readG (fun j => friAtZk X.t (rootOf ((X.pf k).commitPhaseCommits.getD r #[]))
      (laOf (X.pf k).toFri r) (heightOf (X.pf k).toFri (r + 1)) j)
      (heightOf (X.pf k).toFri r) (laOf (X.pf k).toFri r) := rfl

theorem PZ_beta (r : ℕ) : (X.P k).run.beta r =
    ((pcsChallenges X.f (X.c k) (X.OC k) (X.pf k).toFri).betas.getD r EF3.zero).toK3 := rfl

theorem PZ_final : (X.P k).run.final = (((X.pf k).toFri).finalPoly.getD 0 EF3.zero).toK3 := rfl

theorem PZ_input : (X.P k).run.input =
    fun hh => (X.P k).op.batched (ι3 7) (X.P k).alpha hh := by
  unfold CtxZk.P pcsOf runOf; dsimp only

theorem PZ_op : (X.P k).op = openingsOf (X.OC k) (X.C k) := rfl

theorem PZ_alpha : (X.P k).alpha =
    (pcsChallenges X.f (X.c k) (X.OC k) (X.pf k).toFri).alpha.toK3 := rfl

theorem PZ_H : (X.P k).H = heightsOf (X.OC k) := rfl

end Fields

/-! ## The proof-of-work call's absorbed list -/

section Enc

variable (X : CtxZk) {k : ℕ} (hk : k < X.n)
include hk

theorem acc_factsZ : ((X.pf k).toFri).finalPoly.size = 1 ∧
    (logAritiesOf (X.pf k).toFri).size = X.nR k ∧ ∀ a ∈ logAritiesOf (X.pf k).toFri, a ≤ 3 := by
  have A := accZ X hk
  exact ⟨A.final_size, (run_factsZ hidI hidS A (X.C k)).2.1, fun a ha => (A.arity_range a ha).2⟩

theorem len_encQsZ : (encQs (X.pf k).toFri).length = X.nR k + 4 := by
  obtain ⟨hfin, hsz, -⟩ := acc_factsZ X hk
  rw [PowAux.encQs_split hfin, List.length_append, List.length_append, length_encEF,
    List.length_map, Array.length_toList, hsz, List.length_singleton]
  omega

theorem len_encFRZ : (X.encF k ++ (List.range (X.nR k)).flatMap
    (fun j => encCommit (X.pf k).commitPhaseCommits[j]!)).length =
      lenFriZk (X.sh k).spec.zkAirs.length + 6 * X.nR k := by
  rw [List.length_append, len_encF X hk, len_roots X hk _ le_rfl]

theorem len_encP : (X.encP k).length = lenFriZk (X.sh k).spec.zkAirs.length + 7 * X.nR k + 4 := by
  unfold CtxZk.encP
  rw [List.length_append, len_encFRZ X hk, len_encQsZ X hk]
  ring

theorem bK_encP : bK (X.encP k) 0 = (X.sh k).spec.zkAirs.length :=
  (bK_of X hk ((encA_prefix_encF X k).trans (encF_prefix_encP X k))).1

theorem roundsOf_encP : roundsOfZk (X.encP k) = X.nR k := by
  unfold roundsOfZk
  rw [len_encP X hk, bK_encP X hk]
  omega

theorem rd_encP_qs (j : ℕ) :
    rd (X.encP k) (lenFriZk (X.sh k).spec.zkAirs.length + 6 * X.nR k + j) =
      rd (encQs (X.pf k).toFri) j := by
  unfold CtxZk.encP
  rw [← len_encFRZ X hk, rd_append_right]

theorem efAt_encP_final :
    efAt (X.encP k) (lenFriZk (X.sh k).spec.zkAirs.length + 6 * X.nR k) =
      (((X.pf k).toFri).finalPoly.getD 0 EF3.zero).toK3 := by
  obtain ⟨hfin, -, -⟩ := acc_factsZ X hk
  have e : X.encP k = (X.encF k ++ (List.range (X.nR k)).flatMap
      (fun j => encCommit (X.pf k).commitPhaseCommits[j]!)) ++ encQs (X.pf k).toFri := rfl
  have h0 := efAt_append (X.encF k ++ (List.range (X.nR k)).flatMap
      (fun j => encCommit (X.pf k).commitPhaseCommits[j]!)) (encQs (X.pf k).toFri) 0
  rw [Nat.add_zero] at h0
  rw [e, ← len_encFRZ X hk, h0, PowAux.encQs_split hfin, List.append_assoc, efAt_encEF]

theorem lasOf_encP {r : ℕ} (hr : r < X.nR k) :
    lasOfZk (X.encP k) r = laOf (X.pf k).toFri r := by
  obtain ⟨hfin, hsz, har⟩ := acc_factsZ X hk
  unfold lasOfZk
  rw [roundsOf_encP X hk, bK_encP X hk, Nat.add_assoc, rd_encP_qs X hk, PowAux.encQs_split hfin,
    rd_append_left (by rw [List.length_append, length_encEF, List.length_map,
      Array.length_toList, hsz]; omega), show 3 + r = (encEF
      (((X.pf k).toFri).finalPoly.getD 0 EF3.zero)).length + r from rfl, rd_append_right]
  have hr' : r < (logAritiesOf (X.pf k).toFri).size := by rw [hsz]; exact hr
  unfold rd laOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem hr', Option.map_some, Option.getD_some, FE.toF_ofNat,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr', Option.getD_some]
  have : (logAritiesOf (X.pf k).toFri)[r] ≤ 3 := har _ (Array.getElem_mem hr')
  exact val_small (by omega)

theorem friRoot_encP {r : ℕ} (hr : r < X.nR k) :
    friRootAtZk (X.encP k) r = rootOf ((X.pf k).commitPhaseCommits.getD r #[]) := by
  have hc1 := fri_size X hk hr
  have hsplit : List.range (X.nR k) =
      List.range r ++ [r] ++ (List.range (X.nR k - (r + 1))).map ((r + 1) + ·) := by
    rw [← List.range_succ, ← List.range_add, Nat.add_sub_cancel' hr]
  have e : X.encP k = X.encF k ++ ((List.range r).flatMap
      (fun j => encCommit (X.pf k).commitPhaseCommits[j]!) ++
      (encCommit (X.pf k).commitPhaseCommits[r]! ++
      (((List.range (X.nR k - (r + 1))).map ((r + 1) + ·)).flatMap
        (fun j => encCommit (X.pf k).commitPhaseCommits[j]!) ++ encQs (X.pf k).toFri))) := by
    unfold CtxZk.encP
    rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  have h0 := blkAt_append ((List.range r).flatMap
      (fun j => encCommit (X.pf k).commitPhaseCommits[j]!))
    (encCommit (X.pf k).commitPhaseCommits[r]! ++
      (((List.range (X.nR k - (r + 1))).map ((r + 1) + ·)).flatMap
        (fun j => encCommit (X.pf k).commitPhaseCommits[j]!) ++ encQs (X.pf k).toFri)) 0
  simp only [Nat.add_zero] at h0
  unfold friRootAtZk
  rw [bK_encP X hk, e, ← len_encF X hk, blkAt_append, ← len_roots X hk r hr.le, h0,
    arr_getElem! hr, encCommit_one hc1, blkAt_digest, rootOf_one hc1]

end Enc

theorem friAtZk_prefix {h t : Hist 6} (hp : h <+: t) {root : Blk 6} {i : ℕ}
    (hr : rootIdx h root = some i) (la n j : ℕ) : friAtZk h root la n j = friAtZk t root la n j := by
  unfold friAtZk; rw [extractC_prefix hp hr]

/-! ## The PCS object at the proof-of-work call -/

/-- **The PCS object at the proof-of-work call is the shard's**, as far as the passing query
indices and `L` go. -/
theorem pcsAtZk_pow (X : CtxZk) {k : ℕ} (hk : k < X.n) (D : ShardCallsZk X k)
    (hR : RootsBeforeZk X k D) :
    (pcsAtZk (X.hist D.pow.x) D.pow.bs).passIdx omegaK3 = (X.P k).passIdx omegaK3 ∧
      (pcsAtZk (X.hist D.pow.x) D.pow.bs).run.L = (X.P k).run.L := by
  have hA : D.pow.bs.flatten = X.encP k := D.pow.flat
  have hRnd : (pcsAtZk (X.hist D.pow.x) D.pow.bs).run.R = X.nR k := by
    rw [pcsAtZk_R, hA, roundsOf_encP X hk]
  have hla : ∀ r, (pcsAtZk (X.hist D.pow.x) D.pow.bs).run.la r = laOf (X.pf k).toFri r := by
    intro r
    rw [pcsAtZk_la, hA, roundsOf_encP X hk]
    split_ifs with hr
    · exact lasOf_encP X hk hr
    · obtain ⟨-, hsz, -⟩ := acc_factsZ X hk
      unfold laOf
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      rfl
  have hL : (pcsAtZk (X.hist D.pow.x) D.pow.bs).run.L = logMaxOf (X.pf k).toFri := by
    have hV := (run_factsZ hidI hidS (accZ X hk) (X.C k)).1
    rw [pcsAtZk_L, ← pcsAtZk_R, hRnd]
    simp only [hla]
    exact hV
  have hfri : (pcsAtZk (X.hist D.pow.x) D.pow.bs).alpha = (X.P k).alpha := by
    have ho : outAt (X.hist D.pow.x) D.pow.bs D.fri.bs.flatten.length = X.π D.fri.x :=
      outAt_chain X.ht X.hnc D.pow.chain D.pow.inT D.fri.chain D.pow_after.1 D.fri.last
    rw [D.fri.flat, len_encF X hk] at ho
    rw [pcsAtZk_alpha, PZ_alpha, D.fri_eq, hA, bK_encP X hk, ho, chalOf_eq]
  have hops := batch_ops_zk X hk D hR D.pow (encF_prefix_encP X k)
    (Call.Before.trans D.fri_after D.pow_after.1)
  have hop : (pcsAtZk (X.hist D.pow.x) D.pow.bs).op = (X.P k).op := by
    rw [pcsAtZk_op, PZ_op]; exact hops.1
  refine ⟨PowAux.passIdx_congr (by rw [hL]; rfl) hla
    (by rw [pcsAtZk_input, PZ_input, hop, hfri]) hRnd ?_ ?_ ?_ hop rfl
    (by rw [pcsAtZk_H, PZ_H]; exact hops.2.1) omegaK3, by rw [hL]; rfl⟩
  · intro r hr
    rw [hRnd] at hr
    obtain ⟨i, hi⟩ := R3.rootIdx_mono X (R3.before_lt X (D.pow_after.2 r hr)).le
      (hR.fri r hr)
    rw [pcsAtZk_g, PZ_g, hA, friRoot_encP X hk hr]
    simp only [hla, hL, friAtZk_prefix (R3.hist_prefix X D.pow.x) hi]
    rfl
  · intro r hr
    rw [hRnd] at hr
    have ho : outAt (X.hist D.pow.x) D.pow.bs (D.beta r hr).bs.flatten.length =
        X.π (D.beta r hr).x :=
      outAt_chain X.ht X.hnc D.pow.chain D.pow.inT (D.beta r hr).chain (D.pow_after.2 r hr)
        (D.beta r hr).last
    rw [(D.beta r hr).flat, len_encB X hk hr] at ho
    rw [pcsAtZk_beta, PZ_beta, D.beta_eq r hr, hA, bK_encP X hk, ho, chalOf_eq]
  · rw [pcsAtZk_final, PZ_final, hA, bK_encP X hk, roundsOf_encP X hk, efAt_encP_final X hk]

/-- **Shard `k`'s PCS object is not far** (else the proof-of-work call hits a query chain). -/
theorem not_far_zkX (X : CtxZk) {k : ℕ} (hk : k < X.n) (D : ShardCallsZk X k)
    (hR : RootsBeforeZk X k D) :
    ¬ 4 * ((X.P k).passIdx omegaK3).card ≤ 3 * 2 ^ (X.P k).run.L := by
  have E := execZ X hk
  intro hfar
  obtain ⟨-, -, hq⟩ := R3.not_bad_zk X.ht X.hnc X.hc D.pow.chain D.pow.inT
  change iterList X.π (X.π D.pow.x) 42 ∉ queryChainsZk (X.hist D.pow.x) D.pow.bs at hq
  apply hq
  obtain ⟨hpass, hL⟩ := pcsAtZk_pow X hk D hR
  have hA : D.pow.bs.flatten = X.encP k := D.pow.flat
  have hcond : IsBatch D.pow.bs.flatten ∧ lenFriZk (bK D.pow.bs.flatten 0) + 4 ≤
      D.pow.bs.flatten.length ∧
      (D.pow.bs.flatten.length - lenFriZk (bK D.pow.bs.flatten 0) - 4) % 7 = 0 := by
    rw [hA, len_encP X hk, bK_encP X hk]
    refine ⟨?_, by omega, by omega⟩
    unfold IsBatch
    rw [bK_encP X hk, zkAirs_length_eq]
    split <;> simp
  unfold queryChainsZk
  rw [ite_eq_left hcond, hpass, hL]
  refine mem_querySet_of _ _ _ E.L_le hfar D.pow_eq fun j hj => ?_
  rw [PZ_L, ← D.idx_eq j hj]
  exact E.pass j hj

end Verifier.V4.Zk.ZE2
