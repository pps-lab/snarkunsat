import Verifier.V4.Proof.Zk.Ipm.DetDefs
import Verifier.V4.Proof.Zk.Counting
import Verifier.V4.Proof.Zk.Ipm.DetBatch
import Verifier.V4.Proof.Zk.Ipm.DetRoundsAux

/-!
# The ZK IOP rounds are good

ZK copies of `Ipm/DetAlpha.lean`, `Ipm/DetZeta.lean`, `Ipm/DetLogUp.lean`: the round's call is
not bad (`R3.not_bad_zk`, `DetRoundsAux.lean`), its absorbed list names the round
(`roundChainsZk`: a batch transcript of length `lenAlphaZk`/`lenZetaZk`, `R3.len_encA_zk`,
`R3.len_encZ_zk`, `R3.batch_kind_zk` in `DetRoundsAux.lean`, or a complete cross-shard transcript,
`isSharedZk_encShared`), the data the history fixes is the shard's (`batch_fields_zk`, `batch_O_zk`, `batch_O_quot_zk`,
`shared_data_zk`), and the guard holds (`card_bad_alpha_round_zk`,
`card_bad_zeta_round_zk` with `lowDegree_oraclesOfZk`, `card_bad_shared_round_zkAirs` with
`guard3_eq_self`; `round_margin_zk X.R.run X.R.checks`).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Ipm Verifier Verifier.V4 Finset OracleComp R3 Verifier.V4.Pcs

/-- A guard on a one-challenge bad set: a subset of `≤ N` bad values with `N · 2^134 < |K3|`. -/
theorem R3.guard1_of_le {B B' : Finset K3} {N : ℕ} (hsub : B ⊆ B') (hB : B'.card ≤ N)
    (hm : N * 2 ^ 134 < Fintype.card K3) : B.card * 2 ^ 134 ≤ Fintype.card K3 := by
  have h := (card_le_card hsub).trans hB
  generalize B.card = b at h ⊢
  generalize Fintype.card K3 = q at hm ⊢
  calc b * 2 ^ 134 ≤ N * 2 ^ 134 := Nat.mul_le_mul_right _ h
    _ ≤ q := hm.le

/-- `SharedRoundGoodZk` reads the shapes and polynomials of shards `j < n` only. -/
theorem R3.sharedRoundGoodZk_congr {n : ℕ} {S S' : ℕ → ShardShape}
    {main main' pre pre' : ℕ → ℕ → ℕ → Polynomial Fp}
    (h : ∀ k < n, S k = S' k ∧ main k = main' k ∧ pre k = pre' k) (aL bL γ : K3) :
    SharedRoundGoodZk n S main pre aL bL γ ↔ SharedRoundGoodZk n S' main' pre' aL bL γ := by
  unfold SharedRoundGoodZk
  have e : jointOccs n S (fun k => ⟨main k, pre k, fun _ _ => 0, fun _ _ _ => 0⟩) =
      jointOccs n S' (fun k => ⟨main' k, pre' k, fun _ _ => 0, fun _ _ _ => 0⟩) := by
    unfold jointOccs
    refine List.flatMap_congr fun k hk => ?_
    obtain ⟨h1, h2, h3⟩ := h k (List.mem_range.1 hk)
    simp only [h1, h2, h3]
  have em : maskSum n S main = maskSum n S' main' := by
    unfold maskSum
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2, -⟩ := h k (Finset.mem_range.1 hk)
    simp only [h1, h2]
  rw [logUpRoundGood_congr h aL bL, e, em]

/-- **A ZK shard's `α` is good** (`alpha_good` copy). -/
theorem alpha_good_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) (D : ShardCallsZk X k)
    (hR : RootsBeforeZk X k D) :
    AlphaRoundGoodZk (X.sh k).rowShape (X.O k).main (X.O k).pre (X.O k).perm (X.sh k).terminalK3
      (X.ch k).shared.alphaL.toK3 (X.ch k).shared.betaL.toK3 (X.ch k).shared.gamma.toK3
      (X.ch k).alpha.toK3 := by
  have hA : X.encA k <+: D.alpha.bs.flatten := by rw [D.alpha.flat]
  obtain ⟨hk0, hns, hb⟩ := batch_kind_zk X hk hA
  obtain ⟨-, -, hS, -, haL, hbL, hg, htau, -⟩ := batch_fields_zk X hk (X.hist D.alpha.x) hA
  obtain ⟨hmain, hpre, hperm⟩ := batch_O_zk X hk (R3.hist_prefix X _) hA hR.input
  have hcongr : ∀ a : K3, AlphaRoundGoodZk (batchDataZk (X.hist D.alpha.x) D.alpha.bs).S
      ((batchDataZk (X.hist D.alpha.x) D.alpha.bs).O (X.hist D.alpha.x)).main
      ((batchDataZk (X.hist D.alpha.x) D.alpha.bs).O (X.hist D.alpha.x)).pre
      ((batchDataZk (X.hist D.alpha.x) D.alpha.bs).O (X.hist D.alpha.x)).perm
      (batchDataZk (X.hist D.alpha.x) D.alpha.bs).tau
      (batchDataZk (X.hist D.alpha.x) D.alpha.bs).aL
      (batchDataZk (X.hist D.alpha.x) D.alpha.bs).bL
      (batchDataZk (X.hist D.alpha.x) D.alpha.bs).gamma a ↔
      AlphaRoundGoodZk (X.sh k).rowShape (X.O k).main (X.O k).pre (X.O k).perm
        (X.sh k).terminalK3 (X.ch k).shared.alphaL.toK3 (X.ch k).shared.betaL.toK3
        (X.ch k).shared.gamma.toK3 a := by
    intro a
    rw [hS, hmain, hpre, hperm, htau, haL, hbL, hg]
  have hguard : (badAlphaZk (X.hist D.alpha.x) D.alpha.bs).card * 2 ^ 134 ≤
      Fintype.card K3 := by
    classical
    refine guard1_of_le (B' := univ.filter fun a : K3 => ¬ AlphaRoundGoodZk (X.sh k).rowShape
        (X.O k).main (X.O k).pre (X.O k).perm (X.sh k).terminalK3 (X.ch k).shared.alphaL.toK3
        (X.ch k).shared.betaL.toK3 (X.ch k).shared.gamma.toK3 a) ?_
      (card_bad_alpha_round_zk _ _ _ _ _ _ _ _) ((round_margin_zk X.R.run X.R.checks).2 k hk).1
    intro a ha
    simp only [badAlphaZk, mem_filter, mem_univ, true_and] at ha ⊢
    exact fun hg => ha ((hcongr a).2 hg)
  have hl : D.alpha.bs.flatten.length = lenAlphaZk (bK D.alpha.bs.flatten 0) := by
    rw [hk0, D.alpha.flat]; exact R3.len_encA_zk X hk
  have hnb : iterList X.π (X.π D.alpha.x) 42 ∉ roundChainsZk (X.hist D.alpha.x) D.alpha.bs :=
    (not_bad_zk X.ht X.hnc X.hc D.alpha.chain D.alpha.inT).2.1
  rw [roundChainsZk_alpha hns hb hl, mem_chal1Set_iff, ← D.alpha_eq] at hnb
  unfold guard1 at hnb
  rw [ite_eq_left hguard] at hnb
  simp only [badAlphaZk, mem_filter, mem_univ, true_and, not_not] at hnb
  exact (hcongr _).1 hnb

/-- **A ZK shard's `ζ` is good** (`zeta_good` copy; `card_bad_zeta_round_zk`). -/
theorem zeta_good_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) (D : ShardCallsZk X k)
    (hR : RootsBeforeZk X k D) :
    ZetaRoundGoodZk (X.sh k).rowShape (X.O k).main (X.O k).pre (X.O k).perm (X.sh k).terminalK3
      (X.O k).quot (X.ch k).shared.alphaL.toK3 (X.ch k).shared.betaL.toK3
      (X.ch k).shared.gamma.toK3 (X.ch k).alpha.toK3 (X.ch k).zeta.toK3 := by
  have hZ : X.encZ k <+: D.zeta.bs.flatten := by rw [D.zeta.flat]
  have hA : X.encA k <+: D.zeta.bs.flatten :=
    ((List.prefix_append _ _).trans (List.prefix_append _ _)).trans hZ
  obtain ⟨hk0, hns, hb⟩ := batch_kind_zk X hk hA
  obtain ⟨-, hkB, hS, -, haL, hbL, hg, htau, -⟩ := batch_fields_zk X hk (X.hist D.zeta.x) hA
  -- the roots read before `α` are created before `ζ`
  have hin : ∀ a < (X.OC k).length, BeforeAlpha a →
      ∃ i, rootIdx (X.hist D.zeta.x) (rootOf ((X.OC k).getD a default).commit) = some i :=
    fun a ha hb => R3.rootIdx_mono X (R3.before_lt X D.zeta_after).le (hR.input a ha hb)
  obtain ⟨hmain, hpre, hperm⟩ := batch_O_zk X hk (R3.hist_prefix X _) hA hin
  have hquot := batch_O_quot_zk X hk (R3.hist_prefix X _) hZ (hR.zeta 2 (Or.inr rfl))
  -- the `α` read off the `α` call's output
  have ho := outAt_chain X.ht X.hnc D.zeta.chain D.zeta.inT D.alpha.chain D.zeta_after
    D.alpha.last
  rw [D.alpha.flat] at ho
  have halpha : chalOf (outAt (X.hist D.zeta.x) D.zeta.bs
      (lenAlphaZk (batchDataZk (X.hist D.zeta.x) D.zeta.bs).k)) = (X.ch k).alpha.toK3 := by
    rw [hkB, show (X.sh k).numInst = (X.sh k).spec.zkAirs.length from rfl, ← R3.len_encA_zk X hk]
    exact (congrArg chalOf ho).trans ((chalOf_eq _ _).trans D.alpha_eq.symm)
  have hcongr : ∀ z : K3, ZetaRoundGoodZk (batchDataZk (X.hist D.zeta.x) D.zeta.bs).S
      ((batchDataZk (X.hist D.zeta.x) D.zeta.bs).O (X.hist D.zeta.x)).main
      ((batchDataZk (X.hist D.zeta.x) D.zeta.bs).O (X.hist D.zeta.x)).pre
      ((batchDataZk (X.hist D.zeta.x) D.zeta.bs).O (X.hist D.zeta.x)).perm
      (batchDataZk (X.hist D.zeta.x) D.zeta.bs).tau
      ((batchDataZk (X.hist D.zeta.x) D.zeta.bs).O (X.hist D.zeta.x)).quot
      (batchDataZk (X.hist D.zeta.x) D.zeta.bs).aL (batchDataZk (X.hist D.zeta.x) D.zeta.bs).bL
      (batchDataZk (X.hist D.zeta.x) D.zeta.bs).gamma
      (chalOf (outAt (X.hist D.zeta.x) D.zeta.bs
        (lenAlphaZk (batchDataZk (X.hist D.zeta.x) D.zeta.bs).k))) z ↔
      ZetaRoundGoodZk (X.sh k).rowShape (X.O k).main (X.O k).pre (X.O k).perm
        (X.sh k).terminalK3 (X.O k).quot (X.ch k).shared.alphaL.toK3 (X.ch k).shared.betaL.toK3
        (X.ch k).shared.gamma.toK3 (X.ch k).alpha.toK3 z := by
    intro z
    rw [hS, hmain, hpre, hperm, htau, hquot, haL, hbL, hg, halpha]
  have hguard : (badZetaZk (X.hist D.zeta.x) D.zeta.bs).card * 2 ^ 134 ≤
      Fintype.card K3 := by
    classical
    refine guard1_of_le (B' := univ.filter fun z : K3 => ¬ ZetaRoundGoodZk (X.sh k).rowShape
        (X.O k).main (X.O k).pre (X.O k).perm (X.sh k).terminalK3 (X.O k).quot
        (X.ch k).shared.alphaL.toK3 (X.ch k).shared.betaL.toK3 (X.ch k).shared.gamma.toK3
        (X.ch k).alpha.toK3 z) ?_
      (card_bad_zeta_round_zk (X.sh k).rowShape (w := (X.sh k).spec.withInput) rfl _ _ _ _ _ _ _
        _ _ (X.sh k).db (fun i _ => ZkShard.db_le_tdb_add_one _ i)
        (lowDegree_oraclesOfZk (X.C k) (X.sh k).spec.withInput (X.sh k).db _))
      ((round_margin_zk X.R.run X.R.checks).2 k hk).2
    intro z hz
    simp only [badZetaZk, mem_filter, mem_univ, true_and] at hz ⊢
    exact fun hg => hz ((hcongr z).2 hg)
  have hl : D.zeta.bs.flatten.length = lenZetaZk (bK D.zeta.bs.flatten 0) := by
    rw [hk0, D.zeta.flat]; exact R3.len_encZ_zk X hk
  have hnb : iterList X.π (X.π D.zeta.x) 42 ∉ roundChainsZk (X.hist D.zeta.x) D.zeta.bs :=
    (not_bad_zk X.ht X.hnc X.hc D.zeta.chain D.zeta.inT).2.1
  rw [roundChainsZk_zeta hns hb hl, mem_chal1Set_iff, ← D.zeta_eq] at hnb
  unfold guard1 at hnb
  rw [ite_eq_left hguard] at hnb
  simp only [badZetaZk, mem_filter, mem_univ, true_and, not_not] at hnb
  exact (hcongr _).1 hnb

/-- **The shared triple `(α_L, β_L, γ)` is good** (`logup_good` copy over `chal3Set`,
`mem_chal3Set_iff`, `guard3_eq_self`). -/
theorem shared_good_zk (X : CtxZk) (S : SharedCallZk X) (hR : SharedRootsBeforeZk X S) :
    SharedRoundGoodZk X.n (fun k => (X.sh k).rowShape) (fun k => (X.O k).main)
      (fun k => (X.O k).pre) X.R.run.shared.alphaL.toK3 X.R.run.shared.betaL.toK3
      X.R.run.shared.gamma.toK3 := by
  have hc := bindOK_of_checks X.R.run X.R.checks
  have hn61 := numShards_lt_zk X.R.run X.R.checks
  obtain ⟨-, hN, -, -, -⟩ := shared_decode_zk X.R.run.shards hc hn61
  set A := encSharedZk X.R.run.shards with hAdef
  have hn : X.R.run.shards.length = X.n := rfl
  -- binding `j` of `A` is shard `j`'s
  have hdata : ∀ j < X.n, bShapeZk A (sharedOffZk A j) = (X.sh j).rowShape ∧
      (sharedOZk (X.hist S.call.x) A j).main = (X.O j).main ∧
      (sharedOZk (X.hist S.call.x) A j).pre = (X.O j).pre := by
    intro j hj
    obtain ⟨P, R, e, hP⟩ := shared_split_zk X.R.run.shards hc hn61 hj
    have hsh : X.sh j = X.R.run.shards[j] := by
      show X.R.run.shards.getD j default = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact shared_data_zk X hj (by rw [hsh]; exact e) hP (R3.hist_prefix X _) (hR j hj)
  have hshared : IsSharedZk A := isSharedZk_encShared X.R.run.shards hc hn61
  have hcongr : ∀ x : K3 × K3 × K3, SharedRoundGoodZk (sharedN A)
      (fun j => bShapeZk A (sharedOffZk A j)) (fun j => (sharedOZk (X.hist S.call.x) A j).main)
      (fun j => (sharedOZk (X.hist S.call.x) A j).pre) x.1 x.2.1 x.2.2 ↔
      SharedRoundGoodZk X.n (fun k => (X.sh k).rowShape) (fun k => (X.O k).main)
        (fun k => (X.O k).pre) x.1 x.2.1 x.2.2 := by
    intro x
    rw [hN, hn]
    exact sharedRoundGoodZk_congr (fun k hk => hdata k hk) x.1 x.2.1 x.2.2
  -- the guard holds: at most `(logupNumerator + 1)·|K3|²` bad triples
  have hguard : guard3 (badSharedZk (X.hist S.call.x) A) = badSharedZk (X.hist S.call.x) A := by
    classical
    have hsub : badSharedZk (X.hist S.call.x) A ⊆ univ.filter fun x : K3 × K3 × K3 =>
        ¬ SharedRoundGoodZk X.n (fun k => (X.sh k).rowShape) (fun k => (X.O k).main)
          (fun k => (X.O k).pre) x.1 x.2.1 x.2.2 := by
      intro x hx
      simp only [badSharedZk, mem_filter, mem_univ, true_and] at hx ⊢
      exact fun hg => hx ((hcongr x).2 hg)
    exact guard3_eq_self ((card_le_card hsub).trans (card_bad_shared_round_zkAirs X.n
      (fun k => (X.sh k).rowShape) (fun k => (X.O k).main) (fun k => (X.O k).pre)
      (fun k _ => ⟨(X.sh k).spec.withInput, rfl⟩))) (round_margin_zk X.R.run X.R.checks).1
  -- the shared call is not bad
  have hnb : iterList X.π (X.π S.call.x) 42 ∉ roundChainsZk (X.hist S.call.x) S.call.bs :=
    (not_bad_zk X.ht X.hnc X.hc S.call.chain S.call.inT).2.1
  have hflat : S.call.bs.flatten = A := S.call.flat
  rw [roundChainsZk_shared (by rw [hflat]; exact hshared), hflat, mem_chal3Set_iff, ← S.eq1,
    ← S.eq2, ← S.eq3, hguard] at hnb
  simp only [badSharedZk, mem_filter, mem_univ, true_and, not_not] at hnb
  exact (hcongr (X.R.run.shared.alphaL.toK3, X.R.run.shared.betaL.toK3,
    X.R.run.shared.gamma.toK3)).1 hnb

end Verifier.V4.Zk
