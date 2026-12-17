import Verifier.V4.Proof.Ipm.DetAlpha

/-!
# Det step: each shard's `ζ` is good (`zeta_good`)

As `alpha_good` (`DetAlpha.lean`), at the `ζ` call `D.zeta`
(absorbed length `lenZeta k = lenAlpha k + 6`): `roundChains = chal1Set (badZeta h bs)`.  The
`α` that `badZeta` reads, `chalOf (outAt h bs (lenAlpha k))`, is the shard's `α`
(`outAt_chain`, `RoundData.lean`, with `D.zeta_after`, `D.alpha.last`; `chalOf_eq`,
`D.alpha_eq`).  The committed polynomials are the shard's (`batch_O`, `batch_O_quot`, with
`hR.input` moved from `α` to `ζ` by `Ctx.rootIdx_mono`/`Ctx.before_lt`, and `hR.quot`).  The
guard: `card_bad_zeta_round` (needs `LowDegree` — `lowDegree_oraclesOf`, `DetDefs.lean` — and
`S.airs = shardAirs w`) and `round_margin`.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Finset

/-- The round chains at a batch transcript of length `lenZeta`. -/
theorem roundChains_zeta {h : Hist 6} {bs : List (List Fp)} (hs : ¬ IsShared bs.flatten)
    (hb : IsBatch bs.flatten) (hl : bs.flatten.length = lenZeta (bK bs.flatten 0)) :
    roundChains h bs = chal1Set (badZeta h bs) := by
  have hne : bs.flatten.length ≠ lenAlpha (bK bs.flatten 0) := by
    rw [hl]; unfold lenZeta; omega
  unfold roundChains; simp only [ite_eq_right hs, ite_eq_left hb, ite_eq_right hne, ite_eq_left hl]

/-- **Shard `k`'s out-of-domain point is good** for its committed polynomials. -/
theorem zeta_good (X : Ctx) {k : ℕ} (hk : k < X.n) (D : ShardCalls X k)
    (hR : RootsBefore X k D) :
    ZetaRoundGood (X.sh k).shape (X.O k).main (X.O k).pre (X.O k).perm (X.sh k).terminalK3
      (X.O k).quot (X.ch k).alphaL.toK3 (X.ch k).betaL.toK3 (X.ch k).alpha.toK3
      (X.ch k).zeta.toK3 := by
  have hZ : X.encZ k <+: D.zeta.bs.flatten := by rw [D.zeta.flat]
  have hA : X.encA k <+: D.zeta.bs.flatten := (List.prefix_append _ _).trans hZ
  obtain ⟨hk0, hns, hb, hlA⟩ := batch_kind X hk hA
  obtain ⟨-, hkB, hS, haL, hbL, htau, -⟩ := batch_fields X hk (X.hist D.zeta.x) hA
  -- the input roots, created before `α`, are created before `ζ`
  have hin : ∀ a < 4, a ≠ 1 →
      ∃ i, rootIdx (X.hist D.zeta.x) (rootOf ((X.OC k).getD a default).commit) = some i :=
    fun a ha h1 => X.rootIdx_mono (X.before_lt D.zeta_after).le (hR.input a ha h1)
  obtain ⟨hmain, hpre, hperm⟩ := batch_O X hk (X.hist_prefix _) hA hin
  have hquot := batch_O_quot X hk (X.hist_prefix _) hZ hR.quot
  -- the `α` read off the `α` call's output
  have ho := outAt_chain X.ht X.hnc D.zeta.chain D.zeta.inT D.alpha.chain D.zeta_after D.alpha.last
  rw [D.alpha.flat] at ho
  have halpha : chalOf (outAt (X.hist D.zeta.x) D.zeta.bs
      (lenAlpha (batchData (X.hist D.zeta.x) D.zeta.bs).k)) = (X.ch k).alpha.toK3 := by
    rw [hkB, ← hk0, ← hlA]
    exact (congrArg chalOf ho).trans ((chalOf_eq _ _).trans D.alpha_eq.symm)
  have hcongr : ∀ z : K3, ZetaRoundGood (batchData (X.hist D.zeta.x) D.zeta.bs).S
      ((batchData (X.hist D.zeta.x) D.zeta.bs).O (X.hist D.zeta.x)).main
      ((batchData (X.hist D.zeta.x) D.zeta.bs).O (X.hist D.zeta.x)).pre
      ((batchData (X.hist D.zeta.x) D.zeta.bs).O (X.hist D.zeta.x)).perm
      (batchData (X.hist D.zeta.x) D.zeta.bs).tau
      ((batchData (X.hist D.zeta.x) D.zeta.bs).O (X.hist D.zeta.x)).quot
      (batchData (X.hist D.zeta.x) D.zeta.bs).aL (batchData (X.hist D.zeta.x) D.zeta.bs).bL
      (chalOf (outAt (X.hist D.zeta.x) D.zeta.bs
        (lenAlpha (batchData (X.hist D.zeta.x) D.zeta.bs).k))) z ↔
      ZetaRoundGood (X.sh k).shape (X.O k).main (X.O k).pre (X.O k).perm (X.sh k).terminalK3
        (X.O k).quot (X.ch k).alphaL.toK3 (X.ch k).betaL.toK3 (X.ch k).alpha.toK3 z := by
    intro z
    rw [hS, hmain, hpre, hperm, htau, hquot, haL, hbL, halpha]
  -- the guard holds: at most `zetaNumerator` bad values, `zetaNumerator · 2^134 < |K3|`
  have hguard : (badZeta (X.hist D.zeta.x) D.zeta.bs).card * 2 ^ 134 ≤ Fintype.card K3 := by
    classical
    have hsub : badZeta (X.hist D.zeta.x) D.zeta.bs ⊆ univ.filter fun z : K3 =>
        ¬ ZetaRoundGood (X.sh k).shape (X.O k).main (X.O k).pre (X.O k).perm
          (X.sh k).terminalK3 (X.O k).quot (X.ch k).alphaL.toK3 (X.ch k).betaL.toK3
          (X.ch k).alpha.toK3 z := by
      intro z hz
      simp only [badZeta, mem_filter, mem_univ, true_and] at hz ⊢
      exact fun hg => hz ((hcongr z).2 hg)
    have hB := (card_le_card hsub).trans (card_bad_zeta_round (X.sh k).shape
      (w := (X.sh k).spec.withInput) rfl (X.O k).main (X.O k).pre (X.O k).perm
      (X.sh k).terminalK3 (X.O k).quot (X.ch k).alphaL.toK3 (X.ch k).betaL.toK3
      (X.ch k).alpha.toK3
      (lowDegree_oraclesOf (X.C k) (X.sh k).spec.withInput (X.sh k).shape.db _))
    have hm : zetaNumerator (X.sh k).shape * 2 ^ 134 < Fintype.card K3 :=
      ((round_margin X.R.run X.R.checks).2 k hk).2
    generalize zetaNumerator (X.sh k).shape = N at hB hm
    generalize (badZeta (X.hist D.zeta.x) D.zeta.bs).card = b at hB ⊢
    generalize Fintype.card K3 = q at hm ⊢
    calc b * 2 ^ 134 ≤ N * 2 ^ 134 := Nat.mul_le_mul_right _ hB
      _ ≤ q := hm.le
  -- the `ζ` call is not bad
  have hl : D.zeta.bs.flatten.length = lenZeta (bK D.zeta.bs.flatten 0) := by
    have hq := quot_size (X.commits hk)
    have hc6 : (encCommit (X.sh k).proof.quotientCommit).length = 6 := by
      unfold encCommit
      rw [length_flatMap_uniform _ (fun d => length_digest d)]
      simp [hq]
    have e : D.zeta.bs.flatten.length = (X.encA k).length + 6 := by
      rw [D.zeta.flat]; unfold Ctx.encZ; rw [List.length_append, hc6]
    rw [e, hlA]; rfl
  have hnb : iterList X.π (X.π D.zeta.x) 42 ∉ roundChains (X.hist D.zeta.x) D.zeta.bs :=
    (not_bad X.ht X.hnc X.hc D.zeta.chain D.zeta.inT).2.1
  rw [roundChains_zeta hns hb hl, mem_chal1Set_iff, ← D.zeta_eq] at hnb
  unfold guard1 at hnb
  rw [ite_eq_left hguard] at hnb
  simp only [badZeta, mem_filter, mem_univ, true_and, not_not] at hnb
  exact (hcongr _).1 hnb

end Verifier.V4.Ipm
