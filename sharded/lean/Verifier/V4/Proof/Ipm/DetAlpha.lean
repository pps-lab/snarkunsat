import Verifier.V4.Proof.Ipm.DetBatch

/-!
# Det step: each shard's `α` is good (`alpha_good`)

The `α` call `D.alpha` of shard `k` is not bad (`not_bad`,
`NotBad.lean`, with `X.ht X.hnc X.hc`): its chain `iterList π (π x) 42` is not in
`roundChains (X.hist x) bs`.  Its absorbed list `A = X.encA k` is a batch transcript (`bK A 0 ∈
{4, 5}`, not `IsShared`: `rd A 0 = 4` or `5` `≠ shardTag`, `val_small`) of length `lenAlpha k`
(`len_encPreAlpha`), so `roundChains = chal1Set (badAlpha h bs)` and (`mem_chal1Set_iff`,
`D.alpha_eq`) `α ∉ guard1 (badAlpha h bs)`.  The batch data is the shard's (`batch_fields`,
`batch_O` with the roots `hR.input`, `DetBatch.lean`), so `badAlpha h bs` is the set of `a`
with `¬ AlphaRoundGood` for shard `k`'s data, of size `≤ alphaNumerator` (`card_bad_alpha_round`),
within the guard by `round_margin` (`Counting.lean`; `X.R.checks`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Finset

/-- **The kind of a shard's batch transcript**: at a call whose absorbed list extends
`X.encA k`, the binding names the shard's instance count (four or five), so the list is a batch
transcript, not a cross-shard one, and `X.encA k` has length `lenAlpha`. -/
theorem batch_kind (X : Ctx) {k : ℕ} (hk : k < X.n) {bs : List (List Fp)}
    (hA : X.encA k <+: bs.flatten) :
    bK bs.flatten 0 = (X.sh k).spec.airs.length ∧ ¬ IsShared bs.flatten ∧ IsBatch bs.flatten ∧
      (X.encA k).length = lenAlpha (bK bs.flatten 0) := by
  have hS := X.shape hk
  have hco := X.commits hk
  have F := shapeFacts_of hS
  have hk0 : bK bs.flatten 0 = (X.sh k).spec.airs.length := (batch_fields X hk [] hA).2.1
  have h45 : bK bs.flatten 0 = 4 ∨ bK bs.flatten 0 = 5 := by
    rw [hk0]; unfold ShardSpec.airs; rw [shardAirs_length]; split <;> simp
  refine ⟨hk0, fun hsh => ?_, h45, ?_⟩
  · have : bK bs.flatten 0 = shardTag := by
      unfold bK; rw [hsh.1]; exact val_small (by unfold shardTag; norm_num)
    rw [this] at h45; unfold shardTag at h45; omega
  · rw [hk0]
    exact len_encPreAlpha (X.sh k) X.R.shared (main_size hco) (perm_size hco) F.term_size
      (terms_some hS)

/-- The round chains at a batch transcript of length `lenAlpha`. -/
theorem roundChains_alpha {h : Hist 6} {bs : List (List Fp)} (hs : ¬ IsShared bs.flatten)
    (hb : IsBatch bs.flatten) (hl : bs.flatten.length = lenAlpha (bK bs.flatten 0)) :
    roundChains h bs = chal1Set (badAlpha h bs) := by
  unfold roundChains; simp only [ite_eq_right hs, ite_eq_left hb, ite_eq_left hl]

/-- **Shard `k`'s constraint-batching challenge is good** for its committed polynomials. -/
theorem alpha_good (X : Ctx) {k : ℕ} (hk : k < X.n) (D : ShardCalls X k)
    (hR : RootsBefore X k D) :
    AlphaRoundGood (X.sh k).shape (X.O k).main (X.O k).pre (X.O k).perm (X.sh k).terminalK3
      (X.ch k).alphaL.toK3 (X.ch k).betaL.toK3 (X.ch k).alpha.toK3 := by
  have hA : X.encA k <+: D.alpha.bs.flatten := by rw [D.alpha.flat]
  obtain ⟨-, hns, hb, hl⟩ := batch_kind X hk hA
  obtain ⟨-, -, hS, haL, hbL, htau, -⟩ := batch_fields X hk (X.hist D.alpha.x) hA
  obtain ⟨hmain, hpre, hperm⟩ := batch_O X hk (X.hist_prefix _) hA hR.input
  have hcongr : ∀ a : K3, AlphaRoundGood (batchData (X.hist D.alpha.x) D.alpha.bs).S
      ((batchData (X.hist D.alpha.x) D.alpha.bs).O (X.hist D.alpha.x)).main
      ((batchData (X.hist D.alpha.x) D.alpha.bs).O (X.hist D.alpha.x)).pre
      ((batchData (X.hist D.alpha.x) D.alpha.bs).O (X.hist D.alpha.x)).perm
      (batchData (X.hist D.alpha.x) D.alpha.bs).tau (batchData (X.hist D.alpha.x) D.alpha.bs).aL
      (batchData (X.hist D.alpha.x) D.alpha.bs).bL a ↔
      AlphaRoundGood (X.sh k).shape (X.O k).main (X.O k).pre (X.O k).perm (X.sh k).terminalK3
        (X.ch k).alphaL.toK3 (X.ch k).betaL.toK3 a := by
    intro a
    rw [hS, hmain, hpre, hperm, htau, haL, hbL]
  -- the guard holds: at most `alphaNumerator` bad values, `alphaNumerator · 2^134 < |K3|`
  have hguard : (badAlpha (X.hist D.alpha.x) D.alpha.bs).card * 2 ^ 134 ≤ Fintype.card K3 := by
    classical
    have hsub : badAlpha (X.hist D.alpha.x) D.alpha.bs ⊆ univ.filter fun a : K3 =>
        ¬ AlphaRoundGood (X.sh k).shape (X.O k).main (X.O k).pre (X.O k).perm
          (X.sh k).terminalK3 (X.ch k).alphaL.toK3 (X.ch k).betaL.toK3 a := by
      intro a ha
      simp only [badAlpha, mem_filter, mem_univ, true_and] at ha ⊢
      exact fun hg => ha ((hcongr a).2 hg)
    have hB := (card_le_card hsub).trans (card_bad_alpha_round (X.sh k).shape (X.O k).main
      (X.O k).pre (X.O k).perm (X.sh k).terminalK3 (X.ch k).alphaL.toK3 (X.ch k).betaL.toK3)
    have hm : alphaNumerator (X.sh k).shape * 2 ^ 134 < Fintype.card K3 :=
      ((round_margin X.R.run X.R.checks).2 k hk).1
    generalize alphaNumerator (X.sh k).shape = N at hB hm
    generalize (badAlpha (X.hist D.alpha.x) D.alpha.bs).card = b at hB ⊢
    generalize Fintype.card K3 = q at hm ⊢
    calc b * 2 ^ 134 ≤ N * 2 ^ 134 := Nat.mul_le_mul_right _ hB
      _ ≤ q := hm.le
  -- the `α` call is not bad
  have hnb : iterList X.π (X.π D.alpha.x) 42 ∉ roundChains (X.hist D.alpha.x) D.alpha.bs :=
    (not_bad X.ht X.hnc X.hc D.alpha.chain D.alpha.inT).2.1
  rw [roundChains_alpha hns hb (by rw [D.alpha.flat] at hl ⊢; exact hl), mem_chal1Set_iff,
    ← D.alpha_eq] at hnb
  unfold guard1 at hnb
  rw [ite_eq_left hguard] at hnb
  simp only [badAlpha, mem_filter, mem_univ, true_and, not_not] at hnb
  exact (hcongr _).1 hnb

end Verifier.V4.Ipm
