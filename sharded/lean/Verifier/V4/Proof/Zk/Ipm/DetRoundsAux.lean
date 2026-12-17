import Verifier.V4.Proof.Zk.Ipm.DetDefs
import Verifier.V4.Proof.Zk.Ipm.DetBatch
import Verifier.V4.Proof.Ipm.DetLogUp

/-!
# The ZK rounds: the generic half

* (namespace `R3`) `not_bad_zk`: a challenge call of a ZK trace without a bad chain is not bad (`not_bad` over
  `chainBadZk`);
* the `CtxZk` helpers: `hist_prefix`, `hist_mono`, `before_lt`, `rootIdx_mono` (also used by
  the PCS half), `len_encA_zk`, `len_encZ_zk` (the absorbed lengths at `α`, `ζ`),
  `batch_kind_zk` (a list extending `X.encA k` is a batch transcript of `k`'s instance count);
* `roundChainsZk_alpha`, `roundChainsZk_zeta`, `roundChainsZk_shared`: the branches of
  `roundChainsZk` at the `α`, `ζ` and cross-shard calls;
* `lowDegree_oraclesOfZk`: the canonical decodings at the LDE height `db i + 1` have degree
  `≤ 2^{db i}` (copy of `lowDegree_oraclesOf`).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm Verifier Verifier.V4 OracleComp Finset

/-! Local helpers live in the namespace `Zk.R3`. -/

namespace R3

variable {π : Equiv.Perm St12}

/-- **A challenge call of a ZK trace without a bad chain is not bad** (`not_bad`). -/
theorem not_bad_zk {t : Hist 6} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
    (hc : ¬ HitsChainBad 42 chainBadZk π t) {xs0 : List St12} {x : St12} {bs0 : List (List Fp)}
    (hd : DChain π xs0 x bs0) (hin : ∀ y ∈ xs0 ++ [x], y ∈ t.map inp) :
    absorbedBlocks (t.take (firstIdx t x)) x = some bs0 ∧
      iterList π (π x) 42 ∉ roundChainsZk (t.take (firstIdx t x)) bs0 ∧
      iterList π (π x) 42 ∉ queryChainsZk (t.take (firstIdx t x)) bs0 := by
  obtain ⟨hlt, hget, hfr, -, hab⟩ := duplex_timing ht hnc hd hin
  have hget' : t[firstIdx t x] = (.fwd x, π x) := by
    rw [List.getElem?_eq_some_iff] at hget
    exact hget.2
  have key : iterList π (π x) 42 ∉ chainBadZk (t.take (firstIdx t x)) (.fwd x) := by
    intro hm
    exact hc ⟨firstIdx t x, hlt, ⟨x, by rw [hget']⟩, by rw [hget']; exact hfr,
      by rw [hget']; exact hm⟩
  unfold chainBadZk at key
  simp only [hab, Finset.mem_union, not_or] at key
  exact ⟨hab, key⟩

section Ctx

variable (X : CtxZk)

theorem hist_prefix (x : St12) : X.hist x <+: X.t := List.take_prefix _ _

theorem hist_mono {x y : St12} (h : firstIdx X.t x ≤ firstIdx X.t y) : X.hist x <+: X.hist y :=
  List.take_prefix_take_left h

/-- An earlier call of a chain first occurs earlier. -/
theorem before_lt {A₁ A₂ : List Fp} {c₁ : Call X.π X.t A₁} {c₂ : Call X.π X.t A₂}
    (h : c₁.Before c₂) : firstIdx X.t c₁.x < firstIdx X.t c₂.x := by
  have hmem : c₁.x ∈ c₂.xs := h.subset (List.mem_append_right _ (List.mem_singleton_self _))
  exact (duplex_timing X.ht X.hnc c₂.chain c₂.inT).2.2.2.1 _ hmem

/-- A root created before an earlier call is created before a later one. -/
theorem rootIdx_mono {x y : St12} (h : firstIdx X.t x ≤ firstIdx X.t y) {root : Blk 6}
    (hr : ∃ i, rootIdx (X.hist x) root = some i) : ∃ i, rootIdx (X.hist y) root = some i := by
  obtain ⟨i, hi⟩ := hr
  exact ⟨i, rootIdx_prefix (hist_mono X h) hi⟩

end Ctx

/-- The absorbed list of shard `k`'s `α` call has length `lenAlphaZk`. -/
theorem len_encA_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) :
    (X.encA k).length = lenAlphaZk (X.sh k).spec.zkAirs.length := by
  obtain ⟨hS, hco, hpre⟩ := X.shard_pair hk
  obtain ⟨hc, -, hp, -⟩ := commits_one_zk hco
  obtain ⟨hts, hsome⟩ := terms_zk hS
  rw [X.encA_eq]
  exact len_encPreAlphaZk (X.sh k) X.R.run.shared hc hpre hp hts hsome

/-- … of its `ζ` call `lenZetaZk` (the quotient and randomization roots). -/
theorem len_encZ_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) :
    (X.encZ k).length = lenZetaZk (X.sh k).spec.zkAirs.length := by
  obtain ⟨-, hco, -⟩ := X.shard_pair hk
  obtain ⟨-, hq, -, hrc⟩ := commits_one_zk hco
  unfold CtxZk.encZ
  rw [List.length_append, List.length_append, R3.len_encA_zk X hk, encCommit_one hq,
    encCommit_one hrc]
  rfl

/-- **The kind of a ZK shard's batch transcript**: at a call whose absorbed list extends
`X.encA k`, the binding names four or five instances, so the list is a batch transcript, not a
cross-shard one. -/
theorem batch_kind_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) {bs : List (List Fp)}
    (hA : X.encA k <+: bs.flatten) :
    bK bs.flatten 0 = (X.sh k).spec.zkAirs.length ∧ ¬ IsSharedZk bs.flatten ∧
      IsBatch bs.flatten := by
  have hk0 : bK bs.flatten 0 = (X.sh k).spec.zkAirs.length :=
    (batch_fields_zk X hk [] hA).2.1
  have h45 : bK bs.flatten 0 = 4 ∨ bK bs.flatten 0 = 5 := by
    rw [hk0, zkAirs_length_eq]; split <;> simp
  refine ⟨hk0, fun hsh => ?_, h45⟩
  have : bK bs.flatten 0 = shardTag := by
    unfold bK; rw [hsh.1]; exact val_small (by unfold shardTag; norm_num)
  rw [this] at h45; unfold shardTag at h45; omega

/-- The round chains at a ZK batch transcript of length `lenAlphaZk`. -/
theorem roundChainsZk_alpha {h : Hist 6} {bs : List (List Fp)} (hs : ¬ IsSharedZk bs.flatten)
    (hb : IsBatch bs.flatten) (hl : bs.flatten.length = lenAlphaZk (bK bs.flatten 0)) :
    roundChainsZk h bs = chal1Set (badAlphaZk h bs) := by
  unfold roundChainsZk; simp only [ite_eq_right hs, ite_eq_left hb, ite_eq_left hl]

/-- The round chains at a ZK batch transcript of length `lenZetaZk`. -/
theorem roundChainsZk_zeta {h : Hist 6} {bs : List (List Fp)} (hs : ¬ IsSharedZk bs.flatten)
    (hb : IsBatch bs.flatten) (hl : bs.flatten.length = lenZetaZk (bK bs.flatten 0)) :
    roundChainsZk h bs = chal1Set (badZetaZk h bs) := by
  have hne : bs.flatten.length ≠ lenAlphaZk (bK bs.flatten 0) := by
    rw [hl]; unfold lenZetaZk; omega
  unfold roundChainsZk
  simp only [ite_eq_right hs, ite_eq_left hb, ite_eq_right hne, ite_eq_left hl]

/-- The round chains of a ZK cross-shard transcript. -/
theorem roundChainsZk_shared {h : Hist 6} {bs : List (List Fp)} (hs : IsSharedZk bs.flatten) :
    roundChainsZk h bs = chal3Set (badSharedZk h bs.flatten) := by
  unfold roundChainsZk; simp only [ite_eq_left hs]

end R3

/-- **The ZK canonical decodings are of low degree**: decoded at the LDE log-height `db i + 1`,
every committed polynomial has degree `≤ 2^{db i}` (`lowDegree_oraclesOf`). -/
theorem lowDegree_oraclesOfZk (C : Committed) (w : Bool) (db : ℕ → ℕ) (m : ℕ) :
    LowDegree m db (oraclesOfZk C w db) where
  main i _ c := by
    have := decCol_natDegree (colFun (C.input 1 i) (db i + 1) c) (db i + 1)
    show (decCol _ _).natDegree ≤ _
    simpa using this
  pre i _ c := by
    show (if w then decAt C 3 i c (db i + 1) else 0).natDegree ≤ _
    split
    · have := decCol_natDegree (colFun (C.input 3 i) (db i + 1) c) (db i + 1)
      show (decCol _ _).natDegree ≤ _
      simpa using this
    · simp
  perm i _ c := by
    have := decCol_natDegree (colFun (C.input (permRoundZk w) i) (db i + 1) c) (db i + 1)
    show (decCol _ _).natDegree ≤ _
    simpa using this
  quot i _ ch c := by
    have := decCol_natDegree (colFun (C.input 2 (zkNumChunks * i + ch)) (db i + 1) c) (db i + 1)
    show (decCol _ _).natDegree ≤ _
    simpa using this

end Verifier.V4.Zk
