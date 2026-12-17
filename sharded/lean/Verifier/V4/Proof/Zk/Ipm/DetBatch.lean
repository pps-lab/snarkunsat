import Verifier.V4.Proof.Zk.Ipm.Claims
import Verifier.V4.Proof.Zk.Ipm.DecodeShared
import Verifier.V4.Proof.Zk.Pcs.Det

/-!
# Det step: the ZK batch data at a call of a shard's chain is the shard's

The ZK analogue of `V4/Proof/Ipm/DecodeBatch.lean` and `DetBatch.lean`.  At any call whose
absorbed elements start with ZK shard `k`'s pre-`α` transcript (`X.encA k`), the data
`batchDataZk h bs` reads off the absorbed list is shard `k`'s: kind, instance count, row
shape, extended heights, shared triple `(α_L, β_L, γ)`, terminals and the roots absorbed
before `α` (main, `com_F`, permutation; `batch_fields_zk`); after `ζ` (`X.encZ k`) also the
random and quotient roots (`batch_root_zk`).  With those roots created before `h`, the
committed rows it extracts are `X.C k`'s (`batch_input_zk`), hence its committed polynomials
are `X.O k`'s (`batch_O_zk`, `batch_O_quot_zk`).  For the cross-shard transcript:
`shared_data_zk` (shape and main/preprocessed polynomials of binding `j`).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm Verifier Verifier.V4
  OracleComp

/-! ## Decoding a ZK shard's transcript -/

theorem encCommit_one_zk {cm : Array Digest} (h : cm.size = 1) :
    encCommit cm = (cm[0]'(by omega)).toList.map FE.toF := encCommit_one h

section Batch

variable (sh : ZkShard) (p : ZkShared) (rest : List Fp) (hc : sh.proof.mainCommit.size = 1)
  (hpre : sh.preRoot.isSome = sh.spec.withInput)

/-- The tail of `encPreAlphaZk` after the binding. -/
def tailZk : List Fp :=
  encEF p.alphaL ++ (encEF p.betaL ++ (encEF p.gamma ++
    (encCommit (sh.proof.permutationCommit.getD #[]) ++
      sh.proof.lookupTerminals.toList.flatMap encTerm)))

theorem encPreAlphaZk_eq :
    encPreAlphaZk sh p = encBindingZk sh.spec sh.proof sh.preRoot ++ tailZk sh p := by
  unfold encPreAlphaZk tailZk; simp [List.append_assoc]

include hc hpre

theorem len_bindZk :
    (encBindingZk sh.spec sh.proof sh.preRoot).length = bindLenZk sh.spec.zkAirs.length :=
  length_encBindingZk _ _ _ hc hpre

theorem efAt_aL_zk :
    efAt (encPreAlphaZk sh p ++ rest) (bindLenZk sh.spec.zkAirs.length) = p.alphaL.toK3 := by
  rw [encPreAlphaZk_eq, ← len_bindZk sh hc hpre, List.append_assoc,
    show (encBindingZk sh.spec sh.proof sh.preRoot).length =
      (encBindingZk sh.spec sh.proof sh.preRoot).length + 0 from rfl, efAt_append, tailZk,
    List.append_assoc, efAt_encEF]

theorem efAt_bL_zk :
    efAt (encPreAlphaZk sh p ++ rest) (bindLenZk sh.spec.zkAirs.length + 3) = p.betaL.toK3 := by
  rw [encPreAlphaZk_eq, ← len_bindZk sh hc hpre, List.append_assoc, efAt_append, tailZk,
    List.append_assoc, show 3 = (encEF p.alphaL).length + 0 from rfl, efAt_append,
    List.append_assoc, efAt_encEF]

theorem efAt_gamma_zk :
    efAt (encPreAlphaZk sh p ++ rest) (bindLenZk sh.spec.zkAirs.length + 6) = p.gamma.toK3 := by
  rw [encPreAlphaZk_eq, ← len_bindZk sh hc hpre, List.append_assoc, efAt_append, tailZk,
    show 6 = (encEF p.alphaL).length + ((encEF p.betaL).length + 0) from rfl]
  simp only [List.append_assoc]
  rw [efAt_append, efAt_append, efAt_encEF]

theorem blkAt_perm_zk (hp : (sh.proof.permutationCommit.getD #[]).size = 1) :
    blkAt (encPreAlphaZk sh p ++ rest) (bindLenZk sh.spec.zkAirs.length + 9) =
      digestBlk ((sh.proof.permutationCommit.getD #[])[0]'(by omega)) := by
  rw [encPreAlphaZk_eq, ← len_bindZk sh hc hpre, List.append_assoc, blkAt_append, tailZk,
    show 9 = (encEF p.alphaL).length + ((encEF p.betaL).length + ((encEF p.gamma).length + 0))
      from rfl]
  simp only [List.append_assoc]
  rw [blkAt_append, blkAt_append, blkAt_append, encCommit_one hp, blkAt_digest]

variable (hp : (sh.proof.permutationCommit.getD #[]).size = 1)
  (hts : sh.proof.lookupTerminals.size = sh.spec.zkAirs.length)
  (hsome : ∀ t ∈ sh.proof.lookupTerminals.toList, t.isSome)
include hp hts hsome

theorem len_encPreAlphaZk : (encPreAlphaZk sh p).length = lenAlphaZk sh.spec.zkAirs.length := by
  rw [encPreAlphaZk_eq, tailZk, terms_flat _ hsome]
  have hpc : (encCommit (sh.proof.permutationCommit.getD #[])).length = 6 := by
    rw [encCommit_one hp]; rfl
  simp only [List.length_append, len_bindZk sh hc hpre, length_encEF, hpc,
    length_flatMap_uniform _ (fun t : Option EF3 => length_encEF (t.getD EF3.zero)),
    Array.length_toList, hts]
  unfold lenAlphaZk; ring

theorem efAt_tau_zk {i : ℕ} (hi : i < sh.spec.zkAirs.length) :
    efAt (encPreAlphaZk sh p ++ rest) (bindLenZk sh.spec.zkAirs.length + 15 + 3 * i) =
      sh.terminalK3 i := by
  have hpc : (encCommit (sh.proof.permutationCommit.getD #[])).length = 6 := by
    rw [encCommit_one hp]; rfl
  rw [encPreAlphaZk_eq, tailZk, terms_flat _ hsome, ← len_bindZk sh hc hpre, show
      (encBindingZk sh.spec sh.proof sh.preRoot).length + 15 + 3 * i =
        (encBindingZk sh.spec sh.proof sh.preRoot).length + ((encEF p.alphaL).length +
          ((encEF p.betaL).length + ((encEF p.gamma).length +
          ((encCommit (sh.proof.permutationCommit.getD #[])).length + 3 * i)))) by
        rw [hpc]; simp [length_encEF]; ring]
  simp only [List.append_assoc]
  rw [efAt_append, efAt_append, efAt_append, efAt_append, efAt_append]
  unfold ZkShard.terminalK3
  apply efAt_of_rd
  intro j hj
  have hi' : i < sh.proof.lookupTerminals.toList.length := by simpa [hts] using hi
  rw [rd_append_left (by
    rw [length_flatMap_uniform _ (fun t : Option EF3 => length_encEF (t.getD EF3.zero))]
    simp only [Array.length_toList] at hi' ⊢; omega)]
  rw [rd_flatMap _ (fun t : Option EF3 => length_encEF (t.getD EF3.zero)) _ i j hi' hj]
  rw [getElem!_pos sh.proof.lookupTerminals i (by simpa using hi')]
  simp

end Batch

/-- The roots `batchDataZk` reads, by round. -/
theorem batchDataZk_roots (h : Hist 6) (bs : List (List Fp)) (a : ℕ) :
    (batchDataZk h bs).roots a =
      if a = 0 then blkAt bs.flatten (lenAlphaZk (bK bs.flatten 0) + 6)
      else if a = 1 then bMainZk bs.flatten 0
      else if a = 2 then blkAt bs.flatten (lenAlphaZk (bK bs.flatten 0))
      else if a = 3 ∧ bW bs.flatten 0 = true then bPreZk bs.flatten 0
      else blkAt bs.flatten (bindLenZk (bK bs.flatten 0) + 9) := rfl

section BatchData

variable (sh : ZkShard) (p : ZkShared) (rest : List Fp) (hc : sh.proof.mainCommit.size = 1)
  (hpre : sh.preRoot.isSome = sh.spec.withInput)
  (h : Hist 6) (bs : List (List Fp)) (hbs : bs.flatten = encPreAlphaZk sh p ++ rest)
include hc hbs

omit hc in
theorem flat_bindZk : bs.flatten = [] ++ (encBindingZk sh.spec sh.proof sh.preRoot ++
    (tailZk sh p ++ rest)) := by
  rw [hbs, encPreAlphaZk_eq]; simp [List.append_assoc]

theorem bd_k_zk : (batchDataZk h bs).k = sh.spec.zkAirs.length := by
  show bK bs.flatten 0 = _
  rw [flat_bindZk sh p rest bs hbs]
  exact bK_bindZk [] _ _ _ _ hc

theorem bd_w_zk : (batchDataZk h bs).w = sh.spec.withInput := by
  show bW bs.flatten 0 = _
  rw [flat_bindZk sh p rest bs hbs]
  exact bW_bindZk [] _ _ _ _ hc

theorem bd_db_zk (hdb : sh.proof.degreeBits.size = sh.spec.zkAirs.length)
    (hle : ∀ i < sh.spec.zkAirs.length, sh.proof.degreeBits[i]! + 1 ≤ 32) :
    (batchDataZk h bs).db = sh.db := by
  show bDbZk bs.flatten 0 = _
  rw [flat_bindZk sh p rest bs hbs]
  exact bDbZk_bind [] _ _ _ _ hc hdb hle

theorem bd_S_zk (hdb : sh.proof.degreeBits.size = sh.spec.zkAirs.length)
    (hle : ∀ i < sh.spec.zkAirs.length, sh.proof.degreeBits[i]! + 1 ≤ 32) :
    (batchDataZk h bs).S = sh.rowShape := by
  show bShapeZk bs.flatten 0 = _
  rw [flat_bindZk sh p rest bs hbs]
  exact bShapeZk_bind [] _ sh hc hdb hle

include hpre

theorem bd_aL_zk : (batchDataZk h bs).aL = p.alphaL.toK3 := by
  show efAt bs.flatten (bindLenZk (bK bs.flatten 0)) = _
  rw [show bK bs.flatten 0 = sh.spec.zkAirs.length from bd_k_zk sh p rest hc h bs hbs, hbs]
  exact efAt_aL_zk sh p rest hc hpre

theorem bd_bL_zk : (batchDataZk h bs).bL = p.betaL.toK3 := by
  show efAt bs.flatten (bindLenZk (bK bs.flatten 0) + 3) = _
  rw [show bK bs.flatten 0 = sh.spec.zkAirs.length from bd_k_zk sh p rest hc h bs hbs, hbs]
  exact efAt_bL_zk sh p rest hc hpre

theorem bd_gamma_zk : (batchDataZk h bs).gamma = p.gamma.toK3 := by
  show efAt bs.flatten (bindLenZk (bK bs.flatten 0) + 6) = _
  rw [show bK bs.flatten 0 = sh.spec.zkAirs.length from bd_k_zk sh p rest hc h bs hbs, hbs]
  exact efAt_gamma_zk sh p rest hc hpre

theorem bd_tau_zk (hp : (sh.proof.permutationCommit.getD #[]).size = 1)
    (hts : sh.proof.lookupTerminals.size = sh.spec.zkAirs.length)
    (hsome : ∀ t ∈ sh.proof.lookupTerminals.toList, t.isSome) :
    (batchDataZk h bs).tau = sh.terminalK3 := by
  funext i
  show (if i < bK bs.flatten 0 then efAt bs.flatten (bindLenZk (bK bs.flatten 0) + 15 + 3 * i)
    else 0) = _
  rw [show bK bs.flatten 0 = sh.spec.zkAirs.length from bd_k_zk sh p rest hc h bs hbs]
  split_ifs with hi
  · rw [hbs]; exact efAt_tau_zk sh p rest hc hpre hp hts hsome hi
  · unfold ZkShard.terminalK3
    rw [getElem!_neg sh.proof.lookupTerminals i (by omega)]
    exact EF3.toK3_zero.symm

omit hpre in
theorem bd_root1_zk : (batchDataZk h bs).roots 1 = digestBlk (sh.proof.mainCommit[0]'(by omega)) := by
  show bMainZk bs.flatten 0 = _
  rw [flat_bindZk sh p rest bs hbs]
  exact bMainZk_bind [] _ sh.spec sh.proof sh.preRoot hc

theorem bd_root3_zk {d : Digest} (hd : sh.preRoot = some d) :
    (batchDataZk h bs).roots 3 = digestBlk d := by
  rw [hd] at hpre
  have hw : bW bs.flatten 0 = true := by
    rw [show bW bs.flatten 0 = sh.spec.withInput from bd_w_zk sh p rest hc h bs hbs]
    simpa using hpre.symm
  rw [batchDataZk_roots]
  simp only [hw, and_true, ite_true, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
    show (3 : ℕ) ≠ 2 by omega, ite_false]
  have := bPreZk_bind [] (tailZk sh p ++ rest) sh.spec sh.proof hc d
  rw [flat_bindZk sh p rest bs hbs, hd]
  exact this

theorem bd_rootPerm_zk (hp : (sh.proof.permutationCommit.getD #[]).size = 1) :
    (batchDataZk h bs).roots (permRoundZk sh.spec.withInput) =
      digestBlk ((sh.proof.permutationCommit.getD #[])[0]'(by omega)) := by
  have hw : bW bs.flatten 0 = sh.spec.withInput := bd_w_zk sh p rest hc h bs hbs
  have hk : bK bs.flatten 0 = sh.spec.zkAirs.length := bd_k_zk sh p rest hc h bs hbs
  rw [batchDataZk_roots, hw, hk]
  have e : blkAt bs.flatten (bindLenZk sh.spec.zkAirs.length + 9) =
      digestBlk ((sh.proof.permutationCommit.getD #[])[0]'(by omega)) := by
    rw [hbs]; exact blkAt_perm_zk sh p rest hc hpre hp
  unfold permRoundZk
  cases sh.spec.withInput <;> simp [e]

theorem bd_root2_zk {rest' : List Fp} (hq : sh.proof.quotientCommit.size = 1)
    (hp : (sh.proof.permutationCommit.getD #[]).size = 1)
    (hts : sh.proof.lookupTerminals.size = sh.spec.zkAirs.length)
    (hsome : ∀ t ∈ sh.proof.lookupTerminals.toList, t.isSome)
    (hr : rest = encCommit sh.proof.quotientCommit ++ rest') :
    (batchDataZk h bs).roots 2 = digestBlk (sh.proof.quotientCommit[0]'(by omega)) := by
  have hk : bK bs.flatten 0 = sh.spec.zkAirs.length := bd_k_zk sh p rest hc h bs hbs
  rw [batchDataZk_roots, hk]
  simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true]
  rw [hbs, hr, ← len_encPreAlphaZk sh p hc hpre hp hts hsome,
    show (encPreAlphaZk sh p).length = (encPreAlphaZk sh p).length + 0 from rfl, blkAt_append,
    encCommit_one hq, blkAt_digest]

theorem bd_root0_zk {rest' : List Fp} (hq : sh.proof.quotientCommit.size = 1)
    (hrc : (sh.proof.randomCommit.getD #[]).size = 1)
    (hp : (sh.proof.permutationCommit.getD #[]).size = 1)
    (hts : sh.proof.lookupTerminals.size = sh.spec.zkAirs.length)
    (hsome : ∀ t ∈ sh.proof.lookupTerminals.toList, t.isSome)
    (hr : rest = encCommit sh.proof.quotientCommit ++
      (encCommit (sh.proof.randomCommit.getD #[]) ++ rest')) :
    (batchDataZk h bs).roots 0 =
      digestBlk ((sh.proof.randomCommit.getD #[])[0]'(by omega)) := by
  have hk : bK bs.flatten 0 = sh.spec.zkAirs.length := bd_k_zk sh p rest hc h bs hbs
  rw [batchDataZk_roots, hk]
  simp only [ite_true]
  have hql : (encCommit sh.proof.quotientCommit).length = 6 := by rw [encCommit_one hq]; rfl
  have e := blkAt_append (encCommit sh.proof.quotientCommit)
    (encCommit (sh.proof.randomCommit.getD #[]) ++ rest') 0
  rw [hql, Nat.add_zero] at e
  rw [hbs, hr, ← len_encPreAlphaZk sh p hc hpre hp hts hsome, blkAt_append, e,
    encCommit_one hrc, blkAt_digest]

end BatchData

/-! ## The commitments of a ZK shard's claims -/

theorem commits_one_zk {pf : ZkBatchProof} (h : zkCommitsOK pf = true) :
    pf.mainCommit.size = 1 ∧ pf.quotientCommit.size = 1 ∧
      (pf.permutationCommit.getD #[]).size = 1 ∧ (pf.randomCommit.getD #[]).size = 1 := by
  unfold zkCommitsOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

section Zoc

variable (sh : ZkShard) (zeta : EF3)

theorem zoc_commit0 : ((zkOpeningClaims sh zeta).getD 0 default).commit =
    sh.proof.randomCommit.getD #[] := by
  unfold zkOpeningClaims; cases sh.preRoot <;> rfl

theorem zoc_commit1 : ((zkOpeningClaims sh zeta).getD 1 default).commit = sh.proof.mainCommit := by
  unfold zkOpeningClaims; cases sh.preRoot <;> rfl

theorem zoc_commit2 : ((zkOpeningClaims sh zeta).getD 2 default).commit =
    sh.proof.quotientCommit := by
  unfold zkOpeningClaims; cases sh.preRoot <;> rfl

theorem zoc_commit3 {d : Digest} (hd : sh.preRoot = some d) :
    ((zkOpeningClaims sh zeta).getD 3 default).commit = #[d] := by
  unfold zkOpeningClaims; rw [hd]; rfl

theorem zoc_commitPerm (hpre : sh.preRoot.isSome = sh.spec.withInput) :
    ((zkOpeningClaims sh zeta).getD (permRoundZk sh.spec.withInput) default).commit =
      sh.proof.permutationCommit.getD #[] := by
  unfold zkOpeningClaims permRoundZk
  cases hp : sh.preRoot <;> rw [hp] at hpre <;> simp only [Option.isSome_none,
    Option.isSome_some] at hpre <;> rw [← hpre] <;> rfl

end Zoc

theorem rootOf_single (d : Digest) : rootOf #[d] = digestBlk d := rootOf_one rfl

/-! ## In the setting `CtxZk` -/

namespace CtxZk

variable (X : CtxZk)

theorem shard_pair {k : ℕ} (hk : k < X.n) :
    zkShapeOK (X.o.logHeight + 1) (X.sh k).spec (X.sh k).proof = true ∧
      zkCommitsOK (X.sh k).proof = true ∧
      (X.sh k).preRoot.isSome = (X.sh k).spec.withInput :=
  ZkPcs.CtxZkFacts.run_shard_pair X hk

theorem ch_shared {k : ℕ} (hk : k < X.n) : (X.ch k).shared = X.R.run.shared :=
  X.R.checks.chShared k hk

theorem encA_eq (k : ℕ) : X.encA k = encPreAlphaZk (X.sh k) X.R.run.shared := rfl

theorem encZ_eq (k : ℕ) : X.encZ k = encPreAlphaZk (X.sh k) X.R.run.shared ++
    (encCommit (X.sh k).proof.quotientCommit ++
      (encCommit ((X.sh k).proof.randomCommit.getD #[]) ++ [])) := by
  unfold CtxZk.encZ; rw [X.encA_eq]; simp [List.append_assoc]

theorem oc_merge {k : ℕ} (hk : k < X.n) :
    ZkPcs.MergeOK (zkOpeningClaims (X.sh k) (X.ch k).zeta) (X.sh k).proof.hiddenOpenings ∧
      X.OC k = ((zkOpeningClaims (X.sh k) (X.ch k).zeta).zip
        (X.sh k).proof.hiddenOpenings.toList).map fun p => ZkPcs.mergeRnd p.1 p.2 :=
  ZkPcs.mergeHidden_eq (ZkPcs.CtxZkFacts.batch_merge X hk)

theorem oc_length {k : ℕ} (hk : k < X.n) :
    (X.OC k).length = permRoundZk (X.sh k).spec.withInput + 1 := by
  obtain ⟨hM, he⟩ := X.oc_merge hk
  rw [he, ZkPcs.merge_length hM, ZkPcs.zoc_length _ _ (X.shard_pair hk).2.2]

theorem oc_commit {k : ℕ} (hk : k < X.n) {a : ℕ} (ha : a < (X.OC k).length) :
    ((X.OC k).getD a default).commit =
      ((zkOpeningClaims (X.sh k) (X.ch k).zeta).getD a default).commit := by
  obtain ⟨hM, he⟩ := X.oc_merge hk
  have ha' : a < (zkOpeningClaims (X.sh k) (X.ch k).zeta).length := by
    rw [he, ZkPcs.merge_length hM] at ha; exact ha
  rw [he, ZkPcs.merge_getD_commit hM ha']

theorem hidSize {k : ℕ} (hk : k < X.n) : ZkPcs.HidSize (X.sh k).proof.hiddenOpenings :=
  ZkPcs.hidSize_of_shape (ZkPcs.zkShapeSizes_of (X.shard_pair hk).1).hidden

end CtxZk

/-- **The fields of the ZK batch data at a call of shard `k`**: kind, instance count, row
shape, extended heights, the shared triple, the terminals, and the roots absorbed before `α`
(main `1`, `com_F` `3` in shard `0`, permutation). -/
theorem batch_fields_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) (h : Hist 6) {bs : List (List Fp)}
    (hA : X.encA k <+: bs.flatten) :
    (batchDataZk h bs).w = (X.sh k).spec.withInput ∧
    (batchDataZk h bs).k = (X.sh k).numInst ∧
    (batchDataZk h bs).S = (X.sh k).rowShape ∧
    (batchDataZk h bs).db = (X.sh k).db ∧
    (batchDataZk h bs).aL = (X.ch k).shared.alphaL.toK3 ∧
    (batchDataZk h bs).bL = (X.ch k).shared.betaL.toK3 ∧
    (batchDataZk h bs).gamma = (X.ch k).shared.gamma.toK3 ∧
    (batchDataZk h bs).tau = (X.sh k).terminalK3 ∧
    ∀ a < (X.OC k).length, BeforeAlpha a →
      (batchDataZk h bs).roots a = rootOf ((X.OC k).getD a default).commit := by
  obtain ⟨rest, hrest⟩ := hA
  have hbs : bs.flatten = encPreAlphaZk (X.sh k) X.R.run.shared ++ rest := hrest.symm
  obtain ⟨hS, hco, hpre⟩ := X.shard_pair hk
  have S := ZkPcs.zkShapeSizes_of hS
  obtain ⟨hc, -, hp, -⟩ := commits_one_zk hco
  obtain ⟨hts, hsome⟩ := terms_zk hS
  have hsh := X.ch_shared hk
  refine ⟨bd_w_zk _ _ rest hc h bs hbs, bd_k_zk _ _ rest hc h bs hbs,
    bd_S_zk _ _ rest hc h bs hbs S.db_size S.db_le, bd_db_zk _ _ rest hc h bs hbs S.db_size S.db_le,
    ?_, ?_, ?_, bd_tau_zk _ _ rest hc hpre h bs hbs hp hts hsome, ?_⟩
  · rw [bd_aL_zk _ _ rest hc hpre h bs hbs, hsh]
  · rw [bd_bL_zk _ _ rest hc hpre h bs hbs, hsh]
  · rw [bd_gamma_zk _ _ rest hc hpre h bs hbs, hsh]
  · intro a ha hb
    rw [X.oc_commit hk ha]
    have hl := X.oc_length hk
    obtain ⟨h0, h2⟩ := hb
    by_cases h1 : a = 1
    · subst h1
      rw [bd_root1_zk _ _ rest hc h bs hbs, zoc_commit1, rootOf_one hc]
    rcases hd : (X.sh k).preRoot with _ | d
    · -- shards `≥ 1`: round `3` is the permutation round
      have hw : (X.sh k).spec.withInput = false := by rw [hd] at hpre; simpa using hpre.symm
      have ha3 : a = permRoundZk (X.sh k).spec.withInput := by
        have e : permRoundZk false = 3 := rfl
        rw [hl, hw, e] at ha; rw [hw, e]; omega
      rw [ha3, bd_rootPerm_zk _ _ rest hc hpre h bs hbs hp, zoc_commitPerm _ _ hpre, rootOf_one hp]
    · have hw : (X.sh k).spec.withInput = true := by rw [hd] at hpre; simpa using hpre.symm
      by_cases h3 : a = 3
      · subst h3
        rw [bd_root3_zk _ _ rest hc hpre h bs hbs hd, zoc_commit3 _ _ hd, rootOf_single]
      · have ha4 : a = permRoundZk (X.sh k).spec.withInput := by
          have e : permRoundZk true = 4 := rfl
          rw [hl, hw, e] at ha; rw [hw, e]; omega
        rw [ha4, bd_rootPerm_zk _ _ rest hc hpre h bs hbs hp, zoc_commitPerm _ _ hpre,
          rootOf_one hp]

/-- **The random and quotient roots at a call after `ζ`.** -/
theorem batch_root_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) (h : Hist 6) {bs : List (List Fp)}
    (hZ : X.encZ k <+: bs.flatten) {a : ℕ} (ha : a = 0 ∨ a = 2) :
    (batchDataZk h bs).roots a = rootOf ((X.OC k).getD a default).commit := by
  obtain ⟨rest, hrest⟩ := hZ
  obtain ⟨hS, hco, hpre⟩ := X.shard_pair hk
  obtain ⟨hc, hq, hp, hrc⟩ := commits_one_zk hco
  obtain ⟨hts, hsome⟩ := terms_zk hS
  have hbs : bs.flatten = encPreAlphaZk (X.sh k) X.R.run.shared ++
      (encCommit (X.sh k).proof.quotientCommit ++
        (encCommit ((X.sh k).proof.randomCommit.getD #[]) ++ rest)) := by
    rw [← hrest, X.encZ_eq]; simp [List.append_assoc]
  have hl := X.oc_length hk
  have ha' : a < (X.OC k).length := by
    rw [hl]; have := ZkPcs.permRoundZk_ge (X.sh k).spec.withInput; omega
  rw [X.oc_commit hk ha']
  rcases ha with rfl | rfl
  · rw [bd_root0_zk _ _ _ hc hpre h bs hbs hq hrc hp hts hsome rfl, zoc_commit0, rootOf_one hrc]
  · rw [bd_root2_zk _ _ _ hc hpre h bs hbs hq hp hts hsome rfl, zoc_commit2, rootOf_one hq]

theorem inputAtZk_prefix {h t : Hist 6} (hp : h <+: t) (OC : List RoundClaim) (roots : ℕ → Blk 6)
    {a : ℕ} (hr : ∃ i, rootIdx h (roots a) = some i) :
    inputAtZk h OC roots a = inputAtZk t OC roots a := by
  funext b j
  unfold inputAtZk
  dsimp only
  rw [leafRow_prefix hp hr]

theorem inputAtZk_roots (h : Hist 6) (OC : List RoundClaim) {r1 r2 : ℕ → Blk 6} {a : ℕ}
    (he : r1 a = r2 a) : inputAtZk h OC r1 a = inputAtZk h OC r2 a := by
  funext b j; unfold inputAtZk; rw [he]

/-- **The committed rows at a call of ZK shard `k`** (for a root created before it). -/
theorem batch_input_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) {h : Hist 6} (hp : h <+: X.t)
    {bs : List (List Fp)} (hA : X.encA k <+: bs.flatten) {a : ℕ} (ha : a < (X.OC k).length)
    (hZ : a = 0 ∨ a = 2 → X.encZ k <+: bs.flatten)
    (hr : ∃ i, rootIdx h (rootOf ((X.OC k).getD a default).commit) = some i) :
    ((batchDataZk h bs).C h).input a = (X.C k).input a := by
  have hroot : (batchDataZk h bs).roots a = rootOf ((X.OC k).getD a default).commit := by
    by_cases hb : BeforeAlpha a
    · exact (batch_fields_zk X hk h hA).2.2.2.2.2.2.2.2 a ha hb
    · have : a = 0 ∨ a = 2 := by unfold BeforeAlpha at hb; omega
      exact batch_root_zk X hk h (hZ this) this
  obtain ⟨hS, hco, hpre⟩ := X.shard_pair hk
  have S := ZkPcs.zkShapeSizes_of hS
  obtain ⟨hw, -, -, hdb, -⟩ := batch_fields_zk X hk h hA
  have hOC : (batchDataZk h bs).OC = skelClaimsZk (X.sh k).spec.withInput
      (fun i => (X.sh k).proof.degreeBits[i]!) (batchDataZk h bs).zeta := by
    show skelClaimsZk (bW bs.flatten 0) (bDbZk bs.flatten 0) _ = _
    rw [show bDbZk bs.flatten 0 = (X.sh k).db from hdb,
      show bW bs.flatten 0 = (X.sh k).spec.withInput from hw]
    rfl
  have hdim := dimPart_skel_zk (rowSizesZk_of S) hpre (X.hidSize hk)
    (ZkPcs.CtxZkFacts.batch_merge X hk) (batchDataZk h bs).zeta
  have hL : ((batchDataZk h bs).C h).input a =
      inputAtZk h (batchDataZk h bs).OC (batchDataZk h bs).roots a := by
    unfold BatchDataZk.C committedAtZk; rfl
  have hR : (X.C k).input a =
      inputAtZk X.t (X.OC k) (fun a => rootOf ((X.OC k).getD a default).commit) a := by
    unfold CtxZk.C committedAtZk; rfl
  rw [hL, hR, hOC, inputAtZk_dimPart hdim,
    inputAtZk_roots h _ (r2 := fun a => rootOf ((X.OC k).getD a default).commit) hroot]
  exact inputAtZk_prefix hp (X.OC k) (fun a => rootOf ((X.OC k).getD a default).commit) (a := a) hr

/-- **The committed polynomials before `α`** at a call of ZK shard `k`: main, preprocessed,
permutation. -/
theorem batch_O_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) {h : Hist 6} (hp : h <+: X.t)
    {bs : List (List Fp)} (hA : X.encA k <+: bs.flatten)
    (hr : ∀ a < (X.OC k).length, BeforeAlpha a →
      ∃ i, rootIdx h (rootOf ((X.OC k).getD a default).commit) = some i) :
    ((batchDataZk h bs).O h).main = (X.O k).main ∧ ((batchDataZk h bs).O h).pre = (X.O k).pre ∧
      ((batchDataZk h bs).O h).perm = (X.O k).perm := by
  obtain ⟨hw, -, -, hdb, -⟩ := batch_fields_zk X hk h hA
  have hl := X.oc_length hk
  have hge := ZkPcs.permRoundZk_ge (X.sh k).spec.withInput
  have hpr : BeforeAlpha (permRoundZk (X.sh k).spec.withInput) := by unfold BeforeAlpha; omega
  have e := fun a (ha : a < (X.OC k).length) (hb : BeforeAlpha a) =>
    batch_input_zk X hk hp hA ha (fun h' => absurd h' (by unfold BeforeAlpha at hb; omega))
      (hr a ha hb)
  have e1 := e 1 (by omega) (by unfold BeforeAlpha; omega)
  have eP := e _ (by omega) hpr
  refine ⟨?_, ?_, ?_⟩
  · funext i c
    simp only [BatchDataZk.O, CtxZk.O, oraclesOfZk, decAt, e1, hdb]
  · funext i c
    simp only [BatchDataZk.O, CtxZk.O, oraclesOfZk, hw, hdb]
    split_ifs with hw'
    · have e3 := e 3 (by unfold permRoundZk at hl; rw [hw'] at hl; simp at hl; omega)
        (by unfold BeforeAlpha; omega)
      simp only [decAt, e3]
    · rfl
  · funext i c
    simp only [BatchDataZk.O, CtxZk.O, oraclesOfZk, decAt, hw, hdb, eP]

/-- **The quotient polynomials** at a call of ZK shard `k` after `ζ`. -/
theorem batch_O_quot_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) {h : Hist 6} (hp : h <+: X.t)
    {bs : List (List Fp)} (hZ : X.encZ k <+: bs.flatten)
    (hr : ∃ i, rootIdx h (rootOf ((X.OC k).getD 2 default).commit) = some i) :
    ((batchDataZk h bs).O h).quot = (X.O k).quot := by
  have hA : X.encA k <+: bs.flatten := by
    rw [CtxZk.encZ, List.append_assoc] at hZ
    exact (List.prefix_append _ _).trans hZ
  obtain ⟨-, -, -, hdb, -⟩ := batch_fields_zk X hk h hA
  have hl := X.oc_length hk
  have hge := ZkPcs.permRoundZk_ge (X.sh k).spec.withInput
  have e2 := batch_input_zk X hk hp hA (a := 2) (by omega) (fun _ => hZ) hr
  funext i ch c
  simp only [BatchDataZk.O, CtxZk.O, oraclesOfZk, decAt, e2, hdb]

/-! ## The bindings of the cross-shard transcript -/

theorem committedAtZk_input (h : Hist 6) (OC : List RoundClaim) (roots froots : ℕ → Blk 6)
    (las hts : ℕ → ℕ) : (committedAtZk h OC roots froots las hts).input = inputAtZk h OC roots := rfl

theorem decAt_congr {C1 C2 : Committed} {a : ℕ} (h : C1.input a = C2.input a) (b c hh : ℕ) :
    decAt C1 a b c hh = decAt C2 a b c hh := by
  unfold decAt; rw [h]

/-- **The data of shard `j`'s binding** in the cross-shard transcript `A` (at `sharedOffZk A j`):
its row shape, and — its main root and (shard `0`) `com_F` created in `h` — its main and
preprocessed polynomials. -/
theorem shared_data_zk (X : CtxZk) {j : ℕ} (hj : j < X.n) {A P R : List Fp}
    (hA : A = P ++ (encBZk (X.sh j) ++ R)) (ho : P.length = sharedOffZk A j) {h : Hist 6}
    (hp : h <+: X.t)
    (hr : ∀ a, SharedRound j a → ∃ i, rootIdx h (rootOf ((X.OC j).getD a default).commit) = some i) :
    bShapeZk A (sharedOffZk A j) = (X.sh j).rowShape ∧
    (sharedOZk h A j).main = (X.O j).main ∧ (sharedOZk h A j).pre = (X.O j).pre := by
  obtain ⟨hS, hco, hpre⟩ := X.shard_pair hj
  have S := ZkPcs.zkShapeSizes_of hS
  obtain ⟨hc, -, -, -⟩ := commits_one_zk hco
  have hl := X.oc_length hj
  have hge := ZkPcs.permRoundZk_ge (X.sh j).spec.withInput
  set o := sharedOffZk A j with hodef
  subst hA
  rw [← ho]
  have hw : bW (P ++ (encBZk (X.sh j) ++ R)) P.length = (X.sh j).spec.withInput :=
    bW_bindZk P R _ _ _ hc
  have hdb : bDbZk (P ++ (encBZk (X.sh j) ++ R)) P.length = fun i => (X.sh j).proof.degreeBits[i]! :=
    bDbZk_bind P R _ _ _ hc S.db_size S.db_le
  have hshape : bShapeZk (P ++ (encBZk (X.sh j) ++ R)) P.length = (X.sh j).rowShape :=
    bShapeZk_bind P R (X.sh j) hc S.db_size S.db_le
  have hm : bMainZk (P ++ (encBZk (X.sh j) ++ R)) P.length =
      rootOf ((X.OC j).getD 1 default).commit := by
    rw [X.oc_commit hj (by omega), zoc_commit1, rootOf_one hc]
    exact bMainZk_bind P R _ _ _ hc
  have hdim := dimPart_skel_zk (rowSizesZk_of S) hpre (X.hidSize hj)
    (ZkPcs.CtxZkFacts.batch_merge X hj) EF3.zero
  have hOC : skelClaimsZk (bW (P ++ (encBZk (X.sh j) ++ R)) P.length)
      (bDbZk (P ++ (encBZk (X.sh j) ++ R)) P.length) EF3.zero =
      skelClaimsZk (X.sh j).spec.withInput (fun i => (X.sh j).proof.degreeBits[i]!) EF3.zero := by
    rw [hw, hdb]
  -- the rows of round `a` are shard `j`'s when its root is the binding's
  have e : ∀ a, (∃ i, rootIdx h (rootOf ((X.OC j).getD a default).commit) = some i) →
      (if a = 1 then bMainZk (P ++ (encBZk (X.sh j) ++ R)) P.length
        else bPreZk (P ++ (encBZk (X.sh j) ++ R)) P.length) = rootOf ((X.OC j).getD a default).commit →
      inputAtZk h (skelClaimsZk (bW (P ++ (encBZk (X.sh j) ++ R)) P.length)
        (bDbZk (P ++ (encBZk (X.sh j) ++ R)) P.length) EF3.zero)
        (fun a => if a = 1 then bMainZk (P ++ (encBZk (X.sh j) ++ R)) P.length
          else bPreZk (P ++ (encBZk (X.sh j) ++ R)) P.length) a = (X.C j).input a := by
    intro a ha hroot
    have hR : (X.C j).input a =
        inputAtZk X.t (X.OC j) (fun a => rootOf ((X.OC j).getD a default).commit) a := by
      unfold CtxZk.C committedAtZk; rfl
    rw [hR, hOC, inputAtZk_dimPart hdim,
      inputAtZk_roots h _ (r2 := fun a => rootOf ((X.OC j).getD a default).commit) hroot]
    exact inputAtZk_prefix hp (X.OC j) (fun a => rootOf ((X.OC j).getD a default).commit)
      (a := a) ha
  have e1 := e 1 (hr 1 (Or.inl rfl)) (by simp only [ite_true]; exact hm)
  have hO : sharedOZk h (P ++ (encBZk (X.sh j) ++ R)) j =
      oraclesOfZk (committedAtZk h (skelClaimsZk (bW (P ++ (encBZk (X.sh j) ++ R)) P.length)
        (bDbZk (P ++ (encBZk (X.sh j) ++ R)) P.length) EF3.zero)
        (fun a => if a = 1 then bMainZk (P ++ (encBZk (X.sh j) ++ R)) P.length
          else bPreZk (P ++ (encBZk (X.sh j) ++ R)) P.length) (fun _ => 0) (fun _ => 0) (fun _ => 0))
        (bW (P ++ (encBZk (X.sh j) ++ R)) P.length) (bDbZk (P ++ (encBZk (X.sh j) ++ R)) P.length) := by
    unfold sharedOZk
    rw [← hodef, ← ho]
  rw [hO]
  refine ⟨hshape, ?_, ?_⟩
  · funext i c
    simp only [oraclesOfZk, CtxZk.O, hdb, ZkShard.db]
    rw [hdb] at e1
    exact decAt_congr ((congrFun (committedAtZk_input _ _ _ _ _ _) 1).trans e1) _ _ _
  · funext i c
    simp only [oraclesOfZk, CtxZk.O, hw, hdb, ZkShard.db]
    split_ifs with hw'
    · -- shard `0`: the preprocessed round `3`, root `com_F`
      have hj0 : j = 0 := ((ZkShardedRun.layout X.R.checks.specs).2.1 j hj).2.2.1 hw'
      obtain ⟨d, hd⟩ : ∃ d, (X.sh j).preRoot = some d := by
        rw [hw'] at hpre; exact Option.isSome_iff_exists.1 hpre
      have hpr : bPreZk (P ++ (encBZk (X.sh j) ++ R)) P.length =
          rootOf ((X.OC j).getD 3 default).commit := by
        have hl3 : 3 < (X.OC j).length := by
          rw [hl, hw']; show 3 < 4 + 1; omega
        rw [X.oc_commit hj hl3, zoc_commit3 _ _ hd, rootOf_single]
        unfold encBZk; rw [hd]
        exact bPreZk_bind P R _ _ hc d
      have e3 := e 3 (hr 3 (Or.inr ⟨hj0, rfl⟩)) (by
        simp only [(show (3 : ℕ) ≠ 1 by omega), ite_false]; exact hpr)
      rw [hw, hdb] at e3
      exact decAt_congr ((congrFun (committedAtZk_input _ _ _ _ _ _) 3).trans e3) _ _ _
    · rfl

end Verifier.V4.Zk
