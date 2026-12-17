import Verifier.V4.Proof.Zk.Pcs.Det
import Verifier.V4.Proof.Ipm.DetPre

/-!
# `com_F` binds the opening: the preprocessed rows of shard `0` (`pre_rows_zk`)

Shard `0`'s preprocessed round (round `3` of the merged claims `X.OC 0`) is committed under
`com_F`, the root the reference verifier recomputed from the exhibited opening:
`(X.sh 0).preRoot = some X.R.root` (`shardsOfZk`) and `X.R.root = (merkleRoot [o.leaves]).eval f`
(`zkCommitProg`).  All of `merkleRoot [o.leaves]`'s calls are in the trace (`R.hlogRoot`, `hW`),
so the Merkle extraction **at the root's creation** (`extractC`, the timing `committedAtZk`
uses) returns the honest leaves (`extractC_merkleRoot`, `RootHonest.lean`; it locates the
creation index `rootIdx t root` and extracts from `t.take (i + 1)`), and `leafRow_honest`
reads leaf `m` as `o.leaves[m] = o.lde[m] ‖ o.saltRow m`.  The merged round's dimensions are
`[(7 + 4, 2^(lh+2))]` (T_input's 7 preprocessed columns, its 4 random-codeword values; height
`db₀ + 1 = lh + 2`), whose salted form is `matDims [o.leaves]`; dropping the salt (`take 11`)
leaves the LDE row.
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk.ZE2

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm Verifier.V4.ZkPcs
open Verifier.V4 Verifier OracleComp
open Verifier.Hash (mgeom widthAt matDims honestRows isPow2_iff log2_pow')

theorem list_eq_single {α : Type} [Inhabited α] {l : List α} (h : l.length = 1) :
    l = [l.getD 0 default] := by
  match l, h with
  | [a], _ => rfl

theorem getD_mem_arr {α : Type} {a : Array α} {i : ℕ} (h : i < a.size) (d : α) : a.getD i d ∈ a := by
  rw [getD_eq_getElem_arr h]; exact Array.getElem_mem _

theorem toList_two {α : Type} {a : Array α} (h : a.size = 2) (d : α) :
    a.toList = [a.getD 0 d, a.getD 1 d] := by
  rcases a with ⟨l⟩
  match l, h with
  | [x, y], _ => rfl

theorem pre_rows_zkX (X : CtxZk) (h0 : 0 < X.n) :
    ∀ m < 2 ^ (X.o.logHeight + 2), (X.C 0).input 3 0 m = Pcs.rowF (X.o.lde.getD m #[]) := by
  intro m hm'
  obtain ⟨hS, -, hpre⟩ := CtxZkFacts.run_shard_pair X h0
  have hw := CtxZkFacts.run_shard0_withInput X h0
  have S := zkShapeSizes_of hS
  have hmg := CtxZkFacts.batch_merge X h0
  obtain ⟨hM, hOC⟩ := mergeHidden_eq hmg
  set sh := X.sh 0 with hsh
  set zeta := (X.ch 0).zeta
  set H := sh.proof.hiddenOpenings
  have hk : 0 < sh.spec.zkAirs.length := by
    unfold ZkShardSpec.zkAirs zkShardAirs; split_ifs <;> simp
  have hp : sh.preRoot = some X.R.root := by rw [CtxZkFacts.preRoot_eq X h0, hw]; rfl
  have ha : 3 < (zkOpeningClaims sh zeta).length := by
    rw [zoc_length sh zeta hpre]; unfold permRoundZk; rw [hw]; simp
  set rnd0 := (zkOpeningClaims sh zeta).getD 3 default with hrnd0
  have hpidx : ((List.range sh.spec.zkAirs.length).filter fun i =>
      (sh.spec.zkAirs.getD i default).preWidth != 0) = [0] := by
    unfold ZkShardSpec.zkAirs; rw [hw]; exact zk_preIdx
  have hmats := zoc_mats_pre sh zeta hp
  rw [hpidx] at hmats
  set mat0 : MatClaim := ⟨sh.proof.degreeBits[0]!,
    [(zeta, (sh.proof.instances[0]!).base.preprocessedLocal.getD #[]),
     (nextPoint (sh.proof.degreeBits[0]! - 1) zeta,
       (sh.proof.instances[0]!).base.preprocessedNext.getD #[])]⟩ with hmat0
  have hmats' : rnd0.mats = [mat0] := by rw [hmats]; rfl
  have hcommit : rnd0.commit = #[X.R.root] := by
    rw [hrnd0]; unfold zkOpeningClaims; rw [hp]; rfl
  -- the merged round
  have hpre : (X.OC 0).getD 3 default = mergeRnd rnd0 (H.getD 3 #[]) := by
    rw [hOC]; exact merge_getD_rnd hM ha
  have hmem := mem_zip_getD hM ha
  have hsz : (H.getD 3 #[]).size = rnd0.mats.length := hM.mats _ hmem
  have hb : 0 < rnd0.mats.length := by rw [hmats']; simp
  have hmmat : ((X.OC 0).getD 3 default).mats.getD 0 default =
      mergeMat mat0 ((H.getD 3 #[]).getD 0 #[]) := by
    rw [hpre, mergeRnd_getD_mat hsz hb, hmats']; rfl
  have hmlen : ((X.OC 0).getD 3 default).mats.length = 1 := by
    rw [hpre]
    simp only [mergeRnd, List.length_map, List.length_zip, Array.length_toList, hsz, hmats']
    rfl
  have hmem2 := mem_zip_getD_mat hsz hb
  have hpsz : ((H.getD 3 #[]).getD 0 #[]).size = 2 := by
    have := hM.points _ hmem _ hmem2
    rw [this, hmats']; rfl
  have hHid := hidSize_of_shape S.hidden
  have hr0 : (((H.getD 3 #[]).getD 0 #[]).getD 0 #[]).size = numRandomCodewords := by
    refine hHid (H.getD 3 #[]) ?_ ((H.getD 3 #[]).getD 0 #[]) ?_ _ ?_
    · exact getD_mem_arr (by rw [hM.size]; exact ha) _
    · exact getD_mem_arr (by rw [hsz]; exact hb) _
    · exact getD_mem_arr (by rw [hpsz]; norm_num) _
  have hpw : (sh.spec.zkAirs.getD 0 default).preWidth = zkSkelWidth := by
    unfold ZkShardSpec.zkAirs; rw [hw]; decide
  have hdb0 : sh.proof.degreeBits[0]! = X.o.logHeight + 1 := S.db_input hw
  have hwidth : (((mergeMat mat0 ((H.getD 3 #[]).getD 0 #[])).points.headD default).2).size =
      zkCommittedWidth := by
    have e := toList_two hpsz #[]
    show ((((mat0.points.zip ((H.getD 3 #[]).getD 0 #[]).toList).map
      fun (x : (EF3 × Array EF3) × Array EF3) => (x.1.1, x.1.2 ++ x.2)).headD default).2).size = _
    rw [e]
    show ((sh.proof.instances[0]!).base.preprocessedLocal.getD #[] ++
      ((H.getD 3 #[]).getD 0 #[]).getD 0 #[]).size = _
    rw [Array.size_append, hr0, S.preL 0 hk, hpw]; rfl
  have hdims : dimsOf ((X.OC 0).getD 3 default) =
      [(zkCommittedWidth, 2 ^ (X.o.logHeight + 2))] := by
    unfold dimsOf
    rw [list_eq_single hmlen, hmmat]
    simp only [List.map_cons, List.map_nil, hwidth]
    show [(zkCommittedWidth, 2 ^ (sh.proof.degreeBits[0]! + 1))] = _
    rw [hdb0]
  have hmaxLh : maxLhOf ((X.OC 0).getD 3 default) = X.o.logHeight + 2 := by
    unfold maxLhOf
    rw [list_eq_single hmlen, hmmat]
    show max 0 (sh.proof.degreeBits[0]! + 1) = _
    rw [hdb0]; omega
  have hlh0 : lhOf (((X.OC 0).getD 3 default).mats.getD 0 default) = X.o.logHeight + 2 := by
    rw [hmmat]; show sh.proof.degreeBits[0]! + 1 = _; rw [hdb0]
  have hroot : rootOf ((X.OC 0).getD 3 default).commit =
      digestBlk ((merkleRoot [X.o.leaves]).eval (liftPerm12 X.π)) := by
    rw [hpre, show (mergeRnd rnd0 (H.getD 3 #[])).commit = rnd0.commit from rfl, hcommit,
      rootOf_one (by rfl)]
    rfl
  -- the honest tree
  have hL : X.o.leaves.size = 2 ^ (X.o.logHeight + 2) := ZkOpening'.leaves_size X.o
  have h0L : 0 < X.o.leaves.size := by rw [hL]; positivity
  have hrow0 : (X.o.leaves.getD 0 #[]).size = zkCommittedWidth + saltElems := by
    rw [ZkOpening'.leaves_width X.o _ (by rw [getD_eq_getElem_arr h0L]; exact Array.getElem_mem _)]
  have hmd : matDims [X.o.leaves] = saltDims (dimsOf ((X.OC 0).getD 3 default)) := by
    rw [hdims]
    simp only [matDims, saltDims, List.map_cons, List.map_nil, hL, hrow0]
  have hpow : ∀ mm ∈ [X.o.leaves], isPow2 mm.size = true := by
    intro mm hmm
    simp only [List.mem_singleton] at hmm
    rw [hmm, hL]; exact isPow2_iff.2 (by rw [log2_pow'])
  have hwid : ∀ mm ∈ [X.o.leaves], ∀ r ∈ mm, r.size = (mm.getD 0 #[]).size := by
    intro mm hmm r hr
    simp only [List.mem_singleton] at hmm
    subst hmm
    rw [ZkOpening'.leaves_width X.o r hr, hrow0]
  have hlog : ∀ e ∈ (merkleRoot [X.o.leaves]).log (liftPerm12 X.π), logEntry12 e ∈ X.t :=
    fun e he => X.hW e (X.R.hlogRoot e he)
  have hG : 0 < widthAt (matDims [X.o.leaves]) (mgeom (matDims [X.o.leaves])).2.1 := by
    refine widthAt_pos (by simp [matDims]) fun d hd => ?_
    simp only [matDims, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hd
    subst hd; rw [hrow0]; unfold zkCommittedWidth saltElems; norm_num
  have hmax : ([X.o.leaves].map (·.size)).foldl max 0 = 2 ^ (X.o.logHeight + 2) := by
    simp [hL]
  have key := leafRow_honest X.ht X.hnc (List.cons_ne_nil _ _) hpow hwid hlog hG hmax (b := 0)
    (lb := X.o.logHeight + 2) (by simp) (by rw [List.getD_cons_zero]; exact hL) le_rfl hm'
  rw [List.getD_cons_zero, ZkOpening'.leaves_getD X.o hm', hmd, Nat.sub_self] at key
  -- assemble
  show (leafRow X.t (rootOf ((X.OC 0).getD 3 default).commit)
      (saltDims (dimsOf ((X.OC 0).getD 3 default)))
      (maxLhOf ((X.OC 0).getD 3 default) - lhOf (((X.OC 0).getD 3 default).mats.getD 0 default))
      0 m).take ((dimsOf ((X.OC 0).getD 3 default)).getD 0 (0, 0)).1 = _
  rw [hroot, hmaxLh, hlh0, Nat.sub_self, key, rowF_append, hdims]
  simp only [List.getD_cons_zero]
  rw [List.take_left' (by rw [length_rowF, ZkOpening'.lde_getD_size X.o hm'])]

end Verifier.V4.Zk.ZE2
