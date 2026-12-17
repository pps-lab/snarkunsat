import Verifier.V4.Proof.Zk.Ipm.DetPcsLen
import Verifier.V4.Proof.Zk.Ipm.DetPcsPre

/-!
# The ZK PCS half: the openings at a call of the PCS check are the shard's

`batch_ops_zk`, the ZK analogue of `Ipm/DetOps.lean`'s `batch_ops`: at any call `c` of shard
`k`'s chain after `ζ` whose absorbed list starts with `X.encF k`, the openings `batchDataZk`
reads off `(X.hist c.x, c.bs)` are the FRI layer's openings of the merged claims, `openingsOf (X.OC k)
(X.C k)`, and the opened heights agree.

* the claims, read in `K3`: the absorbed shape's merged claims at the `ζ` read from the
  history (`skelClaimsZk w db ζ'`, `ζ'.toK3 = ζ.toK3`) have the shard's `K3` shape
  (`claimsShape_skelClaimsZk`, `claimsShape_skel_zk`; the shape depends on `ζ` through `ζ.toK3`
  only: `shapeK_zkShapeOf`);
* the absorbed values are `encClaims (X.OC k)` (`len_encClaims`);
* the committed rows: `batch_input_zk` (`DetBatch.lean`: the decoded roots are the claims'
  roots, so the extraction at the history is the extraction at the trace), with the roots
  created before the call (`hR`, moved to `c` by `R3.rootIdx_mono`).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk.ZE2

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm Verifier.V4.ZkPcs
open Verifier.V4 Verifier OracleComp Verifier.Fri Verifier.V4.Fri

/-! ## Claims read in `K3` -/

/-- A shape with its points read in `K3`. -/
noncomputable def shapeK (S : List (List (ℕ × List (EF3 × ℕ)))) : List (List (ℕ × List (K3 × ℕ))) :=
  S.map (·.map fun m => (m.1, m.2.map fun p => (p.1.toK3, p.2)))

theorem claimsK_eq_shapeK (OC : List RoundClaim) : claimsK OC = shapeK (claimsShape OC) := by
  simp [claimsK, claimsShape, matShapeK, matShape, shapeK, List.map_map, Function.comp_def]

theorem shapeK_zkShapeOf (w : Bool) (db : ℕ → ℕ) {z1 z2 : EF3} (hz : z1.toK3 = z2.toK3) :
    shapeK (add4 (zkShapeOf w db z1)) = shapeK (add4 (zkShapeOf w db z2)) := by
  cases w <;> simp [shapeK, add4, zkShapeOf, nextPoint, EF3.toK3_smul, hz, List.map_flatMap,
    Function.comp_def]

/-! ## The data read off the absorbed list -/

theorem bdz_OC (h : Hist 6) (bs : List (List Fp)) : (batchDataZk h bs).OC =
    skelClaimsZk (bW bs.flatten 0) (bDbZk bs.flatten 0)
      (chalWord (outAt h bs (lenZetaZk (bK bs.flatten 0)))) := rfl

theorem bdz_vals (h : Hist 6) (bs : List (List Fp)) : (batchDataZk h bs).vals =
    (bs.flatten.drop (lenZetaZk (bK bs.flatten 0))).take (cObsZk (bW bs.flatten 0)) := rfl

section Shard

variable (X : CtxZk) {k : ℕ} (hk : k < X.n)
include hk

/-! ## The ζ read from the history -/

theorem hist_zeta (D : ShardCallsZk X k) {A : List Fp} (c : Call X.π X.t A)
    (hafter : D.zeta.Before c) :
    (chalWord (outAt (X.hist c.x) c.bs (lenZetaZk (X.sh k).spec.zkAirs.length))).toK3 =
      (X.ch k).zeta.toK3 := by
  have ho := outAt_chain X.ht X.hnc c.chain c.inT D.zeta.chain hafter D.zeta.last
  rw [D.zeta.flat, R3.len_encZ_zk X hk] at ho
  rw [show X.hist c.x = X.t.take (firstIdx X.t c.x) from rfl, ho, chalWord_toK3, chalOf_eq,
    D.zeta_eq]

/-- **The openings at a call after the claimed values are the shard's.** -/
theorem batch_ops_zk (D : ShardCallsZk X k) (hR : RootsBeforeZk X k D)
    {A : List Fp} (c : Call X.π X.t A) (hA : X.encF k <+: A) (hafter : D.zeta.Before c) :
    (batchDataZk (X.hist c.x) c.bs).ops ((batchDataZk (X.hist c.x) c.bs).C (X.hist c.x)) =
        openingsOf (X.OC k) (X.C k) ∧
      heightsOf (batchDataZk (X.hist c.x) c.bs).OC = heightsOf (X.OC k) ∧
      maxHeight (batchDataZk (X.hist c.x) c.bs).OC = maxHeight (X.OC k) := by
  have hS := shapeZ X hk
  have SS := zkShapeSizes_of hS
  have RS := rowSizesZk_of SS
  have hH := hidSize_of_shape SS.hidden
  have hm := CtxZkFacts.batch_merge X hk
  obtain ⟨rest, hrest⟩ := hA
  have hflat : c.bs.flatten = X.encF k ++ rest := by rw [c.flat, hrest]
  have hFp : X.encF k <+: c.bs.flatten := ⟨rest, hflat.symm⟩
  have hZp : X.encZ k <+: c.bs.flatten := (encZ_prefix_encF X k).trans hFp
  have hAp : X.encA k <+: c.bs.flatten := (encA_prefix_encZ X k).trans hZp
  -- the fields: kind, instance count, the extended log-heights
  have F := batch_fields_zk X hk (X.hist c.x) hAp
  have hw : bW c.bs.flatten 0 = (X.sh k).spec.withInput := F.1
  have hkk : bK c.bs.flatten 0 = (X.sh k).spec.zkAirs.length := F.2.1
  have hdb : bDbZk c.bs.flatten 0 = fun i => (X.sh k).proof.degreeBits[i]! := F.2.2.2.1
  set zh := chalWord (outAt (X.hist c.x) c.bs (lenZetaZk (bK c.bs.flatten 0))) with hzh
  have hzeta : zh.toK3 = (X.ch k).zeta.toK3 := by rw [hzh, hkk]; exact hist_zeta X hk D c hafter
  have hOC : (batchDataZk (X.hist c.x) c.bs).OC = skelClaimsZk (X.sh k).spec.withInput
      (fun i => (X.sh k).proof.degreeBits[i]!) zh := by
    rw [bdz_OC, hw, hdb]
  -- the claims, read in `K3`
  have hK : claimsK (batchDataZk (X.hist c.x) c.bs).OC = claimsK (X.OC k) := by
    rw [hOC, claimsK_eq_shapeK, claimsK_eq_shapeK, claimsShape_skelClaimsZk,
      ← claimsShape_skel_zk RS (preZ X hk) hH hm, claimsShape_skelClaimsZk]
    exact shapeK_zkShapeOf _ _ hzeta
  -- the absorbed values are the claimed values
  have hvals : (batchDataZk (X.hist c.x) c.bs).vals = encClaims (X.OC k) := by
    rw [bdz_vals, hkk, hw, hflat, ← R3.len_encZ_zk X hk]
    unfold CtxZk.encF
    rw [List.append_assoc, List.drop_left, ← len_encClaims X hk]
    exact List.take_left
  have hterms : termsK (termList (batchDataZk (X.hist c.x) c.bs).OC)
      (batchDataZk (X.hist c.x) c.bs).vals = (termList (X.OC k)).map toK := by
    rw [termsK_projK (ts2 := termList (X.OC k)) (by rw [termList_projK, termList_projK, hK]),
      hvals]
    apply termsK_eq_map
    intro i hi
    have := efAt_encClaims (X.OC k) [] i hi
    rwa [List.append_nil] at this
  -- the committed rows of the input commitments (`batch_input_zk`), their roots created
  -- before the call
  have hin : ∀ a < (X.OC k).length, ((batchDataZk (X.hist c.x) c.bs).C (X.hist c.x)).input a =
      (X.C k).input a := by
    intro a ha
    refine batch_input_zk X hk (R3.hist_prefix X c.x) hAp ha (fun _ => hZp) ?_
    have hz := R3.before_lt X hafter
    by_cases h02 : a = 0 ∨ a = 2
    · exact R3.rootIdx_mono X hz.le (hR.zeta a h02)
    · push_neg at h02
      exact R3.rootIdx_mono X ((R3.before_lt X D.zeta_after).trans hz).le
        (hR.input a ha h02)
  have hlen0 : 0 < (X.OC k).length := by rw [X.oc_length hk]; omega
  refine ⟨?_, heightsOf_K hK, maxHeight_K hK⟩
  rw [BatchDataZk.ops, hterms, openingsOf_eq]
  refine opsK_congr (fun t ht => ?_) (hin 0 hlen0)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact hin _ (mem_termList hu).1

end Shard

end Verifier.V4.Zk.ZE2
