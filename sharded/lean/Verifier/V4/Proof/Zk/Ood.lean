import Verifier.V4.Proof.Zk.Iop

/-!
# The out-of-domain check of a ZK shard is a statement about polynomials

The ZK copy of `V4/Proof/Ood.lean`: reading every executable quantity of `zkOodOK` in `K3` and
every opened value as the committed polynomial's value (`ZkOpens`), the comparison `zkOodOK`
makes at `ζ` is exactly `idPolyZk(ζ) = 0` (`idPoly_eval_zeta_zk`).  What differs from the
non-ZK file: the selectors, `ζ·ω` and `Z_H` are over the base domain `2^(db − 1)` (`tdb`, the
row shape's heights); the quotient is recomposed from `4` chunks at `(db − 1, 2)`
(`quotientAt_toK3_zk`, no `logChunks`); `Var.mask` is the offset recomposed from the last
three opened main columns, i.e. `maskPolyK3` at `ζ`; `Var.gamma` is the shared `γ`.
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Polynomial Soundness.Model Verifier Verifier.V4

/-! ## What `zkShapeOK` says about one instance -/

/-- The per-instance sizes `zkShapeOK` checks and the OOD proof reads. -/
structure ZkInstFacts (a : Air) (o : InstanceOpenings) : Prop where
  local_size : o.base.traceLocal.size = a.mainWidth
  permLocal : o.permutationLocal.size = permWidth a
  permNext : o.permutationNext.size = permWidth a

/-- The facts of `zkShapeOK` the IOP proof uses (sizes, heights). -/
structure ZkShapeFactsIop (s : ZkShardSpec) (pf : ZkBatchProof) : Prop where
  db_size : pf.degreeBits.size = s.zkAirs.length
  term_size : pf.lookupTerminals.size = s.zkAirs.length
  db_le : ∀ i < s.zkAirs.length, pf.degreeBits[i]! + 1 ≤ 32
  inst : ∀ i < s.zkAirs.length, ZkInstFacts (s.zkAirs.getD i default) pf.instances[i]!

theorem zkShapeFactsIop_of {inputDb : ℕ} {s : ZkShardSpec} {pf : ZkBatchProof}
    (h : zkShapeOK inputDb s pf = true) : ZkShapeFactsIop s pf := by
  simp only [zkShapeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.all_eq_true,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, h3⟩, -⟩, -⟩, h6⟩, -⟩, -⟩, -⟩, -⟩, h11⟩ := h
  refine ⟨h1, h3, fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : i < pf.degreeBits.size := by omega
    rw [getElem!_pos pf.degreeBits i hi']
    exact (h6 i hi').2
  · have := h11 i hi
    exact ⟨this.1.1.1.1.1.1.1.1.2, this.1.2, this.2⟩

/-! ## A ZK shard -/

theorem zk_tdb_le {inputDb : ℕ} {sh : ZkShard} (h : zkShapeOK inputDb sh.spec sh.proof = true)
    {i : ℕ} (hi : i < sh.numInst) : sh.tdb i ≤ 32 := by
  have := (zkShapeFactsIop_of h).db_le i hi
  show sh.proof.degreeBits[i]! - 1 ≤ 32
  omega

theorem zkPubF_getD (sh : ZkShard) (i k : ℕ) :
    (sh.pubF i).getD k 0 = ((sh.spec.publicValues.getD i []).getD k FE.zero).toF := by
  rw [ZkShard.pubF]
  generalize sh.spec.publicValues.getD i [] = l
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [FE.toF_zero]

/-- **The quotient recomposed from its four chunks** over the unrandomized chunk domains at the
trace height (`quotientAt (db − 1) 2`) is `quotPolyZk` at `ζ`. -/
theorem quotientAt_toK3_zk (sh : ZkShard) (zeta : EF3) (O : Oracles) (hO : ZkOpens sh zeta O)
    (i : ℕ) (hi : i < sh.numInst) :
    (quotientAt (sh.tdb i) 2 (sh.inst i).base.quotientChunks zeta).toK3 =
      (quotPolyZk O sh.rowShape i).eval zeta.toK3 := by
  have hsd : (sh.rowShape).db i = sh.tdb i := rfl
  unfold quotientAt quotPolyZk
  rw [hsd, EF3.toK3_sum, List.map_map, eval_finsetSum, ← list_map_range_sum]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have hc' : c < 4 := List.mem_range.mp hc
  simp only [Function.comp_apply]
  rw [EF3.toK3_mul, eval_mul]
  congr 1
  · rw [EF3.toK3_foldl_mul2, list_map_filter_prod, zpPoly3, eval_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j < 4 := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    rw [EF3.toK3_inv, vanishingAt_toK3, vanishingAt_toK3, EF3.toK3_ofBase,
      chunk_shift_toF _ _ _ (by omega), chunk_shift_toF _ _ _ (by omega), eval_mul, eval_C]
  · rw [ofExtCoeffs_toK3_sum, quotColK3, eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hO.quot i hi c (by rw [zkNumChunks]; exact hc') k (Finset.mem_range.mp hk), eval_mul,
      eval_C]

/-- The mask offset at `ζ`: `maskOffset` of the opened current row is `maskPolyK3` at `ζ`. -/
theorem maskOffset_toK3 (sh : ZkShard) (zeta : EF3) (O : Oracles) (hO : ZkOpens sh zeta O)
    (i : ℕ) (hi : i < sh.numInst) (hF : ZkInstFacts (sh.air i) (sh.inst i))
    (hw : 3 ≤ (sh.air i).mainWidth) :
    (maskOffset (sh.inst i).base.traceLocal).toK3 = (maskPolyK3 O sh.rowShape i).eval zeta.toK3 := by
  have hsa : (sh.rowShape).air i = sh.air i := rfl
  unfold maskOffset maskPolyK3
  rw [ofExtCoeffs_toK3_sum, eval_finsetSum, hsa, hF.local_size]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [eval_mul, eval_C, ← (hO.main i hi ((sh.air i).mainWidth - 3 + k) (by omega)).1]
  congr 2
  interval_cases k
  · rfl
  · show (sh.inst i).base.traceLocal.getD ((sh.air i).mainWidth - 2) EF3.zero = _
    congr 1; omega
  · show (sh.inst i).base.traceLocal.getD ((sh.air i).mainWidth - 1) EF3.zero = _
    congr 1; omega

/-! ## The assignment at `ζ` -/

/-- Away from the trace subgroup, the executable ZK assignment is `polyAssignZk` at `ζ`. -/
theorem zkAssignmentAt_toK3 (sh : ZkShard) (ch : ZkChallenges) (O : Oracles)
    (hO : ZkOpens sh ch.zeta O) (i : ℕ) (hi : i < sh.numInst) (hdb : sh.tdb i ≤ 32)
    (hF : ZkInstFacts (sh.air i) (sh.inst i)) (hw : 3 ≤ (sh.air i).mainWidth)
    (hz : (EF3.powTwo (sh.tdb i) ch.zeta - EF3.one).toK3 ≠ 0) (v : Var)
    (hv : validVar (sh.air i) v = true) :
    (zkAssignmentAt sh ch i v).toK3 =
      (polyAssignZk O sh.rowShape sh.terminalK3 ch.toK3 i v).eval ch.toK3.zeta := by
  have hzval : (EF3.powTwo (sh.tdb i) ch.zeta - EF3.one).toK3 =
      ch.toK3.zeta ^ (2 ^ sh.tdb i) - 1 := by
    rw [EF3.toK3_sub, EF3.toK3_powTwo, EF3.toK3_one]; rfl
  have hz' : ch.toK3.zeta ^ (2 ^ sh.tdb i) - 1 ≠ 0 := hzval ▸ hz
  have hgInv : (EF3.ofBase (twoAdicGen (sh.tdb i)).inv).toK3 = ι3 (ωF (sh.tdb i))⁻¹ := by
    rw [EF3.toK3_ofBase, FE.toF_inv]; rfl
  have hζ : ch.zeta.toK3 = ch.toK3.zeta := rfl
  have hS1 : (sh.rowShape).db i = sh.tdb i := rfl
  match v, hv with
  | .main false c, hv => exact (hO.main i hi c (by simpa [validVar] using hv)).1
  | .main true c, hv =>
    simp only [polyAssignZk, polyAssign, shiftK3_eval]
    exact (hO.main i hi c (by simpa [validVar] using hv)).2
  | .pre false c, hv => exact (hO.pre i hi c (by simpa [validVar] using hv)).1
  | .pre true c, hv =>
    simp only [polyAssignZk, polyAssign, shiftK3_eval]
    exact (hO.pre i hi c (by simpa [validVar] using hv)).2
  | .perm false c, hv =>
    have hc : c < (sh.air i).lookups.length + 1 := by simpa [validVar] using hv
    have hlt : c < (sh.inst i).permutationLocal.size / 3 := by
      rw [hF.permLocal, permWidth]
      omega
    show ((recompose (sh.inst i).permutationLocal).getD c EF3.zero).toK3 = _
    rw [recompose_getD _ _ hlt]
    simp only [polyAssignZk, polyAssign, permColK3, eval_finsetSum, eval_mul, eval_C]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(hO.perm i hi (3 * c + k) (by
      rw [permWidth]; have := Finset.mem_range.mp hk; omega)).1]
    rfl
  | .perm true c, hv =>
    have hc : c < (sh.air i).lookups.length + 1 := by simpa [validVar] using hv
    have hlt : c < (sh.inst i).permutationNext.size / 3 := by
      rw [hF.permNext, permWidth]
      omega
    show ((recompose (sh.inst i).permutationNext).getD c EF3.zero).toK3 = _
    rw [recompose_getD _ _ hlt]
    simp only [polyAssignZk, polyAssign, shiftK3_eval, permColK3, eval_finsetSum, eval_mul,
      eval_C]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(hO.perm i hi (3 * c + k) (by
      rw [permWidth]; have := Finset.mem_range.mp hk; omega)).2]
    rfl
  | .pub k, _ =>
    show (EF3.ofBase ((sh.spec.publicValues.getD i []).getD k FE.zero)).toK3 = _
    simp only [polyAssignZk, polyAssign, eval_C, EF3.toK3_ofBase]
    rw [show (sh.rowShape).pub i = sh.pubF i from rfl, zkPubF_getD]
  | .isFirst, _ =>
    show ((EF3.powTwo (sh.tdb i) ch.zeta - EF3.one) / (ch.zeta - EF3.one)).toK3 = _
    rw [EF3.toK3_div, hzval, EF3.toK3_sub, EF3.toK3_one, hζ]
    have hne : ch.toK3.zeta - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; apply hz'; rw [h, one_pow, sub_self]
    have := lagSel3_mul 1 ch.toK3.zeta (2 ^ sh.tdb i)
    rw [one_pow] at this
    simp only [polyAssignZk, polyAssign, hS1]
    rw [← this]; field_simp
  | .isLast, _ =>
    show ((EF3.powTwo (sh.tdb i) ch.zeta - EF3.one) /
      (ch.zeta - EF3.ofBase (twoAdicGen (sh.tdb i)).inv)).toK3 = _
    rw [EF3.toK3_div, hzval, EF3.toK3_sub, hgInv, hζ]
    have hrn : (ι3 (ωF (sh.tdb i))⁻¹) ^ (2 ^ sh.tdb i) = 1 := by
      rw [← map_pow, inv_pow, ωF_pow_n hdb, inv_one, map_one]
    have hne : ch.toK3.zeta - ι3 (ωF (sh.tdb i))⁻¹ ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; apply hz'; rw [h, hrn, sub_self]
    have := lagSel3_mul (ι3 (ωF (sh.tdb i))⁻¹) ch.toK3.zeta (2 ^ sh.tdb i)
    rw [hrn] at this
    simp only [polyAssignZk, polyAssign, hS1]
    rw [← this, mul_div_cancel_left₀ _ hne]
  | .isTrans, _ =>
    show (ch.zeta - EF3.ofBase (twoAdicGen (sh.tdb i)).inv).toK3 = _
    simp only [polyAssignZk, polyAssign, eval_sub, eval_X, eval_C]
    rw [EF3.toK3_sub, hgInv, hζ]
    rfl
  | .beta, _ => simp only [polyAssignZk, polyAssign, eval_C]; rfl
  | .busPrefix b, _ =>
    show (ch.shared.alphaL + EF3.ofBase (FE.ofNat (b + 1)) * EF3.powTwo 2 ch.shared.betaL).toK3 = _
    simp only [polyAssignZk, polyAssign, eval_C]
    rw [EF3.toK3_add, EF3.toK3_mul, EF3.toK3_ofBase, EF3.toK3_powTwo, FE.toF_ofNat, map_natCast]
    rfl
  | .terminal, _ => simp only [polyAssignZk, polyAssign, eval_C]; rfl
  | .mask, _ =>
    show (maskOffset (sh.inst i).base.traceLocal).toK3 = _
    exact maskOffset_toK3 sh ch.zeta O hO i hi hF hw
  | .gamma, _ => simp only [polyAssignZk, eval_C]; rfl

/-- **The out-of-domain check of a ZK shard**: `zkOodOK` and `ZkOpens` make `idPolyZk` vanish
at `ζ`. -/
theorem idPoly_eval_zeta_zk {inputDb : ℕ} (sh : ZkShard) (ch : ZkChallenges) (O : Oracles)
    (hO : ZkOpens sh ch.zeta O) (hshape : zkShapeOK inputDb sh.spec sh.proof = true) (i : ℕ)
    (hi : i < sh.numInst) (hood : zkOodOK sh ch i = true) :
    (idPolyZk O sh.rowShape sh.terminalK3 ch.toK3 i).eval ch.toK3.zeta = 0 := by
  have hSF := zkShapeFactsIop_of hshape
  have hF : ZkInstFacts (sh.air i) (sh.inst i) := hSF.inst i hi
  have hdb : sh.tdb i ≤ 32 := zk_tdb_le hshape hi
  have hi' : i < (zkShardAirs sh.spec.withInput).length := hi
  have hw : 3 ≤ (sh.air i).mainWidth := iop_mainWidth hi'
  simp only [zkOodOK, Bool.and_eq_true, Bool.not_eq_true'] at hood
  obtain ⟨hzh, heq⟩ := hood
  set zh := EF3.powTwo (sh.proof.degreeBits[i]! - 1) ch.zeta - EF3.one with hzh_def
  have hzK : zh.toK3 ≠ 0 := by
    intro h; rw [← EF3.isZero_iff] at h; rw [h] at hzh; exact Bool.noConfusion hzh
  have hzval : zh.toK3 = ch.toK3.zeta ^ (2 ^ sh.tdb i) - 1 := by
    rw [hzh_def, EF3.toK3_sub, EF3.toK3_powTwo, EF3.toK3_one]; rfl
  rw [EF3.beq_iff, EF3.toK3_mul, EF3.toK3_inv, EF3.toK3_foldConstraints] at heq
  have hq := quotientAt_toK3_zk sh ch.zeta O hO i hi
  have hN : hornerFold ch.alpha.toK3
      (((zkConstraints (sh.air i)).map (Expr.eval (zkAssignmentAt sh ch i))).map EF3.toK3) =
      (numPolyZk O sh.rowShape sh.terminalK3 ch.toK3 i).eval ch.toK3.zeta := by
    rw [numPolyZk, ← Polynomial.coe_evalRingHom, hornerFold_map]
    simp only [List.map_map, Polynomial.coe_evalRingHom, eval_C]
    congr 1
    refine List.map_congr_left fun C hC => ?_
    simp only [Function.comp_apply]
    rw [EF3.toK3_eval, Expr.eval_polyEval]
    exact Expr.eval_congr _ _ _
      (fun v hv => zkAssignmentAt_toK3 sh ch O hO i hi hdb hF hw hzK v hv) C
      (iop_valid hi' C hC)
  have hN' : hornerFold ch.alpha.toK3
      ((((zkConstraints (sh.spec.zkAirs.getD i default)).map
        (Expr.eval (zkAssignmentAt sh ch i))).map EF3.toK3)) =
      (numPolyZk O sh.rowShape sh.terminalK3 ch.toK3 i).eval ch.toK3.zeta := hN
  rw [hN'] at heq
  have hsd : (sh.rowShape).db i = sh.tdb i := rfl
  rw [idPolyZk, hsd, eval_sub, eval_mul, eval_sub, eval_pow, eval_X, eval_one, ← hzval]
  have hq' : (quotientAt (sh.proof.degreeBits[i]! - 1) 2
      sh.proof.instances[i]!.base.quotientChunks ch.zeta).toK3 =
      (quotPolyZk O sh.rowShape i).eval ch.toK3.zeta := hq
  rw [hq'] at heq
  rw [← heq]
  field_simp
  ring

end Verifier.V4.Zk
