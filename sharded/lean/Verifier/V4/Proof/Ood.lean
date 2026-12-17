import Verifier.V4.Proof.BridgeShape
import Verifier.V4.Proof.FieldSpec

/-!
# The out-of-domain check of a shard is a statement about polynomials

The v4 copy of `Verifier/Proof/Ood.lean`: reading every executable quantity of `oodOK` in
`K3` (`Verifier/V4/Proof/FieldSpec.lean`) and every opened value as the committed
polynomial's value (`Opens`), the comparison `oodOK` makes at `ζ` is exactly
`idPoly(ζ) = 0` (`idPoly_eval_zeta`).  New in v4: extension columns have three coordinates
(`recompose` reads chunks of three, `EF3.ofExtCoeffs`), and the public values are those of
the shard's `ShardSpec`.
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

/-! ## Evaluating constraints on words -/

theorem EF3.toK3_eval (ρ : Var → EF3) (e : Expr) :
    (e.eval ρ).toK3 = e.eval (fun v => (ρ v).toK3) := by
  induction e with
  | var v => rfl
  | const c => exact EF3.toK3_intCast c
  | add a b iha ihb => simp only [Expr.eval]; rw [EF3.toK3_add, iha, ihb]
  | sub a b iha ihb => simp only [Expr.eval]; rw [EF3.toK3_sub, iha, ihb]
  | mul a b iha ihb => simp only [Expr.eval]; rw [EF3.toK3_mul, iha, ihb]
  | neg a iha => simp only [Expr.eval]; rw [EF3.toK3_neg, iha]

theorem EF3.toK3_foldConstraints (α : EF3) (vs : List EF3) :
    (foldConstraints α vs).toK3 = hornerFold α.toK3 (vs.map EF3.toK3) := by
  unfold foldConstraints hornerFold
  suffices h : ∀ acc : EF3, (vs.foldl (fun acc v => acc * α + v) acc).toK3 =
      (vs.map EF3.toK3).foldl (fun acc v => acc * α.toK3 + v) acc.toK3 by
    simpa [EF3.toK3_zero] using h EF3.zero
  induction vs with
  | nil => intro acc; rfl
  | cons v vs ih =>
    intro acc
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih, EF3.toK3_add, EF3.toK3_mul]

theorem EF3.toK3_foldl_mul2 {α : Type} (g h : α → EF3) (l : List α) :
    (l.foldl (fun acc j => acc * g j * h j) EF3.one).toK3 =
      (l.map fun j => (g j).toK3 * (h j).toK3).prod := by
  suffices hs : ∀ a : EF3, (l.foldl (fun acc j => acc * g j * h j) a).toK3 =
      a.toK3 * (l.map fun j => (g j).toK3 * (h j).toK3).prod by
    simpa [EF3.toK3_one] using hs EF3.one
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ih, EF3.toK3_mul, EF3.toK3_mul]; ring

/-! ## Public values and the quotient -/

theorem pubF_getD (sh : Shard) (i k : ℕ) :
    (sh.pubF i).getD k 0 = ((sh.spec.publicValues.getD i []).getD k FE.zero).toF := by
  rw [Shard.pubF]
  generalize sh.spec.publicValues.getD i [] = l
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [FE.toF_zero]

theorem vanishingAt_toK3 (s : FE) (db : ℕ) (x : EF3) :
    (vanishingAt s db x).toK3 = (vanPoly3 s.toF db).eval x.toK3 := by
  simp [vanishingAt, vanPoly3, EF3.toK3_sub, EF3.toK3_powTwo, EF3.toK3_smul, EF3.toK3_one,
    FE.toF_inv]

theorem ofExtCoeffs_toK3_sum (cs : Array EF3) :
    (EF3.ofExtCoeffs cs).toK3 = ∑ k ∈ Finset.range 3, (cs.getD k EF3.zero).toK3 * ω3 ^ k := by
  rw [EF3.toK3_ofExtCoeffs, Fin.sum_univ_eq_sum_range (fun k => (cs.getD k EF3.zero).toK3 * ω3 ^ k)]

theorem quotientAt_toK3 (sh : Shard) (zeta : EF3) (O : Oracles) (hO : Opens sh zeta O) (i : ℕ)
    (hi : i < sh.numInst) (hlc : (sh.air i).logChunks ≤ 1) :
    (quotientAt (sh.db i) (sh.air i).logChunks (sh.inst i).base.quotientChunks zeta).toK3 =
      (quotPoly O sh.shape i).eval zeta.toK3 := by
  have hn : 2 ^ (sh.air i).logChunks ≤ 2 := by
    calc 2 ^ (sh.air i).logChunks ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hlc
      _ = 2 := by norm_num
  have hsa : (sh.shape).air i = sh.air i := rfl
  have hsd : (sh.shape).db i = sh.db i := rfl
  unfold quotientAt quotPoly
  rw [hsa, hsd, EF3.toK3_sum, List.map_map, eval_finsetSum, ← list_map_range_sum]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have hc' := List.mem_range.mp hc
  simp only [Function.comp_apply]
  rw [EF3.toK3_mul, eval_mul]
  congr 1
  · rw [EF3.toK3_foldl_mul2, list_map_filter_prod, zpPoly3, eval_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    rw [EF3.toK3_inv, vanishingAt_toK3, vanishingAt_toK3, EF3.toK3_ofBase,
      chunk_shift_toF _ _ _ (by omega), chunk_shift_toF _ _ _ (by omega), eval_mul, eval_C]
  · rw [ofExtCoeffs_toK3_sum, quotColK3, eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hO.quot i hi c (by rw [numChunks]; exact hc') k (Finset.mem_range.mp hk), eval_mul,
      eval_C]

theorem extract_getD (flat : Array EF3) (c k : ℕ) (hk : k < 3) (h : 3 * c + 3 ≤ flat.size) :
    (flat.extract (3 * c) (3 * c + 3)).getD k EF3.zero = flat.getD (3 * c + k) EF3.zero := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  rw [ite_eq_left (by omega)]

theorem recompose_getD (flat : Array EF3) (c : ℕ) (h : c < flat.size / 3) :
    ((recompose flat).getD c EF3.zero).toK3 =
      ∑ k ∈ Finset.range 3, (flat.getD (3 * c + k) EF3.zero).toK3 * ω3 ^ k := by
  unfold recompose
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ite_eq_left h]
  try simp only [Option.map_some, Option.getD_some]
  rw [ofExtCoeffs_toK3_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [extract_getD flat c k (Finset.mem_range.mp hk) (by omega)]

/-! ## The assignment at `ζ` -/

/-- Away from the subgroup, the executable selectors are the selector polynomials. -/
theorem assignmentAt_toK3 (cnf : Cnf) (sh : Shard) (ch : Challenges) (O : Oracles)
    (hO : Opens sh ch.zeta O) (hshape : shapeOK cnf sh.spec sh.proof = true)
    (i : ℕ) (hi : i < sh.numInst)
    (hz : (EF3.powTwo (sh.db i) ch.zeta - EF3.one).toK3 ≠ 0) (v : Var)
    (hv : validVar (sh.air i) v = true) :
    (assignmentAt sh ch i v).toK3 =
      (polyAssign O sh.shape sh.terminalK3 ch.toK3 i v).eval ch.toK3.zeta := by
  have hS := shapeFacts_of hshape
  have hdb : sh.db i ≤ 32 := hS.db_le i hi
  have hzval : (EF3.powTwo (sh.db i) ch.zeta - EF3.one).toK3 =
      ch.toK3.zeta ^ (2 ^ sh.db i) - 1 := by
    rw [EF3.toK3_sub, EF3.toK3_powTwo, EF3.toK3_one]; rfl
  have hz' : ch.toK3.zeta ^ (2 ^ sh.db i) - 1 ≠ 0 := hzval ▸ hz
  have hgInv : (EF3.ofBase (twoAdicGen (sh.db i)).inv).toK3 = ι3 (ωF (sh.db i))⁻¹ := by
    rw [EF3.toK3_ofBase, FE.toF_inv]; rfl
  have hζ : ch.zeta.toK3 = ch.toK3.zeta := rfl
  have hS1 : (sh.shape).db i = sh.db i := rfl
  match v, hv with
  | .main false c, hv => exact (hO.main i hi c (by simpa [validVar] using hv)).1
  | .main true c, hv =>
    simp only [polyAssign, shiftK3_eval]
    exact (hO.main i hi c (by simpa [validVar] using hv)).2
  | .pre false c, hv => exact (hO.pre i hi c (by simpa [validVar] using hv)).1
  | .pre true c, hv =>
    simp only [polyAssign, shiftK3_eval]
    exact (hO.pre i hi c (by simpa [validVar] using hv)).2
  | .perm false c, hv =>
    have hc : c < (sh.air i).lookups.length + 1 := by simpa [validVar] using hv
    have hlt : c < (sh.inst i).permutationLocal.size / 3 := by
      rw [Shard.inst, hS.permLocal i hi, permWidth]
      simp only [Shard.air] at hc
      omega
    show ((recompose (sh.inst i).permutationLocal).getD c EF3.zero).toK3 = _
    rw [recompose_getD _ _ hlt]
    simp only [polyAssign, permColK3, eval_finsetSum, eval_mul, eval_C]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(hO.perm i hi (3 * c + k) (by
      rw [permWidth]; have := Finset.mem_range.mp hk; omega)).1]
    rfl
  | .perm true c, hv =>
    have hc : c < (sh.air i).lookups.length + 1 := by simpa [validVar] using hv
    have hlt : c < (sh.inst i).permutationNext.size / 3 := by
      rw [Shard.inst, hS.permNext i hi, permWidth]
      simp only [Shard.air] at hc
      omega
    show ((recompose (sh.inst i).permutationNext).getD c EF3.zero).toK3 = _
    rw [recompose_getD _ _ hlt]
    simp only [polyAssign, shiftK3_eval, permColK3, eval_finsetSum, eval_mul, eval_C]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(hO.perm i hi (3 * c + k) (by
      rw [permWidth]; have := Finset.mem_range.mp hk; omega)).2]
    rfl
  | .pub k, _ =>
    show (EF3.ofBase ((sh.spec.publicValues.getD i []).getD k FE.zero)).toK3 = _
    simp only [polyAssign, eval_C, EF3.toK3_ofBase]
    rw [show (sh.shape).pub i = sh.pubF i from rfl, pubF_getD]
  | .isFirst, _ =>
    show ((EF3.powTwo (sh.db i) ch.zeta - EF3.one) / (ch.zeta - EF3.one)).toK3 = _
    rw [EF3.toK3_div, hzval, EF3.toK3_sub, EF3.toK3_one, hζ]
    have hne : ch.toK3.zeta - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; apply hz'; rw [h, one_pow, sub_self]
    have := lagSel3_mul 1 ch.toK3.zeta (2 ^ sh.db i)
    rw [one_pow] at this
    simp only [polyAssign, hS1]
    rw [← this]; field_simp
  | .isLast, _ =>
    show ((EF3.powTwo (sh.db i) ch.zeta - EF3.one) /
      (ch.zeta - EF3.ofBase (twoAdicGen (sh.db i)).inv)).toK3 = _
    rw [EF3.toK3_div, hzval, EF3.toK3_sub, hgInv, hζ]
    have hrn : (ι3 (ωF (sh.db i))⁻¹) ^ (2 ^ sh.db i) = 1 := by
      rw [← map_pow, inv_pow, ωF_pow_n hdb, inv_one, map_one]
    have hne : ch.toK3.zeta - ι3 (ωF (sh.db i))⁻¹ ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; apply hz'; rw [h, hrn, sub_self]
    have := lagSel3_mul (ι3 (ωF (sh.db i))⁻¹) ch.toK3.zeta (2 ^ sh.db i)
    rw [hrn] at this
    simp only [polyAssign, hS1]
    rw [← this, mul_div_cancel_left₀ _ hne]
  | .isTrans, _ =>
    show (ch.zeta - EF3.ofBase (twoAdicGen (sh.db i)).inv).toK3 = _
    simp only [polyAssign, eval_sub, eval_X, eval_C]
    rw [EF3.toK3_sub, hgInv, hζ]
    rfl
  | .beta, _ => simp only [polyAssign, eval_C]; rfl
  | .busPrefix b, _ =>
    show (ch.alphaL + EF3.ofBase (FE.ofNat (b + 1)) * EF3.powTwo 2 ch.betaL).toK3 = _
    simp only [polyAssign, eval_C]
    rw [EF3.toK3_add, EF3.toK3_mul, EF3.toK3_ofBase, EF3.toK3_powTwo, FE.toF_ofNat, map_natCast]
    rfl
  | .terminal, _ => simp only [polyAssign, eval_C]; rfl
  | .mask, _ => show EF3.zero.toK3 = _; simp only [polyAssign, eval_C]; exact EF3.toK3_zero
  | .gamma, _ => show EF3.zero.toK3 = _; simp only [polyAssign, eval_C]; exact EF3.toK3_zero

/-- **The out-of-domain check of a shard.** -/
theorem idPoly_eval_zeta (cnf : Cnf) (sh : Shard) (ch : Challenges) (O : Oracles)
    (hO : Opens sh ch.zeta O) (hshape : shapeOK cnf sh.spec sh.proof = true) (i : ℕ)
    (hi : i < sh.numInst) (hood : oodOK sh ch i = true) :
    (idPoly O sh.shape sh.terminalK3 ch.toK3 i).eval ch.toK3.zeta = 0 := by
  have hlc : (sh.air i).logChunks ≤ 1 := logChunks_le_one hi
  simp only [oodOK, Bool.and_eq_true, Bool.not_eq_true'] at hood
  obtain ⟨hzh, heq⟩ := hood
  set zh := EF3.powTwo (sh.proof.degreeBits[i]!) ch.zeta - EF3.one with hzh_def
  have hzK : zh.toK3 ≠ 0 := by
    intro h; rw [← EF3.isZero_iff] at h; rw [h] at hzh; exact Bool.noConfusion hzh
  have hzval : zh.toK3 = ch.toK3.zeta ^ (2 ^ sh.db i) - 1 := by
    rw [hzh_def, EF3.toK3_sub, EF3.toK3_powTwo, EF3.toK3_one]; rfl
  rw [EF3.beq_iff, EF3.toK3_mul, EF3.toK3_inv, EF3.toK3_foldConstraints] at heq
  have hq := quotientAt_toK3 sh ch.zeta O hO i hi hlc
  have hN : hornerFold ch.alpha.toK3
      (((sh.air i).constraints.map (Expr.eval (assignmentAt sh ch i))).map EF3.toK3) =
      (numPoly O sh.shape sh.terminalK3 ch.toK3 i).eval ch.toK3.zeta := by
    rw [numPoly, ← Polynomial.coe_evalRingHom, hornerFold_map]
    simp only [List.map_map, Polynomial.coe_evalRingHom, eval_C]
    congr 1
    refine List.map_congr_left fun C hC => ?_
    simp only [Function.comp_apply]
    rw [EF3.toK3_eval, Expr.eval_polyEval]
    exact Expr.eval_congr _ _ _ (fun v hv => assignmentAt_toK3 cnf sh ch O hO hshape i hi hzK v hv)
      C (by
        have hi' : i < (shardAirs sh.spec.withInput).length := hi
        exact constraints_valid hi' C hC)
  have hN' : hornerFold ch.alpha.toK3
      ((((sh.spec.airs.getD i default).constraints.map
        (Expr.eval (assignmentAt sh ch i))).map EF3.toK3)) =
      (numPoly O sh.shape sh.terminalK3 ch.toK3 i).eval ch.toK3.zeta := hN
  rw [hN'] at heq
  have hsd : (sh.shape).db i = sh.db i := rfl
  rw [idPoly, hsd, eval_sub, eval_mul, eval_sub, eval_pow, eval_X, eval_one, ← hzval]
  have hq' : (quotientAt sh.proof.degreeBits[i]! (sh.spec.airs.getD i default).logChunks
      sh.proof.instances[i]!.base.quotientChunks ch.zeta).toK3 =
      (quotPoly O sh.shape i).eval ch.toK3.zeta := hq
  rw [hq'] at heq
  rw [← heq]
  field_simp
  ring

end Verifier.V4
