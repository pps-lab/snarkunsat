import Verifier.Proof.Iop
import Verifier.Proof.Roots
import Verifier.Proof.Shape
import Verifier.Proof.LogUp

/-!
# The out-of-domain check is a statement about polynomials

`oodOK` compares, at the sampled `ζ`, the α-folded constraints divided by `Z_H(ζ)` with the
quotient recomposed from its chunks.  Reading every executable quantity in `K`
(`GoldilocksSpec`), and every opened value as the committed polynomial's value (`Opens`),
that comparison is exactly `idPoly(ζ) = 0` (`idPoly_eval_zeta`).
-/

namespace Verifier

open Polynomial Soundness.Model

/-! ## Evaluating constraints on words -/

theorem EF.toK_eval (ρ : Var → EF) (e : Expr) :
    (e.eval ρ).toK = e.eval (fun v => (ρ v).toK) := by
  induction e with
  | var v => rfl
  | const c => exact EF.toK_intCast c
  | add a b iha ihb => simp only [Expr.eval]; rw [EF.toK_add, iha, ihb]
  | sub a b iha ihb => simp only [Expr.eval]; rw [EF.toK_sub, iha, ihb]
  | mul a b iha ihb => simp only [Expr.eval]; rw [EF.toK_mul, iha, ihb]
  | neg a iha => simp only [Expr.eval]; rw [EF.toK_neg, iha]

theorem EF.toK_foldConstraints (α : EF) (vs : List EF) :
    (foldConstraints α vs).toK = hornerFold α.toK (vs.map EF.toK) := by
  unfold foldConstraints hornerFold
  suffices h : ∀ acc : EF, (vs.foldl (fun acc v => acc * α + v) acc).toK =
      (vs.map EF.toK).foldl (fun acc v => acc * α.toK + v) acc.toK by
    simpa [EF.toK_zero] using h EF.zero
  induction vs with
  | nil => intro acc; rfl
  | cons v vs ih =>
    intro acc
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih, EF.toK_add, EF.toK_mul]

/-! ## Variables -/

/-- The variables an AIR's constraints may mention, with in-range column indices. -/
def validVar (a : Air) : Var → Bool
  | .main _ c => c < a.mainWidth
  | .pre _ c => c < a.preWidth
  | .perm _ c => c < a.lookups.length + 1
  | _ => true

theorem constraints_valid : ∀ i < 5, ∀ C ∈ (airs.getD i default).constraints,
    C.varsOK (validVar (airs.getD i default)) = true := by
  intro i hi
  interval_cases i <;> decide

/-- The public values, read in `Fp`. -/
theorem pub_values_toF (pub : Publics) (i k : ℕ) :
    ((pub.values.getD i []).getD k FE.zero).toF = (pubsF pub.idStart pub.idEnd i).getD k 0 := by
  rcases i with _ | _ | _ | _ | _ | i <;>
    rcases k with _ | _ | _ | k <;>
    simp [Publics.values, pubsF, FE.toF_ofNat, FE.toF_one, FE.toF_zero]

theorem vanishingAt_toK (s : FE) (db : ℕ) (x : EF) :
    (vanishingAt s db x).toK = (vanPoly s.toF db).eval x.toK := by
  simp [vanishingAt, vanPoly, EF.toK_sub, EF.toK_powTwo, EF.toK_smul, EF.toK_one, FE.toF_inv]

theorem EF.toK_foldl_mul2 {α : Type} (g h : α → EF) (l : List α) :
    (l.foldl (fun acc j => acc * g j * h j) EF.one).toK =
      (l.map fun j => (g j).toK * (h j).toK).prod := by
  suffices hs : ∀ a : EF, (l.foldl (fun acc j => acc * g j * h j) a).toK =
      a.toK * (l.map fun j => (g j).toK * (h j).toK).prod by simpa [EF.toK_one] using hs EF.one
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ih, EF.toK_mul, EF.toK_mul]; ring

theorem chunk_shift_toF (db lc c : ℕ) (hc : c < 2 ^ 64) :
    (GEN * (twoAdicGen (db + lc)).pow c.toUInt64).toF = chunkShift db lc c := by
  rw [FE.toF_mul, FE.toF_GEN, FE.toF_pow, chunkShift, ωF]
  congr 2
  exact UInt64.toNat_ofNat_of_lt' hc

theorem quotientAt_toK (r : Run) (O : Oracles) (hO : Opens r O) (i : ℕ) (hi : i < 5)
    (hdb : r.shape.db i ≤ 32) :
    (quotientAt (r.shape.db i) (airs.getD i default).logChunks (r.inst i).base.quotientChunks
      r.ch.zeta).toK = (quotPoly O r.shape i).eval r.challengesK.zeta := by
  have hlc : (airs.getD i default).logChunks ≤ 1 := by interval_cases i <;> decide
  have hn : 2 ^ (airs.getD i default).logChunks ≤ 2 := by
    calc 2 ^ (airs.getD i default).logChunks ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hlc
      _ = 2 := by norm_num
  unfold quotientAt quotPoly
  rw [EF.toK_sum, List.map_map, eval_finsetSum, ← list_map_range_sum]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have hc' := List.mem_range.mp hc
  simp only [Function.comp_apply]
  rw [EF.toK_mul, EF.toK_ofCoeffs, eval_mul, eval_add, eval_mul, eval_C]
  congr 1
  · rw [EF.toK_foldl_mul2, list_map_filter_prod, zpPoly, eval_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    rw [EF.toK_inv, vanishingAt_toK, vanishingAt_toK, EF.toK_ofBase,
      chunk_shift_toF _ _ _ (by omega), chunk_shift_toF _ _ _ (by omega), eval_mul, eval_C]
    rfl
  · have h0 := hO.quot i hi c (by rw [numChunks]; exact hc') 0 (by norm_num)
    have h1 := hO.quot i hi c (by rw [numChunks]; exact hc') 1 (by norm_num)
    rw [h0, h1]; ring

theorem recompose_getD (flat : Array EF) (c : ℕ) (h : c < flat.size / 2) :
    (recompose flat).getD c EF.zero =
      EF.ofCoeffs (flat.getD (2 * c) EF.zero) (flat.getD (2 * c + 1) EF.zero) := by
  unfold recompose
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ite_eq_left h]
  rfl

/-- Away from the subgroup, the executable selectors are the selector polynomials. -/
theorem assignmentAt_toK (r : Run) (O : Oracles) (hO : Opens r O) (hshape : shapeOK r.pub r.cert.proof = true)
    (i : ℕ) (hi : i < 5)
    (hz : (EF.powTwo (r.shape.db i) r.ch.zeta - EF.one).toK ≠ 0) (v : Var)
    (hv : validVar (airs.getD i default) v = true) :
    (assignmentAt r.pub r.cert.proof r.ch i v).toK =
      (polyAssign O r.shape r.terminalsK r.challengesK i v).eval r.challengesK.zeta := by
  have hS := shapeFacts_of hshape
  have hdb : r.shape.db i ≤ 32 := hS.db_le i hi
  have hzval : (EF.powTwo (r.shape.db i) r.ch.zeta - EF.one).toK =
      r.challengesK.zeta ^ (2 ^ r.shape.db i) - 1 := by
    rw [EF.toK_sub, EF.toK_powTwo, EF.toK_one]; rfl
  have hz' : r.challengesK.zeta ^ (2 ^ r.shape.db i) - 1 ≠ 0 := hzval ▸ hz
  have hgInv : (EF.ofBase (twoAdicGen (r.shape.db i)).inv).toK = ι (ωF (r.shape.db i))⁻¹ := by
    rw [EF.toK_ofBase, FE.toF_inv]; rfl
  have hζ : r.ch.zeta.toK = r.challengesK.zeta := rfl
  match v, hv with
  | .main false c, hv => exact (hO.main i hi c (by simpa [validVar] using hv)).1
  | .main true c, hv =>
    simp only [polyAssign, shiftK_eval]
    exact (hO.main i hi c (by simpa [validVar] using hv)).2
  | .pre false c, hv => exact (hO.pre i hi c (by simpa [validVar] using hv)).1
  | .pre true c, hv =>
    simp only [polyAssign, shiftK_eval]
    exact (hO.pre i hi c (by simpa [validVar] using hv)).2
  | .perm false c, hv =>
    have hc : c < (airs.getD i default).lookups.length + 1 := by simpa [validVar] using hv
    have hlt : c < (r.inst i).permutationLocal.size / 2 := by
      rw [show r.inst i = r.cert.proof.instances[i]! from rfl, hS.permLocal i hi, permWidth]
      omega
    have h0 := (hO.perm i hi (2 * c) (by rw [permWidth]; omega)).1
    have h1 := (hO.perm i hi (2 * c + 1) (by rw [permWidth]; omega)).1
    show ((recompose (r.inst i).permutationLocal).getD c EF.zero).toK = _
    rw [recompose_getD _ _ hlt, EF.toK_ofCoeffs, h0, h1]
    simp only [polyAssign, permColK, eval_add, eval_mul, eval_C]
    ring
  | .perm true c, hv =>
    have hc : c < (airs.getD i default).lookups.length + 1 := by simpa [validVar] using hv
    have hlt : c < (r.inst i).permutationNext.size / 2 := by
      rw [show r.inst i = r.cert.proof.instances[i]! from rfl, hS.permNext i hi, permWidth]
      omega
    have h0 := (hO.perm i hi (2 * c) (by rw [permWidth]; omega)).2
    have h1 := (hO.perm i hi (2 * c + 1) (by rw [permWidth]; omega)).2
    show ((recompose (r.inst i).permutationNext).getD c EF.zero).toK = _
    rw [recompose_getD _ _ hlt, EF.toK_ofCoeffs, h0, h1]
    simp only [polyAssign, shiftK_eval, permColK, eval_add, eval_mul, eval_C]
    ring
  | .pub k, _ =>
    show (EF.ofBase ((r.pub.values.getD i []).getD k FE.zero)).toK = _
    simp only [polyAssign, eval_C, EF.toK_ofBase]
    rw [pub_values_toF]; rfl
  | .isFirst, _ =>
    show ((EF.powTwo (r.shape.db i) r.ch.zeta - EF.one) / (r.ch.zeta - EF.one)).toK = _
    rw [EF.toK_div, hzval, EF.toK_sub, EF.toK_one, hζ]
    have hne : r.challengesK.zeta - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; apply hz'; rw [h, one_pow, sub_self]
    have := lagSel_mul 1 r.challengesK.zeta (2 ^ r.shape.db i)
    rw [one_pow] at this
    simp only [polyAssign]
    rw [← this]; field_simp
  | .isLast, _ =>
    show ((EF.powTwo (r.shape.db i) r.ch.zeta - EF.one) /
      (r.ch.zeta - EF.ofBase (twoAdicGen (r.shape.db i)).inv)).toK = _
    rw [EF.toK_div, hzval, EF.toK_sub, hgInv, hζ]
    have hrn : (ι (ωF (r.shape.db i))⁻¹) ^ (2 ^ r.shape.db i) = 1 := by
      rw [← map_pow, inv_pow, ωF_pow_n hdb, inv_one, map_one]
    have hne : r.challengesK.zeta - ι (ωF (r.shape.db i))⁻¹ ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; apply hz'; rw [h, hrn, sub_self]
    have := lagSel_mul (ι (ωF (r.shape.db i))⁻¹) r.challengesK.zeta (2 ^ r.shape.db i)
    rw [hrn] at this
    simp only [polyAssign]
    rw [← this, mul_div_cancel_left₀ _ hne]
  | .isTrans, _ =>
    show (r.ch.zeta - EF.ofBase (twoAdicGen (r.shape.db i)).inv).toK = _
    simp only [polyAssign, eval_sub, eval_X, eval_C]
    rw [EF.toK_sub, hgInv, hζ]
  | .beta, _ => simp only [polyAssign, eval_C]; rfl
  | .busPrefix b, _ =>
    show (r.ch.alphaL + EF.ofBase (FE.ofNat (b + 1)) * EF.powTwo 2 r.ch.betaL).toK = _
    simp only [polyAssign, eval_C]
    rw [EF.toK_add, EF.toK_mul, EF.toK_ofBase, EF.toK_powTwo, FE.toF_ofNat, map_natCast]
    rfl
  | .terminal, _ => simp only [polyAssign, eval_C]; rfl
  | .mask, _ => show EF.zero.toK = _; simp only [polyAssign, eval_C]; exact EF.toK_zero
  | .gamma, _ => show EF.zero.toK = _; simp only [polyAssign, eval_C]; exact EF.toK_zero

/-- **The out-of-domain check.** -/
theorem idPoly_eval_zeta (r : Run) (O : Oracles) (hO : Opens r O)
    (hshape : shapeOK r.pub r.cert.proof = true) (i : ℕ) (hi : i < 5)
    (hood : oodOK r.pub r.cert.proof r.ch i = true) :
    (idPoly O r.shape r.terminalsK r.challengesK i).eval r.challengesK.zeta = 0 := by
  have hdb : r.shape.db i ≤ 32 := (shapeFacts_of hshape).db_le i hi
  simp only [oodOK, Bool.and_eq_true, Bool.not_eq_true'] at hood
  obtain ⟨hzh, heq⟩ := hood
  set zh := EF.powTwo (r.cert.proof.degreeBits[i]!) r.ch.zeta - EF.one with hzh_def
  have hzK : zh.toK ≠ 0 := by
    intro h; rw [← EF.isZero_iff] at h; rw [h] at hzh; exact Bool.noConfusion hzh
  have hzval : zh.toK = r.challengesK.zeta ^ (2 ^ r.shape.db i) - 1 := by
    rw [hzh_def, EF.toK_sub, EF.toK_powTwo, EF.toK_one]; rfl
  rw [EF.beq_iff, EF.toK_mul, EF.toK_inv, EF.toK_foldConstraints] at heq
  have hq := quotientAt_toK r O hO i hi hdb
  have hN : hornerFold r.ch.alpha.toK
      (((airs.getD i default).constraints.map (Expr.eval (assignmentAt r.pub r.cert.proof r.ch i))).map
        EF.toK) = (numPoly O r.shape r.terminalsK r.challengesK i).eval r.challengesK.zeta := by
    rw [numPoly, ← Polynomial.coe_evalRingHom, hornerFold_map]
    simp only [List.map_map, Polynomial.coe_evalRingHom, eval_C]
    congr 1
    refine List.map_congr_left fun C hC => ?_
    simp only [Function.comp_apply]
    rw [EF.toK_eval, Expr.eval_polyEval]
    exact Expr.eval_congr _ _ _ (fun v hv => assignmentAt_toK r O hO hshape i hi hzK v hv) C
      (constraints_valid i hi C hC)
  rw [hN] at heq
  rw [idPoly, eval_sub, eval_mul, eval_sub, eval_pow, eval_X, eval_one, ← hzval]
  have hq' : (quotientAt r.cert.proof.degreeBits[i]! (airs.getD i default).logChunks
      r.cert.proof.instances[i]!.base.quotientChunks r.ch.zeta).toK =
      (quotPoly O r.shape i).eval r.challengesK.zeta := hq
  rw [hq'] at heq
  rw [← heq]
  field_simp
  ring

end Verifier
