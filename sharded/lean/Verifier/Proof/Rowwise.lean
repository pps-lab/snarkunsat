import Verifier.Proof.Roots
import Verifier.Proof.Rows

/-!
# From the identity polynomial to the rows

If `idPoly = N − Z_H·Q` is the zero polynomial then `N` vanishes on the trace subgroup; on
each row the value of `N` is the α-fold of the constraint values, so a good `α` makes every
constraint vanish on every row (`constraints_vanish_on_rows`).  For the base constraints,
which are each either selector-free or a selector times a selector-free expression, this is
exactly `AirRowsOK` for the trace the oracles determine (`airRowsOK_of_vanish`).
-/

namespace Verifier

open Polynomial Soundness.Model

variable (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK)

/-! ## Polynomial variables on a row -/

theorem liftK_eval_ι (p : Fp[X]) (y : Fp) : (liftK p).eval (ι y) = ι (p.eval y) := by
  rw [liftK, Polynomial.eval_map, Polynomial.eval₂_at_apply]

theorem shiftK_eval (db : ℕ) (p : K[X]) (x : K) :
    (shiftK db p).eval x = p.eval (ι (ωF db) * x) := by
  simp [shiftK, Polynomial.eval_comp]

theorem shift_row (hdb : db ≤ 32) (j : ℕ) :
    ι (ωF db) * ι (ωF db ^ j) = ι (ωF db ^ ((j + 1) % 2 ^ db)) := by
  rw [← map_mul, ← pow_succ', ωF_pow_mod hdb]

/-- Base variables: main and preprocessed cells and public values. -/
def baseVar : Var → Bool
  | .main _ _ => true
  | .pre _ _ => true
  | .pub _ => true
  | _ => false

theorem polyAssign_row_base {i j : ℕ} (hdb : S.db i ≤ 32) (v : Var) (hv : baseVar v = true) :
    (polyAssign O S τ ch i v).eval (ι (ωF (S.db i) ^ j)) =
      ι (rowAssign (2 ^ S.db i) (mainCell O S i) (preCell O S i) (S.pub i) j v) := by
  match v, hv with
  | .main false c, _ => simp only [polyAssign, rowAssign, mainCell]; exact liftK_eval_ι _ _
  | .main true c, _ =>
    simp only [polyAssign, rowAssign, shiftK_eval, shift_row hdb, liftK_eval_ι, mainCell]
  | .pre false c, _ => simp only [polyAssign, rowAssign, preCell]; exact liftK_eval_ι _ _
  | .pre true c, _ =>
    simp only [polyAssign, rowAssign, shiftK_eval, shift_row hdb, liftK_eval_ι, preCell]
  | .pub k, _ => simp [polyAssign, rowAssign]

/-! ## Every constraint vanishes on every row -/

theorem constraints_vanish_on_rows (hdb : ∀ i < 5, S.db i ≤ 32)
    (hid : ∀ i < 5, idPoly O S τ ch i = 0) (hα : GoodAlpha O S τ ch) :
    ∀ i < 5, ∀ j < 2 ^ S.db i, ∀ C ∈ (airs.getD i default).constraints,
      (C.eval (polyAssign O S τ ch i)).eval (ι (ωF (S.db i) ^ j)) = 0 := by
  intro i hi j hj e he
  have hfold : ∀ j < 2 ^ S.db i, hornerFold ch.alpha (rowValues O S τ ch i j) = 0 := by
    intro j _
    set x := ι (ωF (S.db i) ^ j)
    have hN : (numPoly O S τ ch i).eval x = 0 := by
      have h0 := hid i hi
      rw [idPoly, sub_eq_zero] at h0
      rw [h0, eval_mul, eval_sub, eval_pow, eval_X, eval_one, ι_ωpow_pow_n (hdb i hi), sub_self,
        zero_mul]
    have := hornerFold_map (Polynomial.evalRingHom x) (Polynomial.C ch.alpha)
      ((airs.getD i default).constraints.map (Expr.eval (polyAssign O S τ ch i)))
    rw [numPoly] at hN
    rw [← Polynomial.coe_evalRingHom, this] at hN
    simp only [List.map_map, Function.comp_def, Polynomial.coe_evalRingHom, eval_C] at hN
    exact hN
  exact hα i hi hfold j hj _ (List.mem_map_of_mem (f := fun C =>
    (C.eval (polyAssign O S τ ch i)).eval (ι (ωF (S.db i) ^ j))) he)

/-! ## Base constraints: selectors are only ever a top-level gate -/

/-- Selector-free, or a single selector times a selector-free expression. -/
def gatedOK : Expr → Bool
  | .mul (.var .isFirst) e => e.varsOK baseVar
  | .mul (.var .isLast) e => e.varsOK baseVar
  | .mul (.var .isTrans) e => e.varsOK baseVar
  | e => e.varsOK baseVar

theorem base_gated : ∀ i < 5, ∀ C ∈ (airs.getD i default).base, gatedOK C = true := by
  intro i hi
  interval_cases i <;> decide

/-- Two assignments that agree on base variables and on which selectors vanish give the
same verdict on a gated constraint. -/
theorem gated_eval_zero {ρ₁ ρ₂ : Var → K} (hbase : ∀ v, baseVar v = true → ρ₁ v = ρ₂ v)
    (hF : ρ₁ .isFirst = 0 ↔ ρ₂ .isFirst = 0) (hL : ρ₁ .isLast = 0 ↔ ρ₂ .isLast = 0)
    (hT : ρ₁ .isTrans = 0 ↔ ρ₂ .isTrans = 0) (C : Expr) (hC : gatedOK C = true)
    (h : C.eval ρ₁ = 0) : C.eval ρ₂ = 0 := by
  have key : ∀ (s : Var) (e : Expr), (ρ₁ s = 0 ↔ ρ₂ s = 0) → e.varsOK baseVar = true →
      (Expr.mul (.var s) e).eval ρ₁ = 0 → (Expr.mul (.var s) e).eval ρ₂ = 0 := by
    intro s e hs he h
    simp only [Expr.eval] at h ⊢
    rw [Expr.eval_congr baseVar ρ₁ ρ₂ hbase e he] at h
    rcases mul_eq_zero.mp h with h | h
    · rw [hs.mp h, zero_mul]
    · rw [h, mul_zero]
  match C, hC with
  | .mul (.var .isFirst) e, hC => exact key _ e hF hC h
  | .mul (.var .isLast) e, hC => exact key _ e hL hC h
  | .mul (.var .isTrans) e, hC => exact key _ e hT hC h
  | .var _, hC | .const _, hC | .add _ _, hC | .sub _ _, hC | .neg _, hC
  | .mul (.const _) _, hC | .mul (.add _ _) _, hC | .mul (.sub _ _) _, hC
  | .mul (.mul _ _) _, hC | .mul (.neg _) _, hC
  | .mul (.var (.main _ _)) _, hC | .mul (.var (.pre _ _)) _, hC
  | .mul (.var (.perm _ _)) _, hC | .mul (.var (.pub _)) _, hC
  | .mul (.var .beta) _, hC | .mul (.var (.busPrefix _)) _, hC
  | .mul (.var .terminal) _, hC =>
    rwa [← Expr.eval_congr baseVar ρ₁ ρ₂ hbase _ hC]

theorem airRowsOK_of_vanish (hdb : ∀ i < 5, S.db i ≤ 32)
    (hvan : ∀ i < 5, ∀ j < 2 ^ S.db i, ∀ C ∈ (airs.getD i default).constraints,
      (C.eval (polyAssign O S τ ch i)).eval (ι (ωF (S.db i) ^ j)) = 0) :
    ∀ i < 5, AirRowsOK (airs.getD i default) (2 ^ S.db i) (mainCell O S i) (preCell O S i)
      (S.pub i) := by
  intro i hi j hj C hC
  have hdbi := hdb i hi
  have h1 := hvan i hi j hj C (List.mem_append_left _ hC)
  rw [Expr.eval_polyEval] at h1
  have h2 := gated_eval_zero (ρ₂ := fun v =>
      ι (rowAssign (2 ^ S.db i) (mainCell O S i) (preCell O S i) (S.pub i) j v))
    (fun v hv => polyAssign_row_base O S τ ch hdbi v hv) ?_ ?_ ?_ C (base_gated i hi C hC) h1
  · rw [← Expr.eval_map] at h2
    exact (map_eq_zero_iff ι (algebraMap Fp K).injective).mp h2
  · simp only [polyAssign, rowAssign, isFirst_row hdbi hj]
    have h2 : (2 : K) ≠ 0 := by simpa using two_pow_ne_zero_K (db := 1) (by norm_num)
    split_ifs <;> simp [h2]
  · simp only [polyAssign, rowAssign, isLast_row hdbi hj]
    split_ifs with h <;> simp [h]
  · simp only [polyAssign, rowAssign, eval_sub, eval_X, eval_C, isTrans_row hdbi hj]
    split_ifs with h <;> simp [h]

end Verifier
