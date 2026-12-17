import Verifier.V4.Proof.BridgeAirs

/-!
# From the identity polynomial to the rows (one shard)

The v4 copy of `Verifier/Proof/Rowwise.lean`: if `idPoly = N − Z_H·Q` is the zero
polynomial then `N` vanishes on the trace subgroup, a good `α` makes every constraint vanish
on every row (`constraints_vanish_on_rows`), and for the base constraints — selector-free or
a selector times a selector-free expression — this is `AirRowsOK` (`Verifier/Proof/Rows.lean`) for the trace the
oracles determine (`airRowsOK_of_vanish`).
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

variable (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3)

theorem constraints_vanish_on_rows (hdb : ∀ i < S.airs.length, S.db i ≤ 32)
    (hid : ∀ i < S.airs.length, idPoly O S τ ch i = 0) (hα : GoodAlpha O S τ ch) :
    ∀ i < S.airs.length, ∀ j < 2 ^ S.db i, ∀ C ∈ (S.air i).constraints,
      (C.eval (polyAssign O S τ ch i)).eval (ι3 (ωF (S.db i) ^ j)) = 0 := by
  intro i hi j hj e he
  have hfold : ∀ j < 2 ^ S.db i, hornerFold ch.alpha (rowValues O S τ ch i j) = 0 := by
    intro j _
    set x := ι3 (ωF (S.db i) ^ j)
    have hN : (numPoly O S τ ch i).eval x = 0 := by
      have h0 := hid i hi
      rw [idPoly, sub_eq_zero] at h0
      rw [h0, eval_mul, eval_sub, eval_pow, eval_X, eval_one, ι3_ωpow_pow_n (hdb i hi),
        sub_self, zero_mul]
    have := hornerFold_map (Polynomial.evalRingHom x) (Polynomial.C ch.alpha)
      ((S.air i).constraints.map (Expr.eval (polyAssign O S τ ch i)))
    rw [numPoly] at hN
    rw [← Polynomial.coe_evalRingHom, this] at hN
    simp only [List.map_map, Function.comp_def, Polynomial.coe_evalRingHom, eval_C] at hN
    exact hN
  exact hα i hi hfold j hj _ (List.mem_map_of_mem (f := fun C =>
    (C.eval (polyAssign O S τ ch i)).eval (ι3 (ωF (S.db i) ^ j))) he)

/-- Two assignments that agree on base variables and on which selectors vanish give the
same verdict on a gated constraint. -/
theorem gated_eval_zero {ρ₁ ρ₂ : Var → K3} (hbase : ∀ v, baseVar v = true → ρ₁ v = ρ₂ v)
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

/-- Every base constraint of every instance vanishes on every row of the trace the oracles
determine. -/
theorem airRowsOK_of_vanish {w : Bool} (hairs : S.airs = shardAirs w)
    (hdb : ∀ i < S.airs.length, S.db i ≤ 32)
    (hvan : ∀ i < S.airs.length, ∀ j < 2 ^ S.db i, ∀ C ∈ (S.air i).constraints,
      (C.eval (polyAssign O S τ ch i)).eval (ι3 (ωF (S.db i) ^ j)) = 0) :
    ∀ i < S.airs.length, AirRowsOK (S.air i) (2 ^ S.db i) (mainCell O S i) (preCell O S i)
      (S.pub i) := by
  intro i hi j hj C hC
  have hdbi := hdb i hi
  have h1 := hvan i hi j hj C (List.mem_append_left _ hC)
  rw [Expr.eval_polyEval] at h1
  have hg : gatedOK C = true := by
    have hi' : i < (shardAirs w).length := hairs ▸ hi
    have := base_gated hi' C
    simp only [ShardShape.air, hairs] at hC
    exact this hC
  have h2 := gated_eval_zero (ρ₂ := fun v =>
      ι3 (rowAssign (2 ^ S.db i) (mainCell O S i) (preCell O S i) (S.pub i) j v))
    (fun v hv => polyAssign_row_base O S τ ch hdbi v hv) ?_ ?_ ?_ C hg h1
  · rw [← Expr.eval_map] at h2
    exact (map_eq_zero_iff ι3 ι3_injective').mp h2
  · simp only [polyAssign, rowAssign, isFirst_row3 hdbi hj]
    have h2 : (2 : K3) ≠ 0 := by simpa using two_pow_ne_zero_K3 (db := 1) (by norm_num)
    split_ifs <;> simp [h2]
  · simp only [polyAssign, rowAssign, isLast_row3 hdbi hj]
    split_ifs with h <;> simp [h]
  · simp only [polyAssign, rowAssign, eval_sub, eval_X, eval_C, isTrans_row3 hdbi hj]
    split_ifs with h <;> simp [h]

end Verifier.V4
