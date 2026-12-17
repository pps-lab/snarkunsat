import Verifier.V4.Proof.Zk.Ood

/-!
# From the ZK identity polynomial to the rows (one ZK shard)

The ZK copy of `V4/Proof/Rowwise.lean`, at the row shape's (base, trace) heights: if
`idPolyZk = N − Z_H·Q` is zero then `N` vanishes on the trace subgroup, a good `α` makes every
ZK constraint vanish on every row (`constraints_vanish_on_rows_zk`), and the base constraints
(the head of `zkConstraints`; gated, reading only base variables, on which `polyAssignZk` is
`polyAssign`) give `AirRowsOK` for the trace the oracles determine (`airRowsOK_of_vanish_zk`).
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Polynomial Soundness.Model Verifier Verifier.V4

variable (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3Zk)

/-- Good `ζ` and good `α`: every ZK constraint vanishes on every row of the trace domain. -/
theorem constraints_vanish_on_rows_zk (hdb : ∀ i < S.airs.length, S.db i ≤ 32)
    (hid : ∀ i < S.airs.length, idPolyZk O S τ ch i = 0) (hα : GoodAlphaZk O S τ ch) :
    ∀ i < S.airs.length, ∀ j < 2 ^ S.db i, ∀ C ∈ zkConstraints (S.air i),
      (C.eval (polyAssignZk O S τ ch i)).eval (ι3 (ωF (S.db i) ^ j)) = 0 := by
  intro i hi j hj e he
  have hfold : ∀ j < 2 ^ S.db i, hornerFold ch.alpha (rowValuesZk O S τ ch i j) = 0 := by
    intro j _
    set x := ι3 (ωF (S.db i) ^ j)
    have hN : (numPolyZk O S τ ch i).eval x = 0 := by
      have h0 := hid i hi
      rw [idPolyZk, sub_eq_zero] at h0
      rw [h0, eval_mul, eval_sub, eval_pow, eval_X, eval_one, ι3_ωpow_pow_n (hdb i hi),
        sub_self, zero_mul]
    have := hornerFold_map (Polynomial.evalRingHom x) (Polynomial.C ch.alpha)
      ((zkConstraints (S.air i)).map (Expr.eval (polyAssignZk O S τ ch i)))
    rw [numPolyZk] at hN
    rw [← Polynomial.coe_evalRingHom, this] at hN
    simp only [List.map_map, Function.comp_def, Polynomial.coe_evalRingHom, eval_C] at hN
    exact hN
  exact hα i hi hfold j hj _ (List.mem_map_of_mem (f := fun C =>
    (C.eval (polyAssignZk O S τ ch i)).eval (ι3 (ωF (S.db i) ^ j))) he)

/-- The base variables of a row, through the ZK assignment. -/
theorem polyAssignZk_row_base {i j : ℕ} (hdb : S.db i ≤ 32) (v : Var) (hv : baseVar v = true) :
    (polyAssignZk O S τ ch i v).eval (ι3 (ωF (S.db i) ^ j)) =
      ι3 (rowAssign (2 ^ S.db i) (mainCell O S i) (preCell O S i) (S.pub i) j v) := by
  rw [polyAssignZk_base O S τ ch i v hv]
  exact polyAssign_row_base O S τ _ hdb v hv

/-- **Every base constraint of every ZK instance vanishes on every row** of the trace the
oracles determine. -/
theorem airRowsOK_of_vanish_zk {w : Bool} (hairs : S.airs = zkShardAirs w)
    (hdb : ∀ i < S.airs.length, S.db i ≤ 32)
    (hvan : ∀ i < S.airs.length, ∀ j < 2 ^ S.db i, ∀ C ∈ zkConstraints (S.air i),
      (C.eval (polyAssignZk O S τ ch i)).eval (ι3 (ωF (S.db i) ^ j)) = 0) :
    ∀ i < S.airs.length, AirRowsOK (S.air i) (2 ^ S.db i) (mainCell O S i) (preCell O S i)
      (S.pub i) := by
  intro i hi j hj C hC
  have hdbi := hdb i hi
  have h1 := hvan i hi j hj C (List.mem_append_left _ hC)
  rw [Expr.eval_polyEval] at h1
  have hg : gatedOK C = true := by
    have hi' : i < (zkShardAirs w).length := hairs ▸ hi
    have := iop_base_gated hi' C
    simp only [ShardShape.air, hairs] at hC
    exact this hC
  have h2 := gated_eval_zero (ρ₂ := fun v =>
      ι3 (rowAssign (2 ^ S.db i) (mainCell O S i) (preCell O S i) (S.pub i) j v))
    (fun v hv => polyAssignZk_row_base O S τ ch hdbi v hv) ?_ ?_ ?_ C hg h1
  · rw [← Expr.eval_map] at h2
    exact (map_eq_zero_iff ι3 ι3_injective').mp h2
  · simp only [polyAssignZk, polyAssign, rowAssign, isFirst_row3 hdbi hj]
    have h2 : (2 : K3) ≠ 0 := by simpa using two_pow_ne_zero_K3 (db := 1) (by norm_num)
    split_ifs <;> simp [h2]
  · simp only [polyAssignZk, polyAssign, rowAssign, isLast_row3 hdbi hj]
    split_ifs with h <;> simp [h]
  · simp only [polyAssignZk, polyAssign, rowAssign, eval_sub, eval_X, eval_C,
      isTrans_row3 hdbi hj]
    split_ifs with h <;> simp [h]

/-- A ZK shard's `α` round reads exactly the data committed before `α`. -/
theorem goodAlphaZk_iff_round :
    GoodAlphaZk O S τ ch ↔
      AlphaRoundGoodZk S O.main O.pre O.perm τ ch.alphaL ch.betaL ch.gamma ch.alpha := by
  unfold AlphaRoundGoodZk GoodAlphaZk rowValuesZk
  simp only [polyAssignZk_round O S τ ch, polyAssignZk_round ⟨O.main, O.pre, O.perm,
    fun _ _ _ => 0⟩ S τ ⟨ch.alphaL, ch.betaL, ch.gamma, ch.alpha, 0⟩]

end Verifier.V4.Zk
