import Verifier.Proof.Fri.Soundness
import Verifier.Proof.Roots
import Verifier.V4.Proof.FieldBasis

/-!
# FRI soundness at the cubic challenge field `K3`

The theorems of `Proof/Fri/Soundness.lean` (generic over a field) at
`K3 = F_p[X]/(X³ − X − 1)` (`V4/Proof/FieldDefs.lean`), with the two-adic generators `ι3 (ωF n)` of
the base field (primitive of order `2^n` for `n ≤ 32`: `omegaK3_isPrimitiveRoot`) and the coset
shift `ι3 7 ≠ 0`.  Nothing here
evaluates a cardinality — the generic theorems are only instantiated.
-/

namespace Verifier.V4.Fri

open Soundness.Model Verifier.Fri

/-- The two-adic generators, in `K3`. -/
noncomputable def omegaK3 (n : ℕ) : K3 := ι3 (ωF n)

theorem omegaK3_isPrimitiveRoot {n : ℕ} (hn : n ≤ 32) :
    IsPrimitiveRoot (omegaK3 n) (2 ^ n) := by
  have h : IsPrimitiveRoot (ωF n) (2 ^ n) := by
    rw [← ωF_orderOf hn]; exact IsPrimitiveRoot.orderOf _
  exact h.map_of_injective ι3_injective

/-- The coset shift `7` is not zero in `K3`. -/
theorem seven_ne_zero_K3 : ι3 (7 : Fp) ≠ 0 := by
  rw [Ne, map_eq_zero_iff ι3 ι3_injective, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd (by norm_num) hd
  unfold goldilocks at this; omega

/-- **The query bound at `K3`.** -/
theorem query_bound_K3 (c : Pcs K3) (hc : c.Consistent) (hg : c.Good) (hL : c.run.L ≤ 32)
    {h : ℕ} (hh : h ∈ c.H) (hfar : ¬ c.op.JointlyClose c.shift h) :
    4 * (c.passIdx omegaK3).card ≤ 3 * 2 ^ c.run.L :=
  c.query_bound hc hg omegaK3 (omegaK3_isPrimitiveRoot hL) hh hfar

/-- **FRI soundness at `K3`**, both outcomes. -/
theorem sound_K3 (c : Pcs K3) (hc : c.Consistent) (hg : c.Good) (hL : c.run.L ≤ 32) :
    4 * (c.passIdx omegaK3).card ≤ 3 * 2 ^ c.run.L ∨
      ∀ h ∈ c.H, ∃ T ⊆ (dom h : Finset K3), 3 * 2 ^ h < 4 * T.card ∧
        (∀ y ∈ T, ∀ k < c.op.m h, c.op.z h k ≠ c.shift * y) ∧
        ∃ G : ℕ → Polynomial K3, (∀ k < c.op.m h, (G k).degree ≤ (2 ^ h / 2 : ℕ) ∧
          (G k).eval (c.op.z h k) = c.op.v h k ∧
          ∀ y ∈ T, c.op.col h k (c.shift * y) = (G k).eval (c.shift * y)) ∧
        ∀ k₁ < c.op.m h, ∀ k₂ < c.op.m h, c.op.col h k₁ = c.op.col h k₂ → G k₁ = G k₂ :=
  c.sound hc hg omegaK3 (omegaK3_isPrimitiveRoot hL)

/-- **Base-field columns** have base-field polynomials (descent from `K3` to `F_p`). -/
theorem descend_K3 {f : K3 → K3} {n : ℕ} {T : Finset K3} (hT : n < T.card)
    {G : Polynomial K3} (hG : G.degree ≤ n) (hGf : ∀ y ∈ T, f (ι3 7 * y) = G.eval (ι3 7 * y))
    (hbase : ∀ y ∈ T, ∃ a b : Fp, ι3 7 * y = ι3 a ∧ f (ι3 7 * y) = ι3 b) :
    ∃ G' : Polynomial Fp, G = G'.map ι3 ∧ G'.degree ≤ n :=
  Openings.deep_descend seven_ne_zero_K3 hT hG hGf hbase

end Verifier.V4.Fri
