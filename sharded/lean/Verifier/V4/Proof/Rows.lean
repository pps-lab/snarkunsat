import Verifier.V4.Proof.Iop
import Verifier.Proof.Roots
import Verifier.Proof.Rowwise

/-!
# The trace subgroup, seen from `K3`

The v4 copies of the `K`-valued lemmas of `Verifier/Proof/{Algebra,Roots,Rows}.lean`: the
Lagrange selectors on and off the subgroup `⟨ω_db⟩` (its facts over `Fp` — `ωF_orderOf`,
`ωF_pow_inj`, … — are in `Verifier/Proof/`), and the base AIR variables of a row read through the
polynomials (`polyAssign_row_base`).
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

/-! ## Lagrange selectors -/

/-- `(x − r) · lagSel3 r n (x) = xⁿ − rⁿ`. -/
theorem lagSel3_mul (r x : K3) (n : ℕ) :
    (x - r) * (lagSel3 r n).eval x = x ^ n - r ^ n := by
  rw [← geom_sum₂_mul, mul_comm, lagSel3, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

/-- At its own root the selector is `n · r^{n−1}`. -/
theorem lagSel3_eval_self (r : K3) (n : ℕ) : (lagSel3 r n).eval r = (n : K3) * r ^ (n - 1) := by
  rw [lagSel3, eval_finsetSum]
  have : ∀ k ∈ Finset.range n, (C (r ^ (n - 1 - k)) * X ^ k).eval r = r ^ (n - 1) := by
    intro k hk
    have := Finset.mem_range.mp hk
    simp only [eval_mul, eval_C, eval_pow, eval_X, ← pow_add]
    congr 1; omega
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## The subgroup -/

variable {db : ℕ}

theorem ι3_injective' : Function.Injective ι3 := (algebraMap Fp K3).injective

theorem two_pow_ne_zero_K3 (hdb : db ≤ 32) : ((2 ^ db : ℕ) : K3) ≠ 0 := by
  have : ((2 ^ db : ℕ) : Fp) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hle : goldilocks ≤ 2 ^ db := Nat.le_of_dvd (by positivity) hd
    have : 2 ^ db ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hdb
    unfold goldilocks at hle; omega
  intro h
  apply this
  have : ι3 ((2 ^ db : ℕ) : Fp) = ((2 ^ db : ℕ) : K3) := map_natCast ι3 _
  rw [← this] at h
  exact (map_eq_zero_iff ι3 ι3_injective').mp h

theorem ι3_ωpow_pow_n (hdb : db ≤ 32) (j : ℕ) : (ι3 (ωF db ^ j)) ^ (2 ^ db) = 1 := by
  rw [← map_pow, ← pow_mul, mul_comm, pow_mul, ωF_pow_n hdb, one_pow, map_one]

theorem isFirst_row3 (hdb : db ≤ 32) {j : ℕ} (hj : j < 2 ^ db) :
    (lagSel3 1 (2 ^ db)).eval (ι3 (ωF db ^ j)) = if j = 0 then ((2 ^ db : ℕ) : K3) else 0 := by
  split_ifs with h
  · subst h; simp [lagSel3_eval_self]
  · have hx : ι3 (ωF db ^ j) - 1 ≠ 0 := by
      rw [sub_ne_zero, ← map_one ι3, Ne, ι3_injective'.eq_iff, ← pow_zero (ωF db)]
      intro he; exact h (ωF_pow_inj hdb hj (by positivity) he)
    have := lagSel3_mul 1 (ι3 (ωF db ^ j)) (2 ^ db)
    rw [ι3_ωpow_pow_n hdb, one_pow, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_left hx

theorem isLast_row3 (hdb : db ≤ 32) {j : ℕ} (hj : j < 2 ^ db) :
    (lagSel3 (ι3 (ωF db)⁻¹) (2 ^ db)).eval (ι3 (ωF db ^ j)) = 0 ↔ j + 1 ≠ 2 ^ db := by
  have hr : ι3 (ωF db)⁻¹ = ι3 (ωF db ^ (2 ^ db - 1)) := by rw [ωF_inv hdb]
  constructor
  · intro h hj1
    have hj' : j = 2 ^ db - 1 := by omega
    subst hj'
    rw [← hr, lagSel3_eval_self] at h
    rcases mul_eq_zero.mp h with h | h
    · exact two_pow_ne_zero_K3 hdb h
    · exact (pow_ne_zero _ ((map_ne_zero ι3).mpr (inv_ne_zero (ωF_ne_zero hdb)))) h
  · intro hne
    have hx : ι3 (ωF db ^ j) - ι3 (ωF db)⁻¹ ≠ 0 := by
      rw [sub_ne_zero, hr, Ne, ι3_injective'.eq_iff]
      intro he; exact hne (by have := ωF_pow_inj hdb hj (by omega) he; omega)
    have := lagSel3_mul (ι3 (ωF db)⁻¹) (ι3 (ωF db ^ j)) (2 ^ db)
    rw [ι3_ωpow_pow_n hdb, hr, ι3_ωpow_pow_n hdb, sub_self] at this
    rw [hr]
    exact (mul_eq_zero.mp this).resolve_left (by rwa [hr] at hx)

theorem isTrans_row3 (hdb : db ≤ 32) {j : ℕ} (hj : j < 2 ^ db) :
    ι3 (ωF db ^ j) - ι3 (ωF db)⁻¹ = 0 ↔ j + 1 = 2 ^ db := by
  rw [sub_eq_zero, ωF_inv hdb, ι3_injective'.eq_iff]
  constructor
  · intro h; have := ωF_pow_inj hdb hj (by omega) h; omega
  · intro h; congr 1; omega

/-! ## Polynomial variables on a row -/

theorem liftK3_eval_ι3 (p : Fp[X]) (y : Fp) : (liftK3 p).eval (ι3 y) = ι3 (p.eval y) := by
  rw [liftK3, Polynomial.eval_map, Polynomial.eval₂_at_apply]

theorem shiftK3_eval (db : ℕ) (p : K3[X]) (x : K3) :
    (shiftK3 db p).eval x = p.eval (ι3 (ωF db) * x) := by
  simp [shiftK3, Polynomial.eval_comp]

theorem shift_row3 (hdb : db ≤ 32) (j : ℕ) :
    ι3 (ωF db) * ι3 (ωF db ^ j) = ι3 (ωF db ^ ((j + 1) % 2 ^ db)) := by
  rw [← map_mul, ← pow_succ', ωF_pow_mod hdb]

theorem polyAssign_row_base (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3)
    {i j : ℕ} (hdb : S.db i ≤ 32) (v : Var) (hv : baseVar v = true) :
    (polyAssign O S τ ch i v).eval (ι3 (ωF (S.db i) ^ j)) =
      ι3 (rowAssign (2 ^ S.db i) (mainCell O S i) (preCell O S i) (S.pub i) j v) := by
  match v, hv with
  | .main false c, _ => simp only [polyAssign, rowAssign, mainCell]; exact liftK3_eval_ι3 _ _
  | .main true c, _ =>
    simp only [polyAssign, rowAssign, shiftK3_eval, shift_row3 hdb, liftK3_eval_ι3, mainCell]
  | .pre false c, _ => simp only [polyAssign, rowAssign, preCell]; exact liftK3_eval_ι3 _ _
  | .pre true c, _ =>
    simp only [polyAssign, rowAssign, shiftK3_eval, shift_row3 hdb, liftK3_eval_ι3, preCell]
  | .pub k, _ => simp [polyAssign, rowAssign]

end Verifier.V4
