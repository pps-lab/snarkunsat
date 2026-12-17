import Verifier.Proof.Basic

/-!
# Word-level facts behind `GoldilocksSpec`

Exact `ℕ` descriptions of the UInt64 arithmetic in `Verifier/Exec/Goldilocks.lean`
(carries made explicit), and the bridge from `ℕ` congruences mod `p` to `Fp`.
-/

namespace Verifier

open Soundness.Model

namespace GAux

theorem gold_eq : goldilocks = 18446744069414584321 := by unfold goldilocks; norm_num

theorem P64_toNat : P64.toNat = 18446744069414584321 := rfl
theorem EPS_toNat : EPS.toNat = 4294967295 := rfl

theorem p_zero : (18446744069414584321 : Fp) = 0 := by
  have h := ZMod.natCast_self goldilocks
  rw [gold_eq] at h
  exact_mod_cast h

theorem cast_eq_of_mod {x y : ℕ} (h : x % 18446744069414584321 = y % 18446744069414584321) :
    (x : Fp) = y := by
  rw [ZMod.natCast_eq_natCast_iff', gold_eq]; exact h

theorem mod_of_cast_eq {x y : ℕ} (h : (x : Fp) = y) :
    x % 18446744069414584321 = y % 18446744069414584321 := by
  rw [ZMod.natCast_eq_natCast_iff', gold_eq] at h; exact h

theorem add_nat (a b : UInt64) : (FE.add ⟨a⟩ ⟨b⟩).v.toNat % 18446744069414584321
    = (a.toNat + b.toNat) % 18446744069414584321 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  simp only [FE.add]
  split_ifs with h1 h2 <;>
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, EPS_toNat] at * <;> omega

theorem canon_nat (a : UInt64) : (FE.canon ⟨a⟩).toNat = a.toNat % 18446744069414584321 := by
  have ha := a.toNat_lt
  simp only [FE.canon]
  split_ifs with h1
  · rw [UInt64.toNat_sub_of_le _ _ h1]
    simp only [ge_iff_le, UInt64.le_iff_toNat_le, P64_toNat] at h1 ⊢; omega
  · simp only [ge_iff_le, UInt64.le_iff_toNat_le, P64_toNat] at h1 ⊢; omega

theorem neg_nat (a : UInt64) : ((FE.neg ⟨a⟩).v.toNat + a.toNat) % 18446744069414584321 = 0 := by
  have hc := canon_nat a
  simp only [FE.neg]
  generalize FE.canon ⟨a⟩ = c at *
  split_ifs with h1
  · simp only [beq_iff_eq] at h1; subst h1; simp at hc ⊢; omega
  · simp only [beq_iff_eq] at h1
    have h0 : c.toNat ≠ 0 := fun h => h1 (UInt64.toNat_inj.mp (by simpa using h))
    have hle : c ≤ P64 := by
      rw [UInt64.le_iff_toNat_le, P64_toNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hle, P64_toNat]; omega

theorem reduce_nat (hi lo : UInt64) :
    let R := (FE.reduce128 hi lo).v.toNat
    R + hi.toNat / 2^32 = lo.toNat + hi.toNat % 2^32 * 4294967295 + 18446744069414584321 ∨
    R + hi.toNat / 2^32 + 18446744069414584321 = lo.toNat + hi.toNat % 2^32 * 4294967295 ∨
    R + hi.toNat / 2^32 = lo.toNat + hi.toNat % 2^32 * 4294967295 := by
  intro R
  subst R
  have ha := hi.toNat_lt; have hb := lo.toNat_lt
  have e1 : (hi >>> 32).toNat = hi.toNat / 2^32 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have e2 : (hi &&& EPS).toNat = hi.toNat % 2^32 := by
    rw [UInt64.toNat_and, EPS_toNat]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have e3 : ((hi &&& EPS) * EPS).toNat = hi.toNat % 2^32 * 4294967295 := by
    rw [UInt64.toNat_mul, e2, EPS_toNat]; apply Nat.mod_eq_of_lt
    have := Nat.mod_lt hi.toNat (show 2^32 > 0 by norm_num)
    omega
  clear e2
  simp only [FE.reduce128]
  generalize (hi &&& EPS) * EPS = t1 at *
  generalize hi >>> 32 = hh at *
  split_ifs with h1 h2 h2 <;>
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_sub, EPS_toNat, e1, e3] at h1 h2 ⊢
  all_goals
    generalize hi.toNat = H at *
    generalize lo.toNat = L at *
    have hq : H / 2^32 < 2^32 := by omega
    have hr : H % 2^32 < 2^32 := by omega
    generalize H / 2^32 = q at *
    generalize H % 2^32 = r at *
    omega

theorem mul128_nat (a b : UInt64) :
    (FE.mul128 a b).1.toNat * 2^64 + (FE.mul128 a b).2.toNat = a.toNat * b.toNat := by
  have hsr : ∀ x : UInt64, (x >>> 32).toNat = x.toNat / 2^32 := by
    intro x; simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hsl : ∀ x : UInt64, (x <<< 32).toNat = x.toNat * 2^32 % 2^64 := by
    intro x; simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hand : ∀ x : UInt64, (x &&& 0xFFFFFFFF).toNat = x.toNat % 2^32 := by
    intro x; rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have bnd : ∀ x y : ℕ, x < 2^32 → y < 2^32 → x * y ≤ 4294967295 * 4294967295 := by
    intro x y hx hy; exact Nat.mul_le_mul (by omega) (by omega)
  have hm : ∀ x y : UInt64, x.toNat < 2^32 → y.toNat < 2^32 →
      (x * y).toNat = x.toNat * y.toNat ∧ x.toNat * y.toNat ≤ 4294967295 * 4294967295 := by
    intro x y hx hy; rw [UInt64.toNat_mul]
    have := bnd _ _ hx hy
    exact ⟨Nat.mod_eq_of_lt (by omega), this⟩
  simp only [FE.mul128]
  set al := a &&& 0xFFFFFFFF with hal
  set bl := b &&& 0xFFFFFFFF with hbl
  set ah := a >>> 32 with hah
  set bh := b >>> 32 with hbh
  have key : a.toNat * b.toNat = (ah.toNat * bh.toNat) * 2^64 +
      (al.toNat * bh.toNat + ah.toNat * bl.toNat) * 2^32 + al.toNat * bl.toNat := by
    rw [hal, hbl, hah, hbh, hand, hand, hsr, hsr]
    conv_lhs => rw [← Nat.div_add_mod a.toNat (2^32), ← Nat.div_add_mod b.toNat (2^32)]
    ring
  have h1 : al.toNat < 2^32 := by rw [hal, hand]; omega
  have h2 : bl.toNat < 2^32 := by rw [hbl, hand]; omega
  have h3 : ah.toNat < 2^32 := by rw [hah, hsr]; have := a.toNat_lt; omega
  have h4 : bh.toNat < 2^32 := by rw [hbh, hsr]; have := b.toNat_lt; omega
  obtain ⟨ell, bll⟩ := hm _ _ h1 h2
  obtain ⟨elh, blh⟩ := hm _ _ h1 h4
  obtain ⟨ehl, bhl⟩ := hm _ _ h3 h2
  obtain ⟨ehh, bhh⟩ := hm _ _ h3 h4
  rw [key]
  clear_value al bl ah bh
  generalize al * bl = ll at *
  generalize al * bh = lh at *
  generalize ah * bl = hl at *
  generalize ah * bh = hh at *
  clear key h1 h2 h3 h4 hm bnd hal hbl hah hbh hand
  split_ifs with c1 c2 c2 <;>
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hsr, hsl, 
      UInt64.reduceToNat] at c1 c2 ⊢ <;> omega

theorem reduce_toF (hi lo : UInt64) :
    (FE.reduce128 hi lo).toF = (hi.toNat : Fp) * 2^64 + lo.toNat := by
  have h := reduce_nat hi lo
  simp only at h
  simp only [FE.toF]
  have hq := Nat.div_add_mod hi.toNat (2^32)
  generalize hi.toNat / 2^32 = q at *
  generalize hi.toNat % 2^32 = r at *
  generalize (FE.reduce128 hi lo).v.toNat = R at *
  have hm : (R + q) % 18446744069414584321 = (lo.toNat + r * 4294967295) % 18446744069414584321 := by
    omega
  have hc := cast_eq_of_mod hm
  have hH : ((hi.toNat : ℕ) : Fp) = ((2^32 * q + r : ℕ) : Fp) := by rw [hq]
  push_cast at hc hH
  rw [hH]
  linear_combination hc + (-(q:Fp) * (2^32+1) - r) * p_zero

theorem P64_sub_two : (P64 - 2).toNat = 18446744069414584319 := by
  rw [UInt64.toNat_sub_of_le _ _ (by decide)]; rfl

theorem FE_powTwo_succ_id (k : ℕ) (a : FE) : FE.powTwo (k+1) a = id (FE.powTwo k (a * a)) := rfl
/-- Stated through `id` so the kernel does not try to unify `a` with `a * a`. -/
theorem FE_powTwo_succ (k : ℕ) (a : FE) : FE.powTwo (k+1) a = FE.powTwo k (a * a) :=
  (FE_powTwo_succ_id k a).trans (id_eq _)

theorem EF_powTwo_succ_id (k : ℕ) (a : EF) : EF.powTwo (k+1) a = id (EF.powTwo k (a * a)) := rfl
theorem EF_powTwo_succ (k : ℕ) (a : EF) : EF.powTwo (k+1) a = EF.powTwo k (a * a) :=
  (EF_powTwo_succ_id k a).trans (id_eq _)

theorem neg_one_ne_one : (-1 : Fp) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : Fp) = ((0 : ℕ) : Fp) := by push_cast; linear_combination -h
  have := mod_of_cast_eq h2
  norm_num at this

theorem orderOf_of_mpow (x : FE) (n : ℕ) (hn : n < 70)
    (h : mpow goldilocks 70 x.v.toNat (2 ^ n) = goldilocks - 1) :
    orderOf x.toF = 2 ^ (n + 1) := by
  have hlt : 2 ^ n < 2 ^ 70 := Nat.pow_lt_pow_right (by norm_num) hn
  have hp := natCast_pow_eq_of_mpow _ _ _ hlt h
  rw [Nat.cast_sub (by rw [gold_eq]; norm_num), ZMod.natCast_self, Nat.cast_one, zero_sub] at hp
  have hx : x.toF ^ 2 ^ n = -1 := hp
  apply orderOf_eq_prime_pow
  · rw [hx]; exact neg_one_ne_one
  · rw [pow_succ, pow_mul, hx]; norm_num

end GAux

end Verifier
