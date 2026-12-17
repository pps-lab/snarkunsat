import Verifier.Proof.Algebra
import Verifier.Proof.GoldilocksSpec

/-!
# The trace subgroup

`ωF db` has order `2^db` (`orderOf_twoAdicGen`), so the rows `ω^0, …, ω^{n−1}` are
distinct, `ω^n = 1`, and the three selectors take, on row `j`, the values that make
`when_first_row`, `when_last_row` and `when_transition` mean what they say.
-/

namespace Verifier

open Polynomial Soundness.Model

variable {db : ℕ}

theorem ωF_orderOf (hdb : db ≤ 32) : orderOf (ωF db) = 2 ^ db := orderOf_twoAdicGen db hdb

theorem ωF_pow_n (hdb : db ≤ 32) : ωF db ^ (2 ^ db) = 1 := by
  rw [← ωF_orderOf hdb]; exact pow_orderOf_eq_one _

theorem ωF_ne_zero (hdb : db ≤ 32) : ωF db ≠ 0 := by
  intro h
  have := ωF_pow_n hdb
  rw [h, zero_pow (by positivity)] at this
  exact zero_ne_one this

theorem ωF_pow_mod (hdb : db ≤ 32) (j : ℕ) : ωF db ^ (j % 2 ^ db) = ωF db ^ j := by
  conv_rhs => rw [← Nat.div_add_mod j (2 ^ db), pow_add, pow_mul, ωF_pow_n hdb, one_pow,
    one_mul]

theorem ωF_pow_inj (hdb : db ≤ 32) {j k : ℕ} (hj : j < 2 ^ db) (hk : k < 2 ^ db)
    (h : ωF db ^ j = ωF db ^ k) : j = k := by
  have hj' : j < orderOf (ωF db) := by rwa [ωF_orderOf hdb]
  have hk' : k < orderOf (ωF db) := by rwa [ωF_orderOf hdb]
  exact pow_injOn_Iio_orderOf hj' hk' h

theorem ωF_inv (hdb : db ≤ 32) : (ωF db)⁻¹ = ωF db ^ (2 ^ db - 1) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow), ωF_pow_n hdb]

theorem two_pow_ne_zero_K (hdb : db ≤ 32) : ((2 ^ db : ℕ) : K) ≠ 0 := by
  have : ((2 ^ db : ℕ) : Fp) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hle : goldilocks ≤ 2 ^ db := Nat.le_of_dvd (by positivity) hd
    have : 2 ^ db ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hdb
    unfold goldilocks at hle; omega
  intro h
  apply this
  have : ι ((2 ^ db : ℕ) : Fp) = ((2 ^ db : ℕ) : K) := map_natCast ι _
  rw [← this] at h
  exact (map_eq_zero_iff ι (algebraMap Fp K).injective).mp h

/-! ## The selectors on the subgroup -/

theorem ι_ωpow_pow_n (hdb : db ≤ 32) (j : ℕ) : (ι (ωF db ^ j)) ^ (2 ^ db) = 1 := by
  rw [← map_pow, ← pow_mul, mul_comm, pow_mul, ωF_pow_n hdb, one_pow, map_one]

theorem isFirst_row (hdb : db ≤ 32) {j : ℕ} (hj : j < 2 ^ db) :
    (lagSel 1 (2 ^ db)).eval (ι (ωF db ^ j)) = if j = 0 then ((2 ^ db : ℕ) : K) else 0 := by
  split_ifs with h
  · subst h; simp [lagSel_eval_self]
  · have hx : ι (ωF db ^ j) - 1 ≠ 0 := by
      rw [sub_ne_zero, ← map_one ι, Ne, (algebraMap Fp K).injective.eq_iff, ← pow_zero (ωF db)]
      intro he; exact h (ωF_pow_inj hdb hj (by positivity) he)
    have := lagSel_mul 1 (ι (ωF db ^ j)) (2 ^ db)
    rw [ι_ωpow_pow_n hdb, one_pow, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_left hx

theorem isLast_row (hdb : db ≤ 32) {j : ℕ} (hj : j < 2 ^ db) :
    (lagSel (ι (ωF db)⁻¹) (2 ^ db)).eval (ι (ωF db ^ j)) = 0 ↔ j + 1 ≠ 2 ^ db := by
  have hr : ι (ωF db)⁻¹ = ι (ωF db ^ (2 ^ db - 1)) := by rw [ωF_inv hdb]
  constructor
  · intro h hj1
    have hj' : j = 2 ^ db - 1 := by omega
    subst hj'
    rw [← hr, lagSel_eval_self] at h
    rcases mul_eq_zero.mp h with h | h
    · exact two_pow_ne_zero_K hdb h
    · exact (pow_ne_zero _ ((map_ne_zero ι).mpr (inv_ne_zero (ωF_ne_zero hdb)))) h
  · intro hne
    have hx : ι (ωF db ^ j) - ι (ωF db)⁻¹ ≠ 0 := by
      rw [sub_ne_zero, hr, Ne, (algebraMap Fp K).injective.eq_iff]
      intro he; exact hne (by have := ωF_pow_inj hdb hj (by omega) he; omega)
    have := lagSel_mul (ι (ωF db)⁻¹) (ι (ωF db ^ j)) (2 ^ db)
    rw [ι_ωpow_pow_n hdb, hr, ι_ωpow_pow_n hdb, sub_self] at this
    rw [hr]
    exact (mul_eq_zero.mp this).resolve_left (by rwa [hr] at hx)

theorem isTrans_row (hdb : db ≤ 32) {j : ℕ} (hj : j < 2 ^ db) :
    ι (ωF db ^ j) - ι (ωF db)⁻¹ = 0 ↔ j + 1 = 2 ^ db := by
  rw [sub_eq_zero, ωF_inv hdb, (algebraMap Fp K).injective.eq_iff]
  constructor
  · intro h; have := ωF_pow_inj hdb hj (by omega) h; omega
  · intro h; congr 1; omega

end Verifier
