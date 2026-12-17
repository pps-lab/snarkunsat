import Verifier.Proof.GoldilocksAux

/-!
# The machine arithmetic computes the field arithmetic

Every operation of `Verifier/Exec/Goldilocks.lean` and `Verifier/Exec/Ext.lean` commutes
with the denotations `FE.toF : FE → Fp` and `EF.toK : EF → K`.  These are the only facts
about the executable arithmetic the soundness proof uses; with them, a check the executable
verifier performs on words is a statement about field elements.

Words need not be canonical; each lemma holds for every 64-bit input.
-/

namespace Verifier

open Soundness.Model GAux

namespace FE

theorem toF_zero : FE.zero.toF = 0 := by simp [FE.toF, FE.zero]
theorem toF_one : FE.one.toF = 1 := by simp [FE.toF, FE.one]
theorem toF_ofNat (n : ℕ) : (FE.ofNat n).toF = (n : Fp) := by
  simp only [FE.toF, FE.ofNat, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt n (show P > 0 by unfold P; norm_num); unfold P at *; omega),
    P_eq_goldilocks, ZMod.natCast_mod]
theorem toF_GEN : GEN.toF = 7 := by simp [FE.toF, GEN]
theorem toF_half : FE.half.toF = (2 : Fp)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have : (FE.half.v.toNat * 2 : ℕ) = 18446744069414584321 + 1 := by decide
  have h := congrArg (fun n : ℕ => (n : Fp)) this
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
  rw [FE.toF, h, p_zero, zero_add]

theorem toF_add (a b : FE) : (a + b).toF = a.toF + b.toF := by
  show (FE.add ⟨a.v⟩ ⟨b.v⟩).toF = _
  simp only [FE.toF]; rw [← Nat.cast_add]; exact cast_eq_of_mod (add_nat a.v b.v)
theorem toF_neg (a : FE) : (-a).toF = -a.toF := by
  show (FE.neg ⟨a.v⟩).toF = _
  simp only [FE.toF]
  have h := cast_eq_of_mod (x := (FE.neg ⟨a.v⟩).v.toNat + a.v.toNat) (y := 0) (by simpa using neg_nat a.v)
  push_cast at h
  linear_combination h
theorem toF_sub (a b : FE) : (a - b).toF = a.toF - b.toF := by
  show (a + -b).toF = _
  rw [toF_add, toF_neg, sub_eq_add_neg]
theorem toF_mul (a b : FE) : (a * b).toF = a.toF * b.toF := by
  show (FE.reduce128 (FE.mul128 a.v b.v).1 (FE.mul128 a.v b.v).2).toF = _
  rw [reduce_toF]
  have h := congrArg (fun n : ℕ => (n : Fp)) (mul128_nat a.v b.v)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  simp only [FE.toF]; rw [h]
theorem toF_double (a : FE) : a.double.toF = 2 * a.toF := by
  show (a + a).toF = _; rw [toF_add]; ring
theorem toF_powAux (f : ℕ) : ∀ (b : FE) (e : UInt64) (acc : FE), e.toNat < 2 ^ f →
    (FE.powAux f b e acc).toF = acc.toF * b.toF ^ e.toNat := by
  induction f with
  | zero => intro b e acc he; simp at he; simp [FE.powAux, he]
  | succ f ih =>
    intro b e acc he
    simp only [FE.powAux]
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [ite_eq_right (by simpa using h0)]
      have hsr : (e >>> 1).toNat = e.toNat / 2 := by
        simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have hand : (e &&& 1).toNat = e.toNat % 2 := by
        rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
      have he2 : (e >>> 1).toNat < 2 ^ f := by rw [hsr]; rw [pow_succ] at he; omega
      rw [ih _ _ _ he2, hsr, toF_mul]
      have hd := Nat.div_add_mod e.toNat 2
      split_ifs with h1
      · have : e.toNat % 2 = 1 := by
          simp only [beq_iff_eq] at h1; rw [← hand, h1]; rfl
        have hb : b.toF ^ e.toNat = (b.toF * b.toF) ^ (e.toNat / 2) * b.toF := by
          rw [← sq, ← pow_mul, ← pow_succ, ← this, hd]
        rw [toF_mul, hb]; ring
      · have : e.toNat % 2 = 0 := by
          simp only [beq_iff_eq] at h1
          rcases Nat.mod_two_eq_zero_or_one e.toNat with h | h
          · exact h
          · exfalso; apply h1; apply UInt64.toNat_inj.mp; rw [hand, h]; rfl
        have hb : b.toF ^ e.toNat = (b.toF * b.toF) ^ (e.toNat / 2) := by
          rw [← sq, ← pow_mul]; congr 1; omega
        rw [hb]

theorem toF_one' : (1 : FE).toF = 1 := by
  rw [show (1 : FE) = FE.ofNat 1 from rfl, toF_ofNat, Nat.cast_one]

theorem toF_pow (a : FE) (e : UInt64) : (a.pow e).toF = a.toF ^ e.toNat := by
  have h : e.toNat < 2 ^ 64 := e.toNat_lt
  unfold FE.pow
  rw [toF_powAux 64 a e 1 h, toF_one', one_mul]
theorem toF_powTwo (k : ℕ) (a : FE) : (FE.powTwo k a).toF = a.toF ^ (2 ^ k) := by
  induction k generalizing a with
  | zero => rw [show FE.powTwo 0 a = a from rfl, pow_zero, pow_one]
  | succ k ih =>
    rw [FE_powTwo_succ, ih, toF_mul, ← sq, ← pow_mul]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm]
theorem toF_inv (a : FE) : a.inv.toF = a.toF⁻¹ := by
  rw [FE.inv, toF_pow, P64_sub_two]
  by_cases h : a.toF = 0
  · rw [h, inv_zero, zero_pow (by norm_num)]
  · have hf := ZMod.pow_card_sub_one_eq_one h
    have : goldilocks - 1 = 18446744069414584319 + 1 := by rw [gold_eq]
    rw [this, pow_succ] at hf
    exact eq_inv_of_mul_eq_one_left hf

/-- Equality of words is equality of the residues they denote. -/
theorem canon_toNat' (a : FE) : a.canon.toNat = a.toF.val := by
  rw [FE.toF, ZMod.val_natCast, gold_eq]; exact canon_nat a.v

theorem beq_iff (a b : FE) : (a == b) = true ↔ a.toF = b.toF := by
  show (a.canon == b.canon) = true ↔ _
  rw [beq_iff_eq, ← UInt64.toNat_inj, canon_toNat', canon_toNat']
  exact ⟨fun h => ZMod.val_injective _ h, fun h => by rw [h]⟩
theorem isZero_iff (a : FE) : a.isZero = true ↔ a.toF = 0 := by
  show (a.canon == 0) = true ↔ _
  rw [beq_iff_eq, ← UInt64.toNat_inj, canon_toNat']
  simp
/-- The canonical representative is the `ZMod.val`. -/
theorem canon_toNat (a : FE) : a.canon.toNat = a.toF.val := by exact canon_toNat' a

end FE

set_option maxRecDepth 10000 in
/-- `twoAdicGen k` generates the subgroup of order `2^k`, for every `k ≤ 32`. -/
theorem orderOf_twoAdicGen (k : ℕ) (hk : k ≤ 32) : orderOf (twoAdicGen k).toF = 2 ^ k := by
  interval_cases k
  · show orderOf ((1 : ℕ) : Fp) = 1
    rw [Nat.cast_one, orderOf_one]
  all_goals first
    | exact orderOf_of_mpow _ _ (by norm_num) (by rfl)

namespace EF

open FE

theorem toK_re (a : EF) : a.toK.re = a.c0.toF := rfl
theorem toK_im (a : EF) : a.toK.im = a.c1.toF := rfl
theorem toK_mk (x y : FE) : (EF.mk x y).toK = ⟨x.toF, y.toF⟩ := rfl

theorem toK_zero : EF.zero.toK = 0 := by
  ext <;> simp [toK_re, toK_im, EF.zero, toF_zero]
theorem toK_one : EF.one.toK = 1 := by
  ext <;> simp [toK_re, toK_im, EF.one, toF_zero, toF_one, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one]
theorem toK_ofBase (a : FE) : (EF.ofBase a).toK = ι a.toF := by
  ext <;> simp [toK_re, toK_im, EF.ofBase, toF_zero, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im]
theorem toK_add (a b : EF) : (a + b).toK = a.toK + b.toK := by
  show (EF.mk (a.c0 + b.c0) (a.c1 + b.c1)).toK = _
  rw [toK_mk]; ext <;> simp [toF_add, toK_re, toK_im]
theorem toK_neg (a : EF) : (-a).toK = -a.toK := by
  show (EF.mk (-a.c0) (-a.c1)).toK = _
  rw [toK_mk]; ext <;> simp [toF_neg, toK_re, toK_im]
theorem toK_sub (a b : EF) : (a - b).toK = a.toK - b.toK := by
  show (EF.mk (a.c0 - b.c0) (a.c1 - b.c1)).toK = _
  rw [toK_mk]; ext <;> simp [toF_sub, toK_re, toK_im]
theorem toK_mul (a b : EF) : (a * b).toK = a.toK * b.toK := by
  show (EF.mk (a.c0 * b.c0 + GEN * (a.c1 * b.c1)) (a.c0 * b.c1 + a.c1 * b.c0)).toK = _
  rw [toK_mk]; ext <;> simp [toF_add, toF_mul, toF_GEN, toK_re, toK_im]; ring
theorem toK_smul (a : FE) (b : EF) : (EF.smul a b).toK = ι a.toF * b.toK := by
  show (EF.mk (a * b.c0) (a * b.c1)).toK = _
  rw [toK_mk]; ext <;> simp [toF_mul, toK_re, toK_im, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im]
theorem toK_inv (a : EF) : a.inv.toK = a.toK⁻¹ := by
  show (EF.mk (a.c0 * (a.c0 * a.c0 - GEN * (a.c1 * a.c1)).inv)
    (-(a.c1 * (a.c0 * a.c0 - GEN * (a.c1 * a.c1)).inv))).toK = _
  rw [toK_mk]
  ext <;> simp [toF_mul, toF_sub, toF_neg, toF_inv, toF_GEN, toK_re, toK_im,
    QuadraticAlgebra.inv_def, QuadraticAlgebra.norm_def] <;> ring
theorem toK_div (a b : EF) : (a / b).toK = a.toK / b.toK := by
  show (a * b.inv).toK = _
  rw [toK_mul, toK_inv, div_eq_mul_inv]
theorem toK_powTwo (k : ℕ) (a : EF) : (EF.powTwo k a).toK = a.toK ^ (2 ^ k) := by
  induction k generalizing a with
  | zero => rw [show EF.powTwo 0 a = a from rfl, pow_zero, pow_one]
  | succ k ih =>
    rw [EF_powTwo_succ, ih, toK_mul, ← sq, ← pow_mul]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm]
theorem toK_powAux (f : ℕ) : ∀ (b : EF) (e : ℕ) (acc : EF), e < 2 ^ f →
    (EF.powAux f b e acc).toK = acc.toK * b.toK ^ e := by
  induction f with
  | zero => intro b e acc he; simp at he; simp [EF.powAux, he]
  | succ f ih =>
    intro b e acc he
    simp only [EF.powAux]
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [ite_eq_right (by simpa using h0)]
      have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      rw [ih _ _ _ he2, toK_mul]
      have hd := Nat.div_add_mod e 2
      split_ifs with h1
      · have : e % 2 = 1 := by simpa using h1
        have hb : b.toK ^ e = (b.toK * b.toK) ^ (e / 2) * b.toK := by
          rw [← sq, ← pow_mul, ← pow_succ, ← this, hd]
        rw [toK_mul, hb]; ring
      · have : e % 2 = 0 := by simp at h1; omega
        have hb : b.toK ^ e = (b.toK * b.toK) ^ (e / 2) := by
          rw [← sq, ← pow_mul]; congr 1; omega
        rw [hb]

theorem toK_pow (a : EF) (e : ℕ) (he : e < 2 ^ 64) : (a.pow e).toK = a.toK ^ e := by
  unfold EF.pow
  rw [toK_powAux 64 a e _ he, toK_one, one_mul]
theorem toK_foldl (xs : List EF) : ∀ acc : EF,
    (xs.foldl (· + ·) acc).toK = acc.toK + (xs.map EF.toK).sum := by
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih => intro acc; rw [List.foldl_cons, ih, toK_add]; simp [add_assoc]

theorem toK_sum (xs : List EF) : (EF.sum xs).toK = (xs.map EF.toK).sum := by
  rw [EF.sum, toK_foldl, toK_zero, zero_add]
theorem toK_intCast (c : ℤ) : ((c : EF)).toK = (c : K) := by
  cases c with
  | ofNat n =>
    show (EF.ofBase (FE.ofNat n)).toK = _
    rw [toK_ofBase, toF_ofNat]
    ext <;> simp
  | negSucc n =>
    show (-(EF.ofBase (FE.ofNat (n + 1)))).toK = _
    rw [toK_neg, toK_ofBase, toF_ofNat]
    ext <;> simp [Int.cast_negSucc]
theorem toK_gen : EF.gen.toK = ωK := by
  show (EF.mk FE.zero FE.one).toK = _
  rw [toK_mk, toF_zero, toF_one]; rfl
theorem toK_ofCoeffs (a b : EF) : (EF.ofCoeffs a b).toK = a.toK + b.toK * ωK := by
  show (a + b * EF.gen).toK = _
  rw [toK_add, toK_mul, toK_gen]

theorem beq_iff (a b : EF) : (a == b) = true ↔ a.toK = b.toK := by
  show (a.c0 == b.c0 && a.c1 == b.c1) = true ↔ _
  rw [Bool.and_eq_true, FE.beq_iff, FE.beq_iff, QuadraticAlgebra.ext_iff]; rfl
theorem isZero_iff (a : EF) : a.isZero = true ↔ a.toK = 0 := by
  show (a.c0.isZero && a.c1.isZero) = true ↔ _
  rw [Bool.and_eq_true, FE.isZero_iff, FE.isZero_iff, QuadraticAlgebra.ext_iff]; rfl

end EF

end Verifier
