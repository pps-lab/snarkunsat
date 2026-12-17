import Verifier.Proof.BridgeRows

/-!
# Bus bookkeeping

Casts and bounds of `count`, booleanity facts, and the encodings of COPY and MEM tuples as
bus entries (`enc4`, `enc3`).
-/

namespace Verifier.Bridge

open Soundness.Model Verifier

/-! ## Counts -/

theorem count_cast {T : Type} [DecidableEq T] (N : ℕ) (tup : ℕ → T) (mul : ℕ → Fp) (t : T) :
    ((count N tup mul t : ℕ) : Fp) = ∑ i ∈ Finset.range N, (if tup i = t then mul i else 0) := by
  unfold count
  push_cast [Nat.cast_ite, ZMod.natCast_zmod_val]
  rfl

theorem count_le {T : Type} [DecidableEq T] (N : ℕ) (tup : ℕ → T) (mul : ℕ → Fp) (t : T)
    (h : ∀ i < N, (mul i).val ≤ 1) : count N tup mul t ≤ N := by
  unfold count
  calc ∑ i ∈ Finset.range N, (if tup i = t then (mul i).val else 0)
      ≤ ∑ _i ∈ Finset.range N, 1 := by
        refine Finset.sum_le_sum fun i hi => ?_
        split_ifs
        · exact h i (Finset.mem_range.mp hi)
        · exact Nat.zero_le _
    _ = N := by simp

theorem val_le_one_of_bool {x : Fp} (h : x * (x - 1) = 0) : x.val ≤ 1 := by
  rcases bool_of h with rfl | rfl
  · simp
  · simp [ZMod.val_one]

theorem val_le_one_of_bool' {x : Fp} (h : x * (x - 1) = 0) : (1 - x).val ≤ 1 := by
  rcases bool_of h with rfl | rfl
  · simp [ZMod.val_one]
  · simp

theorem countWeight_sum (db : ℕ → ℕ) :
    (List.range 5).foldl (fun acc i => acc + (airs.getD i default).countWeight * 2 ^ db i) 0 =
      5 * 2 ^ db 2 + 4 * 2 ^ db 3 := by
  simp [List.range_succ, airs, InputAir.air, DerivedAir.air, HintAir.air, ConflictAir.air,
    RangeAir.air]

/-! ## Tuples on the buses -/

def enc4 (t : Fp × Fp × Fp × Fp) : List Fp := [t.1 + 1, t.2.1, t.2.2.1, t.2.2.2]
def enc3 (t : Fp × Fp × Fp) : List Fp := [t.1 + 1, t.2.1, t.2.2]

theorem enc4_iff (x0 x1 x2 x3 : Fp) (t : Fp × Fp × Fp × Fp) :
    [x0, x1, x2, x3] = enc4 t ↔ (x0 - 1, x1, x2, x3) = t := by
  obtain ⟨t0, t1, t2, t3⟩ := t
  simp [enc4, sub_eq_iff_eq_add]

theorem enc3_iff (x0 x1 x2 : Fp) (t : Fp × Fp × Fp) :
    [x0, x1, x2] = enc3 t ↔ (x0 - 1, x1, x2) = t := by
  obtain ⟨t0, t1, t2⟩ := t
  simp [enc3, sub_eq_iff_eq_add]

theorem enc4_ne_enc3 (x0 x1 x2 : Fp) (t : Fp × Fp × Fp × Fp) : [x0, x1, x2] ≠ enc4 t := by
  simp [enc4]

theorem ite_neg' {p : Prop} [Decidable p] (x : Fp) :
    (if p then -x else 0) = -(if p then x else 0) := by
  split_ifs <;> simp

section
variable {cnf : Cnf} {idEnd : ℕ} {db : ℕ → ℕ} {main pre : ℕ → ℕ → ℕ → Fp}

theorem airs0 : airs.getD 0 default = InputAir.air := rfl
theorem airs1 : airs.getD 1 default = DerivedAir.air := rfl
theorem airs2 : airs.getD 2 default = HintAir.air := rfl
theorem airs3 : airs.getD 3 default = ConflictAir.air := rfl
theorem airs4 : airs.getD 4 default = RangeAir.air := rfl

theorem singleton_iff (x t : Fp) : [x] = [t] ↔ x = t := by simp

end

end Verifier.Bridge
