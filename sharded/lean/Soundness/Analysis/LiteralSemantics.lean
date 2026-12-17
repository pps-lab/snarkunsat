import Soundness.Model.Prelude
import Mathlib.Tactic.Ring

/-!
# The literal encoding is negation-reversing

`SatLit m σ ℓ` calls `ℓ` σ-true when it is `(v : F)` for a σ-true variable `v ∈ [1, m]`,
or `-(v : F)` for a σ-false one, and calls every other field element σ-false.  For that
to behave like a literal alphabet one fact is needed, and it is the only place the
premise `2 * m < goldilocks` (`varBound`) is ever spent:

* a σ-true element has a σ-false negation (`not_satLit_neg_of_satLit`), and
* on elements that really do encode a literal, "σ-false" and "the negation is σ-true"
  agree (`satLit_neg_iff`).

Both rest on the two arithmetic facts that `2 * m < goldilocks` buys: `v ↦ (v : F)` is
injective on `[1, m]`, and no `(v : F)` with `v ∈ [1, m]` equals `-(w : F)` with
`w ∈ [1, m]` — i.e. the positives and the negatives do not collide.
-/

namespace Soundness.Analysis

open Soundness.Model

/-! The two arithmetic facts `2 * m < goldilocks` buys, kept in their own namespace: the
same two are needed by the `encodeCNF` cross-check in
`Soundness/Analysis/ProblemSettingProof.lean`, which states them under the same names one
namespace up. -/
namespace Encoding

/-- `v ↦ (v : F)` is injective below `goldilocks`. -/
theorem natCast_inj_of_lt {v w : ℕ} (hv : v < goldilocks) (hw : w < goldilocks)
    (h : (v : F) = (w : F)) : v = w := by
  have := (ZMod.natCast_eq_natCast_iff v w goldilocks).1 h
  have : v % goldilocks = w % goldilocks := this
  rwa [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] at this

/-- The positives and the negatives of the encoding do not collide: this is what
`2 * m < goldilocks` buys, applied at `v + w ≤ 2 * m`. -/
theorem natCast_ne_neg {v w : ℕ} (hv : 1 ≤ v) (hvw : v + w < goldilocks) :
    (v : F) ≠ -(w : F) := by
  intro h
  have h0 : ((v + w : ℕ) : F) = 0 := by
    push_cast
    rw [h]
    ring
  have hdvd : goldilocks ∣ v + w := (ZMod.natCast_eq_zero_iff _ _).1 h0
  have hpos : 0 < v + w := lt_of_lt_of_le Nat.zero_lt_one (le_trans hv (Nat.le_add_right _ _))
  exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.2 hvw)

end Encoding

open Encoding

/-- A σ-true element has a σ-false negation.  Unconditional on `ℓ`: no well-formedness
premise is needed in this direction. -/
theorem not_satLit_neg_of_satLit {m : ℕ} {σ : ℕ → Bool} {ℓ : F} (hm : 2 * m < goldilocks)
    (h : SatLit m σ ℓ) : ¬ SatLit m σ (-ℓ) := by
  obtain ⟨v, hv1, hvm, hv⟩ := h
  rintro ⟨w, hw1, hwm, hw⟩
  have hlt : ∀ {a : ℕ}, a ≤ m → a < goldilocks := fun {a} ha =>
    lt_of_le_of_lt (le_trans ha (by omega)) hm
  have hsum : v + w < goldilocks := lt_of_le_of_lt (by omega) hm
  have hsum' : w + v < goldilocks := lt_of_le_of_lt (by omega) hm
  rcases hv with ⟨hℓ, hσv⟩ | ⟨hℓ, hσv⟩ <;> rcases hw with ⟨hℓ', hσw⟩ | ⟨hℓ', hσw⟩
  · -- ℓ = v (σ-true) and -ℓ = w (σ-true): v = -w, impossible
    rw [hℓ] at hℓ'
    exact natCast_ne_neg (v := w) (w := v) hw1 hsum' (by rw [← hℓ'])
  · -- ℓ = v (σ-true) and -ℓ = -w (σ-false): v = w, contradicting σ
    rw [hℓ, neg_inj] at hℓ'
    rw [natCast_inj_of_lt (hlt hvm) (hlt hwm) hℓ'] at hσv
    simp [hσv] at hσw
  · -- ℓ = -v (σ-false) and -ℓ = w (σ-true): v = w, contradicting σ
    rw [hℓ, neg_neg] at hℓ'
    rw [natCast_inj_of_lt (hlt hvm) (hlt hwm) hℓ'] at hσv
    simp [hσv] at hσw
  · -- ℓ = -v (σ-false) and -ℓ = -w (σ-false): -v = w, impossible
    rw [hℓ, neg_neg] at hℓ'
    exact natCast_ne_neg (v := v) (w := w) hv1 hsum (by rw [hℓ'])

/-- `ℓ` encodes a literal of a variable in `[1, m]`.  Nothing in the AIR forces this of a
trace column, which is why the `↔` below is stated with it as a premise. -/
def WFLit (m : ℕ) (ℓ : F) : Prop := ∃ v, 1 ≤ v ∧ v ≤ m ∧ (ℓ = (v : F) ∨ ℓ = -(v : F))

/-- On genuinely encoded literals, σ-falsity of `ℓ` and σ-truth of `-ℓ` agree. -/
theorem satLit_neg_iff {m : ℕ} {σ : ℕ → Bool} {ℓ : F} (hm : 2 * m < goldilocks)
    (hwf : WFLit m ℓ) : SatLit m σ (-ℓ) ↔ ¬ SatLit m σ ℓ := by
  constructor
  · intro h hℓ
    exact not_satLit_neg_of_satLit hm hℓ h
  · intro h
    obtain ⟨v, hv1, hvm, hv⟩ := hwf
    rcases hv with hv | hv
    · refine ⟨v, hv1, hvm, Or.inr ⟨by rw [hv], ?_⟩⟩
      cases hσ : σ v with
      | false => rfl
      | true => exact absurd ⟨v, hv1, hvm, Or.inl ⟨hv, hσ⟩⟩ h
    · refine ⟨v, hv1, hvm, Or.inl ⟨by rw [hv, neg_neg], ?_⟩⟩
      cases hσ : σ v with
      | true => rfl
      | false => exact absurd ⟨v, hv1, hvm, Or.inr ⟨hv, hσ⟩⟩ h

end Soundness.Analysis
