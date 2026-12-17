import Verifier.Proof.Fri.Bad
import Verifier.V4.Proof.Fri.Field

/-!
# The FRI round bad sets at `K3`, and their budget

The bad sets of `Proof/Fri` (`Fri/Deep.lean`, `Fri/Bad.lean`) are generic over the field; at `K3`:

* the batching challenge `α`: `Openings.alphaBadSet`, at most `Σ_{h∈H} 2·m_h·2^h`
  (`card_alphaBadSet_le`);
* each folding challenge `β_r`: `betaBadSet gOf input L` (the union over every shape the prover
  may still claim for the round), at most `12·2^L` (`card_betaBadSet_le`); outside it the
  round is good (`betaGood_of_not_mem`).

This file adds the v4 budget: with `|K3| = p³ ≥ 2^191` (`two_pow_191_le_card_K3`, from
`card_K3` without evaluating anything), both are at most `|K3| · 2^-140`, written
`card · 2^140 ≤ |K3|`:

* `betaBadSet_budget_K3`: for `L ≤ 32` (`pcsVerify` rejects `logMax > 32`):
  `12·2^32·2^140 < 2^176 ≤ 2^191`;
* `alphaBadSet_budget_K3`: when every opened height is `≤ 33` (`degreeBits ≤ 32` in `shapeOK`)
  and there are at most `360` terms in all (`Pcs/Claims.lean`): `2·360·2^33·2^140 < 2^183 ≤ 2^191`.
  The term count and the height are parameters of `alphaBadSet_budget_K3_of`; any count
  `F ≤ 512` at heights `≤ 33` fits (`friBatch_budget_K3`), in particular the ZK counts
  `F = 459` (shard 0) and `380` (`alphaBadSet_budget_K3_459`, `alphaBadSet_budget_K3_380`).

The per-round error `≤ 2^-140` is within the per-round guard `2^-134` of the soundness proof
(`Ipm/Bad.lean`, which weakens these bounds with `mul_two_pow_134_le`).
-/

namespace Verifier.V4.Fri

open Finset Soundness.Model Verifier.Fri

/-- `2^63 ≤ p`. -/
theorem two_pow_63_le_goldilocks : 2 ^ 63 ≤ goldilocks := by
  unfold goldilocks; norm_num

/-- `2^191 < p³` (`p = 2^64 − 2^32 + 1`, so `p³ > 2^191`; checked on the ~192-bit literals). -/
theorem two_pow_191_lt_goldilocks_cube : 2 ^ 191 < goldilocks ^ 3 := by
  unfold goldilocks; norm_num

/-- **`|K3| ≥ 2^191`**, from `|K3| = p³` (no cardinality is evaluated). -/
theorem two_pow_191_le_card_K3 : 2 ^ 191 ≤ Fintype.card K3 := by
  rw [card_K3]; exact two_pow_191_lt_goldilocks_cube.le

/-- **The folding bad set of a round is within `|K3| · 2^-140`** (`L ≤ 32`). -/
theorem betaBadSet_budget_K3 (gOf : ℕ → ℕ → K3 → K3) (input : ℕ → K3 → K3) {L : ℕ}
    (hL : L ≤ 32) : (betaBadSet gOf input L).card * 2 ^ 140 ≤ Fintype.card K3 := by
  have h1 := card_betaBadSet_le gOf input L
  have h2 : 2 ^ L ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hL
  have h3 : (betaBadSet gOf input L).card * 2 ^ 140 ≤ (2 ^ 4 * 2 ^ 32) * 2 ^ 140 := by
    apply Nat.mul_le_mul_right; omega
  have h4 : (2 ^ 4 * 2 ^ 32) * 2 ^ 140 ≤ 2 ^ 191 := by
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right <;> norm_num
  exact h3.trans (h4.trans two_pow_191_le_card_K3)

/-- The batching bad set, bounded by the total number of terms and the largest height. -/
theorem card_alphaBadSet_le_total (o : Openings K3) (s : K3) (H : Finset ℕ) {hmax : ℕ}
    (hH : ∀ h ∈ H, h ≤ hmax) :
    (o.alphaBadSet s H).card ≤ 2 * (∑ h ∈ H, o.m h) * 2 ^ hmax := by
  refine (o.card_alphaBadSet_le s H).trans ?_
  rw [mul_sum, sum_mul]
  exact sum_le_sum fun h hh =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hH h hh))

/-- **The batching bad set is within `|K3| · 2^-140`**, for any term count `F` and largest
height `hmax` with `2·F·2^hmax·2^140 ≤ |K3|`. -/
theorem alphaBadSet_budget_K3_of (o : Openings K3) (s : K3) (H : Finset ℕ) {hmax F : ℕ}
    (hH : ∀ h ∈ H, h ≤ hmax) (hm : ∑ h ∈ H, o.m h ≤ F)
    (hbud : 2 * F * 2 ^ hmax * 2 ^ 140 ≤ Fintype.card K3) :
    (o.alphaBadSet s H).card * 2 ^ 140 ≤ Fintype.card K3 := by
  have h1 := card_alphaBadSet_le_total o s H hH
  have h3 : (o.alphaBadSet s H).card * 2 ^ 140 ≤ (2 * F * 2 ^ hmax) * 2 ^ 140 :=
    Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)))
  exact h3.trans hbud

/-- The batching numerator at heights `≤ 33` fits for up to `512` terms:
`2·512·2^33·2^140 = 2^183 ≤ 2^191 ≤ |K3|`. -/
theorem friBatch_budget_K3 {F : ℕ} (hF : F ≤ 512) :
    2 * F * 2 ^ 33 * 2 ^ 140 ≤ Fintype.card K3 := by
  have h1 : 2 * F * 2 ^ 33 * 2 ^ 140 ≤ 2 * 512 * 2 ^ 33 * 2 ^ 140 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hF))
  have h2 : 2 * 512 * 2 ^ 33 * 2 ^ 140 ≤ 2 ^ 191 := by norm_num
  exact h1.trans (h2.trans two_pow_191_le_card_K3)

/-- The ZK batching numerator of shard 0 (`F = 459` terms, heights `≤ 33`). -/
theorem friBatch_budget_K3_459 : 2 * 459 * 2 ^ 33 * 2 ^ 140 ≤ Fintype.card K3 :=
  friBatch_budget_K3 (by norm_num)

/-- The ZK batching numerator of every other shard (`F = 380` terms, heights `≤ 33`). -/
theorem friBatch_budget_K3_380 : 2 * 380 * 2 ^ 33 * 2 ^ 140 ≤ Fintype.card K3 :=
  friBatch_budget_K3 (by norm_num)

/-- **The ZK batching bad set is within `|K3| · 2^-140`**: heights `≤ 33`, at most `459` terms
(shard 0; the other shards have `380`). -/
theorem alphaBadSet_budget_K3_459 (o : Openings K3) (s : K3) (H : Finset ℕ)
    (hH : ∀ h ∈ H, h ≤ 33) (hm : ∑ h ∈ H, o.m h ≤ 459) :
    (o.alphaBadSet s H).card * 2 ^ 140 ≤ Fintype.card K3 :=
  alphaBadSet_budget_K3_of o s H hH hm friBatch_budget_K3_459

/-- The ZK batching bad set of a shard other than shard 0 (at most `380` terms). -/
theorem alphaBadSet_budget_K3_380 (o : Openings K3) (s : K3) (H : Finset ℕ)
    (hH : ∀ h ∈ H, h ≤ 33) (hm : ∑ h ∈ H, o.m h ≤ 380) :
    (o.alphaBadSet s H).card * 2 ^ 140 ≤ Fintype.card K3 :=
  alphaBadSet_budget_K3_of o s H hH hm friBatch_budget_K3_380

/-- **The batching bad set is within `|K3| · 2^-140`** when every opened height is `≤ 33` and
there are at most `360` terms (`2·360·2^33·2^140 < 2^183`); the non-ZK statement, a
corollary of `alphaBadSet_budget_K3_of`. -/
theorem alphaBadSet_budget_K3 (o : Openings K3) (s : K3) (H : Finset ℕ)
    (hH : ∀ h ∈ H, h ≤ 33) (hm : ∑ h ∈ H, o.m h ≤ 360) :
    (o.alphaBadSet s H).card * 2 ^ 140 ≤ Fintype.card K3 :=
  alphaBadSet_budget_K3_of o s H hH hm (friBatch_budget_K3 (by norm_num))

end Verifier.V4.Fri
