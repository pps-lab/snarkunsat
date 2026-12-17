import Verifier.V4.Proof.Counting
import Verifier.V4.Proof.Fri.Budget
import Verifier.V4.Proof.Zk.Chal3

/-!
# The per-round budget of the sharded ZK verifier

Every round of the ZK protocol has error below the per-round guard `2^-134` of the soundness
proof, i.e. its numerator `e` (over `|K3|`, or `|K3|²` for the shared round) has
`e · 2^134 < |K3|`.  The facts are kernel-safe: nothing evaluates `p³` or `Fintype.card`;
everything goes through `six_mul_two_pow_55_add_one_lt_card` / `two_pow_191_le_card_K3`
(`card_K3` and numerals of ~192 bits).

| round | numerator | lemma |
|---|---|---|
| shared `(α_L, β_L, γ)` | `(6N + 1)·|K3|²`, `N ≤ 2^55` | `shared_margin_zk`, `shared_guard_zk` |
| α per shard | `Σ #constraints ≤ 5 · 40` | `alpha_margin_zk`, `alpha_sum_le_zk` |
| ζ per shard | `Σ 4·2^{db_ext} ≤ 20 · 2^32` | `zeta_margin_zk`, `zeta_sum_le_zk` |
| FRI batching | `2·F·2^33`, `F = 459 / 380` | `friBatch_guard_zk_459`, `friBatch_guard_zk_380` |
| FRI folding | `12·2^L`, `L ≤ 32` | unchanged (`betaBadSet_budget_K3`) |

(The query phase is unchanged: rate `1/2`, `(3/4)^256 · 2^-22`.)
-/

namespace Verifier.V4.Zk

open Finset Verifier.V4.Fri Verifier.V4.Ipm

/-! ## The shared round -/

/-- **Shared round**: `(6N + 1) · 2^134 < |K3|` for `N ≤ 2^55` lookup occurrences. -/
theorem shared_margin_zk {N : ℕ} (hN : N ≤ 2 ^ 55) : (6 * N + 1) * 2 ^ 134 < Fintype.card K3 :=
  six_mul_add_one_lt_card hN

/-- The shared round at the cap: `(6 · 2^55 + 1) · 2^134 < |K3|`. -/
theorem shared_margin_zk_cap : (6 * 2 ^ 55 + 1) * 2 ^ 134 < Fintype.card K3 :=
  six_mul_two_pow_55_add_one_lt_card

/-- **The shared round's bad triples pass the guard**: at most `(6N + 1)·|K3|²` of them,
`N ≤ 2^55`. -/
theorem shared_guard_zk {B : Finset (K3 × K3 × K3)} {N : ℕ} (hN : N ≤ 2 ^ 55)
    (hB : B.card ≤ (6 * N + 1) * Fintype.card K3 ^ 2) : guard3 B = B :=
  guard3_eq_self hB (shared_margin_zk hN)

/-! ## A shard's `α` -/

/-- At most five instances of at most `40` constraints each: `Σ ≤ 200`. -/
theorem alpha_sum_le_zk {k : ℕ} (hk : k ≤ 5) (c : ℕ → ℕ) (hc : ∀ i < k, c i ≤ 40) :
    ∑ i ∈ range k, c i ≤ 200 :=
  calc ∑ i ∈ range k, c i ≤ ∑ _i ∈ range k, 40 :=
        sum_le_sum fun i hi => hc i (mem_range.mp hi)
    _ = k * 40 := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ 200 := by omega

/-- **α round**: `200 · 2^134 < |K3|`. -/
theorem alpha_margin_zk_cap : 200 * 2 ^ 134 < Fintype.card K3 :=
  lt_card_of_le (by norm_num)

/-- Every α numerator `e ≤ 200` is within the guard. -/
theorem alpha_margin_zk {e : ℕ} (he : e ≤ 200) : e * 2 ^ 134 < Fintype.card K3 :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ he) alpha_margin_zk_cap

/-! ## A shard's `ζ` -/

/-- At most five instances at extended degree bits `≤ 32`: `Σ 4·2^{db_ext} ≤ 20 · 2^32`. -/
theorem zeta_sum_le_zk {k : ℕ} (hk : k ≤ 5) (db : ℕ → ℕ) (hdb : ∀ i < k, db i ≤ 32) :
    ∑ i ∈ range k, 4 * 2 ^ db i ≤ 20 * 2 ^ 32 :=
  calc ∑ i ∈ range k, 4 * 2 ^ db i ≤ ∑ _i ∈ range k, 4 * 2 ^ 32 :=
        sum_le_sum fun i hi =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hdb i (mem_range.mp hi)))
    _ = k * (4 * 2 ^ 32) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ 5 * (4 * 2 ^ 32) := Nat.mul_le_mul_right _ hk
    _ = 20 * 2 ^ 32 := by ring

/-- **ζ round**: `20 · 2^32 · 2^134 < |K3|` (`2^170.3`). -/
theorem zeta_margin_zk_cap : 20 * 2 ^ 32 * 2 ^ 134 < Fintype.card K3 :=
  lt_card_of_le (by norm_num)

/-- Every ζ numerator `e ≤ 20 · 2^32` is within the guard. -/
theorem zeta_margin_zk {e : ℕ} (he : e ≤ 20 * 2 ^ 32) : e * 2 ^ 134 < Fintype.card K3 :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ he) zeta_margin_zk_cap

/-! ## FRI batching -/

/-- **FRI batching, shard 0** (`F = 459`, heights `≤ 33`): within the guard `2^-134`. -/
theorem friBatch_guard_zk_459 : 2 * 459 * 2 ^ 33 * 2 ^ 134 ≤ Fintype.card K3 :=
  mul_two_pow_134_le friBatch_budget_K3_459

/-- **FRI batching, other shards** (`F = 380`, heights `≤ 33`). -/
theorem friBatch_guard_zk_380 : 2 * 380 * 2 ^ 33 * 2 ^ 134 ≤ Fintype.card K3 :=
  mul_two_pow_134_le friBatch_budget_K3_380

end Verifier.V4.Zk
