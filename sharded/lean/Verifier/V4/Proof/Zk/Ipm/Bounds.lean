import Verifier.V4.Proof.Ipm.Bounds
import Verifier.V4.Proof.Zk.Ipm.Bad

/-!
# The ZK bad chains are rare

`card_chainBadZk_le`: at every history and query, `chainBadZk` has at most
`(2^-134 + queryDensity p) · |St12|^43` chains, the bound of `card_chainBadV4_le`; the shared
round's `chal3Set` case is `card_chal3Set` (`Zk/Chal3.lean`).
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Ipm Finset Verifier

theorem card_roundChainsZk (h : Hist 6) (bs : List (List Fp)) :
    ((roundChainsZk h bs).card : ℚ) ≤ 1 / 2 ^ 134 * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by
  unfold roundChainsZk
  dsimp only
  have hz : (0 : ℚ) ≤ 1 / 2 ^ 134 * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by positivity
  split_ifs
  · exact card_chal3Set _
  · exact card_chal1Set _
  · exact card_chal1Set _
  · exact card_chal1Set _
  · exact card_chal1Set _
  · simp only [card_empty, Nat.cast_zero]; exact hz
  · simp only [card_empty, Nat.cast_zero]; exact hz

theorem card_queryChainsZk (h : Hist 6) (bs : List (List Fp)) :
    ((queryChainsZk h bs).card : ℚ) ≤
      queryDensity (Fintype.card Fp) * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by
  unfold queryChainsZk
  dsimp only
  split_ifs
  · exact card_querySet _ _
  · simp only [card_empty, Nat.cast_zero]; unfold queryDensity; positivity

/-- **The ZK bad chains are at most a fraction `2^-134 + queryDensity p` of all chains.** -/
theorem card_chainBadZk_le (h : Hist 6) (q : Verifier.Query St12) :
    ((chainBadZk h q).card : ℚ) ≤
      (1 / 2 ^ 134 + queryDensity (Fintype.card Fp)) * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by
  classical
  have hq0 : 0 ≤ queryDensity (Fintype.card Fp) := by unfold queryDensity; positivity
  have hz : (0 : ℚ) ≤ (1 / 2 ^ 134 + queryDensity (Fintype.card Fp)) *
      ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by positivity
  unfold chainBadZk
  rcases q with x | y
  · simp only
    split
    · calc (((roundChainsZk h _ ∪ queryChainsZk h _).card : ℕ) : ℚ)
          ≤ ((roundChainsZk h _).card : ℚ) + ((queryChainsZk h _).card : ℚ) := by
            exact_mod_cast card_union_le _ _
        _ ≤ _ := by
            rw [add_mul]
            exact add_le_add (card_roundChainsZk _ _) (card_queryChainsZk _ _)
    · simp only [card_empty, Nat.cast_zero]; exact hz
  · simp only [card_empty, Nat.cast_zero]; exact hz

end Verifier.V4.Zk
