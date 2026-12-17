import Verifier.V4.Proof.Ipm.Bounds
import Verifier.V4.Proof.Ipm.Determ
import Verifier.V4.Proof.Ipm.Prob

/-!
# Soundness of the sharded v4 verifier in the ideal permutation model

`soundness_sharded_ipm`: for every prover and every `T` bounding the permutation calls of the
experiment (the prover's and the verifier's), the sharded verifier accepts a satisfiable (or
unparsable) formula with probability at most `T / 2^128`.

For `T ≥ 2^128` the bound is at least `1`.  Otherwise the experiment accepts only if one of two
events happens on its trace (`determV4`):

1. a collision (`prob_coll_le`): `≤ T / 2^240`;
2. a fresh forward call starting a bad chain of `43` states (`chainBadV4`, at most
   `(2^-134 + queryDensity p) · |St12|^43` chains per call, `card_chainBadV4_le`;
   `prob_chain_sharp` with `k = 42`):
   `≤ T · ((2^-134 + queryDensity p) · N^43 / (N − L)^43 + 42·L/(N − L))`, `N = p^12`,
   `L = T + 42`.

`final_arith` sums them below `T / 2^128`: per call `(2^-134 + 57/64·2^-128)·17/16 + 2·2^-134
≈ 0.9941·2^-128 ≤ 2^-128`; the exact query-phase density is `≈ 2^-22·(3/4)^256 = 2^-128.2496`.
-/

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash OracleComp

theorem card_St12_q : (Fintype.card St12 : ℚ) = (Fintype.card Fp : ℚ) ^ 12 := by
  rw [card_St12, Nat.cast_pow]

theorem card_St12_gt (T : ℕ) (hT : T < 2 ^ 128) : T + 42 < Fintype.card St12 := by
  obtain ⟨p, hp⟩ : ∃ p, Fintype.card Fp = p := ⟨_, rfl⟩
  have hc : Fintype.card St12 = p ^ (6 + 6) := by rw [card_St12, hp]
  have hp15 := Verifier.Hash.card_fp_ge
  rw [hp] at hp15
  have hp63 : 2 ^ 63 ≤ p := le_trans (by norm_num) hp15
  have h1 : T + 42 < 2 ^ 129 := by omega
  have h2 : 2 ^ 129 ≤ (2 ^ 63) ^ (6 + 6) := by
    rw [← pow_mul]; apply Nat.pow_le_pow_right <;> norm_num
  rw [hc]
  exact lt_of_lt_of_le h1 (h2.trans (Nat.pow_le_pow_left hp63 _))

/-- **Soundness for `T < 2^128` calls.** -/
theorem soundness_lt (cnfText : String)
    (hsat : ∀ cnf, parseDimacs cnfText = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf))
    (A : OracleComp St12 ByteArray) (T : ℕ) (hT : (experimentV4 A cnfText).Bounded T)
    (hT' : T < 2 ^ 128) :
    cheatProbV4 A cnfText ≤ T / 2 ^ 128 := by
  have hsub : ∀ π, (experimentV4 A cnfText).run π = true →
      ¬ NoColl ((experimentV4 A cnfText).trace π) ∨
        HitsChainBad 42 chainBadV4 π ((experimentV4 A cnfText).trace π) := by
    intro π hacc
    by_contra hn
    simp only [not_or, not_not] at hn
    obtain ⟨cnf, hp, hu⟩ := determV4 hacc hn.1 hn.2
    exact hsat cnf hp hu
  have hq0 : 0 ≤ queryDensity (Fintype.card Fp) := by unfold queryDensity; positivity
  have hB0 : (0 : ℚ) ≤ (1 / 2 ^ 134 + queryDensity (Fintype.card Fp)) *
      ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by positivity
  have hchain := prob_chain_sharp _ hT chainBadV4 hB0 card_chainBadV4_le
    (card_St12_gt T hT')
  rw [card_St12_q] at hchain
  calc cheatProbV4 A cnfText
      = probPerm fun π => (experimentV4 A cnfText).run π = true := rfl
    _ ≤ probPerm fun π => ¬ NoColl ((experimentV4 A cnfText).trace π) ∨
          HitsChainBad 42 chainBadV4 π ((experimentV4 A cnfText).trace π) :=
        probPerm_mono hsub
    _ ≤ probPerm (fun π => ¬ NoColl ((experimentV4 A cnfText).trace π)) +
          probPerm (fun π => HitsChainBad 42 chainBadV4 π ((experimentV4 A cnfText).trace π)) :=
        probPerm_or_le _ _
    _ ≤ (T : ℚ) / 2 ^ 240 + _ := add_le_add (prob_coll_le _ hT hT'.le) hchain
    _ ≤ (T : ℚ) / 2 ^ 128 := final_arith _ T Verifier.Hash.card_fp_ge hT'

/-- **Soundness of the sharded v4 verifier in the ideal permutation model**, for every `T`. -/
theorem soundness_sharded_ipm (cnfText : String)
    (hsat : ∀ cnf, parseDimacs cnfText = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf))
    (A : OracleComp St12 ByteArray) (T : ℕ) (hT : (experimentV4 A cnfText).Bounded T) :
    cheatProbV4 A cnfText ≤ T / 2 ^ 128 := by
  by_cases hbig : 2 ^ 128 ≤ T
  · refine (probPerm_le_one _).trans ?_
    rw [one_le_div (by positivity)]
    exact_mod_cast hbig
  · exact soundness_lt cnfText hsat A T hT (by omega)

end Verifier.V4.Ipm
