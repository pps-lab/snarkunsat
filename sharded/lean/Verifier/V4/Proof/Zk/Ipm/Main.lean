import Verifier.V4.Proof.Ipm.Main
import Verifier.V4.Proof.Zk.Ipm.Bounds
import Verifier.V4.Proof.Zk.Ipm.Determ

/-!
# Soundness of the sharded ZK verifier in the ideal permutation model (fixed opening)

`soundness_sharded_zk_ipm`: for every opening `o` that does not open to an unsatisfiable
formula, every prover and every `T` bounding the permutation calls of the fixed-opening
experiment, the reference verifier accepts with probability at most `T / 2^128`.  The proof is
`soundness_sharded_ipm`'s (`V4/Proof/Ipm/Main.lean`) with `determZk` and `chainBadZk`:
`prob_coll_le`, `prob_chain_sharp` (with `card_chainBadZk_le`, the bound of
`card_chainBadV4_le`) and `final_arith` are reused verbatim.
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Ipm OracleComp Verifier Verifier.V4

/-- **The bad events of any computation, ZK chains**: for `T < 2^128` calls, a collision or a
`chainBadZk` chain on the trace has probability at most `T / 2^128` (`prob_bad_le`). -/
theorem prob_bad_le_zk {α : Type} (X : OracleComp St12 α) (T : ℕ) (hT : X.Bounded T)
    (hT' : T < 2 ^ 128) :
    probPerm (fun π => ¬ NoColl (X.trace π) ∨ HitsChainBad 42 chainBadZk π (X.trace π)) ≤
      T / 2 ^ 128 := by
  have hq0 : 0 ≤ queryDensity (Fintype.card Fp) := by unfold queryDensity; positivity
  have hB0 : (0 : ℚ) ≤ (1 / 2 ^ 134 + queryDensity (Fintype.card Fp)) *
      ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by positivity
  have hchain := prob_chain_sharp _ hT chainBadZk hB0 card_chainBadZk_le
    (card_St12_gt T hT')
  rw [card_St12_q] at hchain
  calc probPerm (fun π => ¬ NoColl (X.trace π) ∨ HitsChainBad 42 chainBadZk π (X.trace π))
      ≤ probPerm (fun π => ¬ NoColl (X.trace π)) +
          probPerm (fun π => HitsChainBad 42 chainBadZk π (X.trace π)) :=
        probPerm_or_le _ _
    _ ≤ (T : ℚ) / 2 ^ 240 + _ := add_le_add (prob_coll_le _ hT hT'.le) hchain
    _ ≤ (T : ℚ) / 2 ^ 128 := final_arith _ T Verifier.Hash.card_fp_ge hT'

/-- **Soundness of the reference ZK verifier for a fixed opening, in the ideal permutation
model**, for every `T`. -/
theorem soundness_sharded_zk_ipm (o : ZkOpening)
    (hsat : ∀ cnf, decodeSkeleton o = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf))
    (A : OracleComp St12 ByteArray) (T : ℕ) (hT : (experimentZkFixed A o).Bounded T) :
    probPerm (fun π => (experimentZkFixed A o).run π = true) ≤ T / 2 ^ 128 := by
  by_cases hbig : 2 ^ 128 ≤ T
  · refine (probPerm_le_one _).trans ?_
    rw [one_le_div (by positivity)]
    exact_mod_cast hbig
  refine (probPerm_mono ?_).trans (prob_bad_le_zk _ T hT (by omega))
  intro π hacc
  by_contra hn
  simp only [not_or, not_not] at hn
  obtain ⟨cnf, hp, hu⟩ := determZk hacc hn.1 hn.2
  exact hsat cnf hp hu

end Verifier.V4.Zk
