import Verifier.V4.Proof.FormulaCommitment

/-!
# Adaptive soundness: the prover chooses the formula

`soundness_sharded` fixes the formula before the permutation is drawn.  Here the prover
`A : OracleComp St12 (String × ByteArray)` outputs the formula as well as the certificate,
after querying the permutation; the setup then runs on the prover's formula and the verifier
against the setup's commitment on the prover's certificate (`experimentAdaptive`).  The event
bounded is "the formula is not unsatisfiable and the verifier accepts", with the same
`T / 2^128`.

The proof is the non-adaptive one, pointwise in `π`:

* `experimentAdaptive_run`, `experimentAdaptive_bounded`: as for `experimentCommitment`,
  the setup-then-verify experiment returns what the sharded verifier (`verifySharded`,
  recomputing the roots) returns, with no fewer calls (`experimentAdaptiveV4`);
* `experimentAdaptiveV4_run`, `experimentAdaptiveV4_trace`: at each `π`,
  `experimentAdaptiveV4 A` has the result **and the trace** of `experimentV4 A₂ c` for the
  formula `c = (A.run π).1` the prover chooses at `π` (`A₂` is `A` returning only the
  certificate).  Both run `A`, then `verifySharded` on `c`: the same queries in the same order.
  (No reordering is involved: `experimentV4` itself runs the prover first and the verifier,
  roots included, after it.)
* so `determV4` applies at each `π` with that formula: acceptance of a formula that is not
  unsatisfiable puts a collision or a bad chain on the trace of `experimentAdaptiveV4 A`.  The
  bad events depend on the history alone (`chainBadV4`), not on the formula, and their
  probability bounds (`prob_coll_le`, `prob_chain_sharp`) hold for every bounded computation
  (`prob_bad_le`), so the bound is that of `soundness_sharded_ipm`.
-/

namespace Verifier.V4

open OracleComp

/-- The adaptive experiment: the prover outputs a formula and a certificate; the setup runs
on the formula; the verifier checks the certificate against the setup's commitment. -/
def experimentAdaptive (A : OracleComp St12 (String × ByteArray)) : OracleComp St12 Bool :=
  A >>= fun p => setup oraclePerm12 p.1 >>= fun com => verifyWithCommitment oraclePerm12 com p.2

/-- The adaptive experiment with the sharded verifier, which recomputes the roots. -/
def experimentAdaptiveV4 (A : OracleComp St12 (String × ByteArray)) : OracleComp St12 Bool :=
  A >>= fun p => verifySharded oraclePerm12 p.1 p.2

theorem experimentAdaptive_run (A : OracleComp St12 (String × ByteArray)) (π : Equiv.Perm St12) :
    (experimentAdaptive A).run π = (experimentAdaptiveV4 A).run π := by
  have h := experimentCommitment_run (Pure.pure (A.run π).2) (A.run π).1 π
  unfold experimentCommitment experimentV4 at h
  unfold experimentAdaptive experimentAdaptiveV4
  simp only [run_bind, run_pure] at h ⊢
  exact h

theorem experimentAdaptive_bounded {A : OracleComp St12 (String × ByteArray)} {T : ℕ}
    (h : (experimentAdaptive A).Bounded T) : (experimentAdaptiveV4 A).Bounded T :=
  Bounded.bind_congr (fun p m hp => bounded_transfer p.1 p.2 m (by
    rw [Prog.runWith_bind]
    exact hp)) h

/-- At `π`, the adaptive experiment returns what `experimentV4` returns for the formula the
prover chooses at `π`. -/
theorem experimentAdaptiveV4_run (A : OracleComp St12 (String × ByteArray))
    (π : Equiv.Perm St12) :
    (experimentAdaptiveV4 A).run π =
      (experimentV4 (A >>= fun p => Pure.pure p.2) (A.run π).1).run π := by
  unfold experimentAdaptiveV4 experimentV4
  rw [run_bind, run_bind, run_bind]
  rfl

/-- At `π`, the adaptive experiment makes the queries `experimentV4` makes for the formula the
prover chooses at `π`, in the same order. -/
theorem experimentAdaptiveV4_trace (A : OracleComp St12 (String × ByteArray))
    (π : Equiv.Perm St12) :
    (experimentAdaptiveV4 A).trace π =
      (experimentV4 (A >>= fun p => Pure.pure p.2) (A.run π).1).trace π := by
  unfold experimentAdaptiveV4 experimentV4
  rw [trace_bind, trace_bind, trace_bind, run_bind]
  show _ = _ ++ [] ++ _
  rw [List.append_nil]
  rfl

namespace Ipm

open Verifier.HashW Verifier.V4.Hash

/-- **The bad events of any computation**: for `T < 2^128` calls, a collision or a bad chain
on the trace has probability at most `T / 2^128`.  (The tail of `soundness_lt`, for any
computation.) -/
theorem prob_bad_le {α : Type} (X : OracleComp St12 α) (T : ℕ) (hT : X.Bounded T)
    (hT' : T < 2 ^ 128) :
    probPerm (fun π => ¬ NoColl (X.trace π) ∨ HitsChainBad 42 chainBadV4 π (X.trace π)) ≤
      T / 2 ^ 128 := by
  have hq0 : 0 ≤ queryDensity (Fintype.card Fp) := by unfold queryDensity; positivity
  have hB0 : (0 : ℚ) ≤ (1 / 2 ^ 134 + queryDensity (Fintype.card Fp)) *
      ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by positivity
  have hchain := prob_chain_sharp _ hT chainBadV4 hB0 card_chainBadV4_le
    (card_St12_gt T hT')
  rw [card_St12_q] at hchain
  calc probPerm (fun π => ¬ NoColl (X.trace π) ∨ HitsChainBad 42 chainBadV4 π (X.trace π))
      ≤ probPerm (fun π => ¬ NoColl (X.trace π)) +
          probPerm (fun π => HitsChainBad 42 chainBadV4 π (X.trace π)) :=
        probPerm_or_le _ _
    _ ≤ (T : ℚ) / 2 ^ 240 + _ := add_le_add (prob_coll_le _ hT hT'.le) hchain
    _ ≤ (T : ℚ) / 2 ^ 128 := final_arith _ T Verifier.Hash.card_fp_ge hT'

/-- **Adaptive soundness with a one-time setup, in the ideal permutation model.** -/
theorem soundness_adaptive_ipm (A : OracleComp St12 (String × ByteArray)) (T : ℕ)
    (hT : (experimentAdaptive A).Bounded T) :
    probPerm (fun π =>
      (∀ cnf, parseDimacs (A.run π).1 = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf)) ∧
        (experimentAdaptive A).run π = true) ≤ T / 2 ^ 128 := by
  by_cases hbig : 2 ^ 128 ≤ T
  · refine (probPerm_le_one _).trans ?_
    rw [one_le_div (by positivity)]
    exact_mod_cast hbig
  refine (probPerm_mono ?_).trans (prob_bad_le _ T (experimentAdaptive_bounded hT) (by omega))
  rintro π ⟨hsat, hacc⟩
  by_contra hn
  simp only [not_or, not_not] at hn
  rw [experimentAdaptive_run, experimentAdaptiveV4_run] at hacc
  rw [experimentAdaptiveV4_trace] at hn
  obtain ⟨cnf, hp, hu⟩ := determV4 hacc hn.1 hn.2
  exact hsat cnf hp hu

/-- **The non-adaptive theorem is the adaptive one** for the prover that outputs the fixed
formula `cnfText` with its certificate: the setup, which `A` does not depend on, may run
after `A` (`Bounded.comm`, `run_comm`). -/
theorem soundness_commitment_of_adaptive (cnfText : String)
    (hsat : ∀ cnf, parseDimacs cnfText = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf))
    (A : OracleComp St12 ByteArray) (T : ℕ) (hT : (experimentCommitment A cnfText).Bounded T) :
    probPerm (fun π => (experimentCommitment A cnfText).run π = true) ≤ T / 2 ^ 128 := by
  let A' : OracleComp St12 (String × ByteArray) := A >>= fun c => Pure.pure (cnfText, c)
  have heq : experimentAdaptive A' = (A >>= fun c => setup oraclePerm12 cnfText >>= fun com =>
      verifyWithCommitment oraclePerm12 com c) := by
    rw [experimentAdaptive, bind_assoc]
    rfl
  have hb : (experimentAdaptive A').Bounded T := by
    rw [heq]
    exact Bounded.comm (g := fun com c => verifyWithCommitment oraclePerm12 com c) hT
  refine le_trans (probPerm_mono ?_) (soundness_adaptive_ipm A' T hb)
  intro π hacc
  have hrun : A'.run π = (cnfText, A.run π) := run_bind _ _ _
  refine ⟨by rw [hrun]; exact hsat, ?_⟩
  rw [heq, ← run_comm]
  exact hacc

end Ipm

end Verifier.V4
