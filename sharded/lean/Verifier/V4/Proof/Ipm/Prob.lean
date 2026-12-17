import Verifier.Proof.IPM.Basic

/-!
# The sharp union bound along the query tree, for chains

`prob_hitsChainBad_le` (`Proof/IPM/Basic.lean`, `2^{k+1}·b/|D|^{k+1} + …`) loses a factor `2^{k+1}` the v4
budget cannot afford (the query phase alone uses `2^-128.25` of the `2^-128`).  The same
lazy-sampling argument (`card_hitsE_le`, `card_chain_le`) without the final simplification
gives:

* `prob_chain_sharp`: `≤ n · (B / (|D| − L)^{k+1} + k·L / (|D| − L))`, `L = n + k`, for chain
  bad sets of at most `B` chains each.

Also `probPerm_le_one`.
-/

namespace Verifier.V4.Ipm

open Verifier.OracleComp Verifier.IPM Finset

variable {D α : Type}

/-- **Fresh forward chains are unpredictable** (sharp form). -/
theorem prob_chain_sharp [Fintype D] [DecidableEq D] (A : OracleComp D α) {n k : ℕ}
    (hA : A.Bounded n) (bad : ChainBad D) {B : ℚ} (hB0 : 0 ≤ B)
    (hb : ∀ h q, ((bad h q).card : ℚ) ≤ B) (hn : n + k < Fintype.card D) :
    probPerm (fun π => HitsChainBad k bad π (A.trace π)) ≤
      n * (B / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ)) ^ (k + 1) +
        k * ((n + k : ℕ) : ℚ) / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ))) := by
  classical
  have hd : (0 : ℚ) < (Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ) := by
    have : ((n + k : ℕ) : ℚ) < Fintype.card D := by exact_mod_cast hn
    linarith
  have hε : (0 : ℚ) ≤ B / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ)) ^ (k + 1) +
      k * ((n + k : ℕ) : ℚ) / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ)) :=
    add_nonneg (div_nonneg hB0 (pow_nonneg hd.le _)) (div_nonneg (by positivity) hd.le)
  have hE : ∀ (h : List (Query D × D)) q, h.length < n →
      (((consistentPerms (edges h)).filter fun π => chainE k bad h q (answer π q) π).card : ℚ) ≤
        (B / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ)) ^ (k + 1) +
          k * ((n + k : ℕ) : ℚ) / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ))) *
          (consistentPerms (edges h)).card := by
    intro h q hh
    by_cases hq : (∃ x, q = .fwd x) ∧ Fresh h q
    · obtain ⟨⟨x, rfl⟩, hq⟩ := hq
      have hx : x ∉ (edges h).map Prod.fst := by
        simp only [edges, List.map_map, List.mem_map, not_exists, not_and]
        exact fun e he hx => hq e he hx
      rw [filter_congr (q := fun π => iterList π (π x) k ∈ bad h (.fwd x))
        (fun π _ => by simp [chainE, hq, answer])]
      refine (card_chain_le k (edges h) x (bad h (.fwd x)) hx
        (by simp only [edges, List.length_map]; omega) hn).trans ?_
      rw [mul_comm _ ((consistentPerms (edges h)).card : ℚ)]
      gcongr
      exact hb h _
    · rw [filter_eq_empty_iff.2 fun π _ hP => hq ⟨hP.1, hP.2.1⟩]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg hε (Nat.cast_nonneg _)
  have key := card_hitsE_le (chainE k bad) hε hE A hA [] (by simp)
  rw [consistentPerms_edges_nil, card_univ] at key
  refine probPerm_le_of_card ?_
  refine le_trans (le_of_eq (congrArg (fun s : Finset _ => ((s.card : ℕ) : ℚ)) ?_))
    (key.trans (le_of_eq (by ring)))
  ext π
  simp [hitsChainBad_iff]

/-- A probability is at most `1`. -/
theorem probPerm_le_one [Fintype D] [DecidableEq D] (E : Equiv.Perm D → Prop) :
    probPerm E ≤ 1 := by
  classical
  unfold probPerm
  rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
  exact_mod_cast Finset.card_filter_le _ _

end Verifier.V4.Ipm
