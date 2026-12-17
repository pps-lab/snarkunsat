import Verifier.V4.Proof.Ipm.Bad
import Verifier.V4.Proof.Ipm.Samples

/-!
# A challenge call of a good trace is not bad

`not_bad`: on a trace without collision and without a bad chain, a call `x` ending a duplex chain
(all its calls in the trace) first occurs as a fresh forward query whose history determines the
absorbed blocks, and the chain `π x, π² x, …` is neither a round chain nor a query chain of that
history.  `mem_chal1Set_iff`, `mem_chal2Set_iff`, `mem_querySet_of` read the membership off the
samples.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash OracleComp Finset

variable {π : Equiv.Perm St12}

theorem iterList_len (x : St12) : (iterList π (π x) 42).length = chainLen := by
  rw [length_iterList, chainLen_eq]

theorem mem_chal1Set_iff (B : Finset K3) (x : St12) :
    iterList π (π x) 42 ∈ chal1Set B ↔ ofCoeffs3 (fun i => sampleAt π x (0 + i)) ∈ guard1 B := by
  classical
  unfold chal1Set
  rw [mem_chainSet_iff (by norm_num) _ (iterList_len x), chalAt_iter π x (by norm_num) (by norm_num)]

theorem mem_chal2Set_iff (B : Finset (K3 × K3)) (x : St12) :
    iterList π (π x) 42 ∈ chal2Set B ↔
      (ofCoeffs3 (fun i => sampleAt π x (0 + i)), ofCoeffs3 (fun i => sampleAt π x (3 + i))) ∈
        guard2 B := by
  classical
  unfold chal2Set
  rw [mem_chainSet_iff (by norm_num) _ (iterList_len x), chalAt_iter π x (by norm_num) (by norm_num),
    chalAt_iter π x (by norm_num) (by norm_num)]

theorem mem_querySet_of (L : ℕ) (pass : Finset ℕ) (x : St12) (hL : L ≤ 32)
    (hfar : 4 * pass.card ≤ 3 * 2 ^ L) (hpow : (sampleAt π x 0).val % 2 ^ queryPowBits = 0)
    (hidx : ∀ j < numQueries, (sampleAt π x (j + 1)).val % 2 ^ L ∈ pass) :
    iterList π (π x) 42 ∈ querySet L pass := by
  classical
  unfold querySet
  rw [ite_eq_left ⟨hL, hfar⟩, mem_chainSet_iff (by unfold numQueries; norm_num) _ (iterList_len x)]
  refine ⟨?_, fun j => ?_⟩
  · show (sampleL (iterList π (π x) 42) 0).val % 2 ^ queryPowBits = 0
    rw [sampleL_iterList π x (by norm_num)]
    exact hpow
  · have hj := j.2
    show (sampleL (iterList π (π x) 42) (j.val + 1)).val % 2 ^ L ∈ pass
    rw [sampleL_iterList π x (by unfold numQueries at hj; omega)]
    exact hidx j hj

/-- **A challenge call of an accepting trace is not bad.** -/
theorem not_bad {t : Hist 6} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
    (hc : ¬ HitsChainBad 42 chainBadV4 π t) {xs0 : List St12} {x : St12} {bs0 : List (List Fp)}
    (hd : DChain π xs0 x bs0) (hin : ∀ y ∈ xs0 ++ [x], y ∈ t.map inp) :
    absorbedBlocks (t.take (firstIdx t x)) x = some bs0 ∧
      iterList π (π x) 42 ∉ roundChains (t.take (firstIdx t x)) bs0 ∧
      iterList π (π x) 42 ∉ queryChains (t.take (firstIdx t x)) bs0 := by
  obtain ⟨hlt, hget, hfr, -, hab⟩ := duplex_timing ht hnc hd hin
  have hget' : t[firstIdx t x] = (.fwd x, π x) := by
    rw [List.getElem?_eq_some_iff] at hget
    exact hget.2
  have key : iterList π (π x) 42 ∉ chainBadV4 (t.take (firstIdx t x)) (.fwd x) := by
    intro hm
    exact hc ⟨firstIdx t x, hlt, ⟨x, by rw [hget']⟩, by rw [hget']; exact hfr,
      by rw [hget']; exact hm⟩
  unfold chainBadV4 at key
  simp only [hab, Finset.mem_union, not_or] at key
  exact ⟨hab, key⟩

end Verifier.V4.Ipm
