import Verifier.V4.Proof.Ipm.Bounds
import Verifier.V4.Proof.Ipm.NotBad

/-!
# Three challenges from one duplex chain (the ZK shared round)

The ZK shared round squeezes three extension elements `(α_L, β_L, γ)` from the cross-shard
transcript (`γ` the LogUp terminal mask): nine base samples, the first six
from the state of the absorbing call and the last three from the next (input-free) duplex call
(`sampleCell`, rate `6`).  This is the three-sample case of `Ipm/{Chains,Bad,Bounds,NotBad}`:

* `card_filter_K3K3K3`: nine samples read as three elements of `K3` are uniform;
* `guard3`, `chal3Set`: the guard at `|K3|³ / 2^134` and the chains whose first nine samples
  are a guarded bad triple;
* `card_chal3Set`: at most `|St12|^43 / 2^134` such chains, the bound `card_chal1Set` and
  `card_chal2Set` give (so a ZK `card_roundChains` keeps its shape);
* `mem_chal3Set_iff`: membership read off the samples of the chain `π x, π² x, …`;
* `guard3_eq_self`: a bad set with at most `(e + 1)·|K3|²` triples, `(e + 1)·2^134 < |K3|`
  (`lt_card_of_le_add_one`), passes the guard.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Finset Verifier.OracleComp

/-! ## Nine samples read as three challenges -/

/-- The extension element at samples `o, o + 1, o + 2`, by coefficients. -/
theorem chalAt_eq {m o : ℕ} (u : Fin m → Fp) (h : o + 3 ≤ m) :
    chalAt u o = ofCoeffs3 fun i => u ⟨o + i.val, by omega⟩ := by
  unfold chalAt
  congr 1
  funext i
  rw [dite_eq_left (by omega)]

open Classical in
/-- **Nine samples read as three elements of `K3` are uniform.** -/
theorem card_filter_K3K3K3 (B : Finset (K3 × K3 × K3)) :
    (univ.filter fun u : Fin 9 → Fp => (chalAt u 0, chalAt u 3, chalAt u 6) ∈ B).card =
      B.card := by
  let E6 : (Fin 6 → Fp) ≃ K3 × K3 :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Fp)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) Fp).trans
        (Equiv.prodCongr coeffEquiv3 coeffEquiv3))
  let E : (Fin 9 → Fp) ≃ K3 × K3 × K3 :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Fp)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 6) Fp).trans
        (Equiv.prodCongr coeffEquiv3 E6))
  have hE : ∀ u, E u = (chalAt u 0, chalAt u 3, chalAt u 6) := by
    intro u
    rw [chalAt_eq u (by norm_num), chalAt_eq u (by norm_num), chalAt_eq u (by norm_num),
      ← coeffEquiv3_apply, ← coeffEquiv3_apply, ← coeffEquiv3_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show coeffEquiv3 (fun i => u (Fin.castAdd 6 i)) = _
      congr 1; funext i; congr 1; ext; simp
    · show coeffEquiv3 (fun i => u (Fin.natAdd 3 (Fin.castAdd 3 i))) = _
      congr 1
    · show coeffEquiv3 (fun i => u (Fin.natAdd 3 (Fin.natAdd 3 i))) = _
      congr 1; funext i; congr 1; ext; simp; omega
  have h : (univ.filter fun u : Fin 9 → Fp => (chalAt u 0, chalAt u 3, chalAt u 6) ∈ B) =
      B.map E.symm.toEmbedding := by
    ext u
    rw [mem_map_equiv, Equiv.symm_symm, mem_filter, hE]
    simp
  rw [h, card_map]

/-! ## The guard and the chain set -/

/-- `B`, if it has at most `|K3|³ / 2^134` elements. -/
noncomputable def guard3 (B : Finset (K3 × K3 × K3)) : Finset (K3 × K3 × K3) :=
  if B.card * 2 ^ 134 ≤ Fintype.card K3 ^ 3 then B else ∅

open Classical in
/-- The chains whose first nine samples are a triple of challenges in `guard3 B`. -/
noncomputable def chal3Set (B : Finset (K3 × K3 × K3)) : Finset (List St12) :=
  chainSet 9 fun u => (chalAt u 0, chalAt u 3, chalAt u 6) ∈ guard3 B

/-- A count `c ≤ (e + 1)·q²` with `(e + 1)·2^134 < q` is within `q³ / 2^134`. -/
theorem mul_two_pow_134_le_cube {c e q : ℕ} (hc : c ≤ (e + 1) * q ^ 2)
    (he : (e + 1) * 2 ^ 134 < q) : c * 2 ^ 134 ≤ q ^ 3 :=
  calc c * 2 ^ 134 ≤ (e + 1) * q ^ 2 * 2 ^ 134 := Nat.mul_le_mul_right _ hc
    _ = (e + 1) * 2 ^ 134 * q ^ 2 := by ring
    _ ≤ q * q ^ 2 := Nat.mul_le_mul_right _ he.le
    _ = q ^ 3 := by ring

/-- **A bad set within the shared-round budget passes the guard**: at most `(e + 1)·|K3|²`
triples with `(e + 1)·2^134 < |K3|`. -/
theorem guard3_eq_self {B : Finset (K3 × K3 × K3)} {e : ℕ}
    (hB : B.card ≤ (e + 1) * Fintype.card K3 ^ 2) (he : (e + 1) * 2 ^ 134 < Fintype.card K3) :
    guard3 B = B := by
  unfold guard3
  exact ite_eq_left (mul_two_pow_134_le_cube hB he)

theorem guard3_card (B : Finset (K3 × K3 × K3)) :
    ((guard3 B).card : ℚ) ≤ 1 / 2 ^ 134 * (Fintype.card Fp : ℚ) ^ 9 := by
  unfold guard3
  split_ifs with hB
  · have := (Nat.cast_le (α := ℚ)).2 hB
    rw [card_K3_Fp, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← pow_mul,
      show 3 * 3 = 9 from rfl] at this
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact_mod_cast this
  · simp only [card_empty, Nat.cast_zero]; positivity

/-- **The three-challenge round chains are at most a fraction `2^-134` of all chains.** -/
theorem card_chal3Set (B : Finset (K3 × K3 × K3)) :
    ((chal3Set B).card : ℚ) ≤ 1 / 2 ^ 134 * ((Fintype.card Fp : ℚ) ^ 12) ^ 43 := by
  classical
  unfold chal3Set
  refine card_chainSet_le_q (by norm_num) _ ?_
  have h := card_filter_K3K3K3 (guard3 B)
  convert guard3_card B using 1
  exact_mod_cast congrArg (fun n : ℕ => (n : ℚ)) (by convert h using 2)

/-! ## Membership -/

theorem mem_chal3Set_iff {π : Equiv.Perm St12} (B : Finset (K3 × K3 × K3)) (x : St12) :
    iterList π (π x) 42 ∈ chal3Set B ↔
      (ofCoeffs3 (fun i => sampleAt π x (0 + i)), ofCoeffs3 (fun i => sampleAt π x (3 + i)),
        ofCoeffs3 (fun i => sampleAt π x (6 + i))) ∈ guard3 B := by
  classical
  unfold chal3Set
  rw [mem_chainSet_iff (by norm_num) _ (iterList_len x),
    chalAt_iter π x (by norm_num) (by norm_num), chalAt_iter π x (by norm_num) (by norm_num),
    chalAt_iter π x (by norm_num) (by norm_num)]

end Verifier.V4.Ipm
