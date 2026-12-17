import Verifier.V4.Proof.Fri.Field
import Verifier.V4.Proof.Numeric.Fri

/-!
# The FRI objects at `K3` against the v4 numeric code

At `K3`: `V4/Proof/Numeric/Fri.lean` describes the executable v4 FRI
arithmetic —

* `queryPoint logMax lh i` is `7 · ω_lh^{rev(i >>> (logMax − lh), lh)}` (`queryPoint_toF`): a
  point of the coset `7·⟨ω_lh⟩`;
* `foldRow idx lh la β evals` is the value at `β` of the interpolant through the subgroup
  points `foldPoint idx lh la i` with values `evals[i]` (`foldRow_spec`) —

and this file checks that these agree with the generic `Run` of `Proof/Fri/Query.lean` (subgroups `dom n`, reduced openings
unshifted):

* `queryPoint_eq_ptTop3`: the queried point of height `h` is `7 · (ptTop omegaK3 L i)^{2^{L−h}}`;
* `fold_eq_foldPoint3` / `foldRow_toK3_eq_fold`: `foldRow` on a row holding `g` at the fiber
  points computes `fold g (lh + la) la β` at the folded point `ω_lh^{rev(idx, lh)}`;
* `foldPoint_self` (`Proof/Numeric/Fri.lean`) puts the queried point at position `idx % 2^la` of the row.
-/

namespace Verifier.V4.Fri

open Polynomial Finset Soundness.Model Verifier.Fri

/-- The point of log-height `h` of query index `i`, as v4's `queryPoint` computes it, is `7`
times the `2^{L−h}`-th power of the top point. -/
theorem queryPoint_eq_ptTop3 {L h : ℕ} (hh : h ≤ L) (hL : L ≤ 32) (i : ℕ) :
    ι3 (queryPoint L h i).toF = ι3 7 * ptTop omegaK3 L i ^ 2 ^ (L - h) := by
  rw [Numeric.queryPoint_toF L h i (by omega), map_mul, ptTop_pow omegaK3 hh ?_ ?_ i]
  · simp [omegaK3]
  · rw [omegaK3, omegaK3, ← map_pow, show L = h + (L - h) by omega, Nat.add_sub_cancel_left,
      ωF_pow_two_pow (by omega)]
  · rw [omegaK3, ← map_pow, ωF_pow_n (by omega), map_one]

/-- The fiber points of `foldRow`, in `K3`, are the fiber of the folded point. -/
theorem image_foldPoint_eq_fiber3 {idx lh la : ℕ} (h : lh + la ≤ 32) :
    (univ : Finset (Fin (2 ^ la))).image
        (fun i : Fin (2 ^ la) => ι3 (Verifier.Numeric.foldPoint idx lh la i)) =
      fiber (lh + la) la (ι3 (ωF lh ^ reverseBits idx lh)) := by
  refine eq_fiber_of_card (fun x hx => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    rw [mem_fiber, ← map_pow, ← map_pow, Verifier.Numeric.foldPoint_pow _ _ _ _ h, pow_add,
      mul_comm (2 ^ lh), pow_mul, Verifier.Numeric.foldPoint_pow _ _ _ _ h, ← pow_mul,
      mul_comm, pow_mul, ωF_pow_n (by omega), one_pow, map_one]
    exact ⟨rfl, rfl⟩
  · rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j hij
    exact Fin.ext (Verifier.Numeric.foldPoint_injective idx lh la h i.2 j.2 (ι3_injective hij))

/-- **`fold` is `foldRow`'s interpolant** (at `K3`). -/
theorem fold_eq_foldPoint3 (g : K3 → K3) {idx lh la : ℕ} (h : lh + la ≤ 32) (β : K3) :
    fold g (lh + la) la β (ι3 (ωF lh ^ reverseBits idx lh)) =
      (Lagrange.interpolate (univ : Finset (Fin (2 ^ la)))
        (fun i => ι3 (Verifier.Numeric.foldPoint idx lh la i))
        (fun i => g (ι3 (Verifier.Numeric.foldPoint idx lh la i)))).eval β := by
  have hinj : Set.InjOn (fun i : Fin (2 ^ la) => ι3 (Verifier.Numeric.foldPoint idx lh la i))
      (univ : Finset (Fin (2 ^ la))) := fun i _ j _ hij =>
    Fin.ext (Verifier.Numeric.foldPoint_injective idx lh la h i.2 j.2 (ι3_injective hij))
  have himg := image_foldPoint_eq_fiber3 (idx := idx) h
  refine fold_eq_of_interp β ?_ fun x hx => ?_
  · rw [← himg, card_image_of_injOn hinj]
    exact Lagrange.degree_interpolate_lt _ hinj
  · rw [← himg] at hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact Lagrange.eval_interpolate_at_node _ hinj hi

/-- **`foldRow` computes the fold** (v4): on a row holding `g` at the fiber points, `foldRow`
returns `fold g (lh + la) la β` at the folded point `ω_lh^{rev(idx, lh)}`. -/
theorem foldRow_toK3_eq_fold (g : K3 → K3) {idx lh la : ℕ} (h : lh + la ≤ 32) (beta : EF3)
    (evals : Array EF3) (hev : evals.size = 2 ^ la)
    (hrow : ∀ i < 2 ^ la,
      (evals.getD i EF3.zero).toK3 = g (ι3 (Verifier.Numeric.foldPoint idx lh la i))) :
    (foldRow idx lh la beta evals).toK3 =
      fold g (lh + la) la beta.toK3 (ι3 (ωF lh ^ reverseBits idx lh)) := by
  rw [Numeric.foldRow_spec idx lh la beta evals h hev, fold_eq_foldPoint3 g h]
  congr 2
  funext i
  exact hrow i i.2

end Verifier.V4.Fri
