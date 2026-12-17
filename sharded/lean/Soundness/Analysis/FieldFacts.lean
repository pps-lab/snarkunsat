import Soundness.Model.Prelude

/-!
# Field plumbing: the modulus is nonzero

`goldilocks` is a numeral only after unfolding, so `NeZero goldilocks` is not found by
instance search; it is provided here once, and every `ZMod.val` lemma (`ZMod.val_lt`,
`ZMod.natCast_zmod_val`, …) becomes available downstream.  Note it is proved from the
*shape* `_ + 1` of the definition, never by evaluating `2 ^ 64 - 2 ^ 32 + 1`.
-/

namespace Soundness.Analysis

open Soundness.Model

/-- The modulus is nonzero — from the `_ + 1` shape of `goldilocks`, not by evaluating
it. -/
instance : NeZero goldilocks := ⟨by unfold goldilocks; exact Nat.succ_ne_zero _⟩

end Soundness.Analysis
