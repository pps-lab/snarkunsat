import Soundness.Model.Prelude

/-!
# One row makes a bus count positive

`Soundness.Model.count` is a sum over `Finset.range N` of `ZMod.val` of a multiplicity
column, so it is a sum of naturals and every term is non-negative.  Exhibiting a single
row that carries the tuple `t` with a multiplicity whose canonical representative is
non-zero therefore makes the count positive.

This is the *only* thing the "a consumed tuple was provided by somebody" step needs from
the sum: `Balanced` transports positivity from the consumer side to the provider side, and
a positive `count` on the provider side is a non-empty sum, hence a row.  Both directions
are used — COPY (`replica_readOff`) and RNG16 (`citeLt_readOff`) need the same step — so
it is stated once here, with no trace, table or field content in it.

The multiplicity hypothesis is stated as `(mul r).val ≠ 0` rather than `mul r = 1`
because `count` reads the multiplicity through `ZMod.val`: what matters is that the
canonical representative is non-zero, and a caller holding `mul r = 1` discharges it with
`ZMod.val_one` (which needs `1 < goldilocks`, and nothing more).
-/

namespace Soundness.Analysis

open Soundness.Model

/-- The modulus is bigger than `1`.  Needed wherever `(1 : F).val = 1` is, and proved
from the numeral rather than from primality. -/
theorem one_lt_goldilocks : 1 < goldilocks := by unfold goldilocks; decide

/-- `(1 : F).val = 1`: the multiplicity of a row gated by a bit column that is set. -/
theorem val_one_F : (1 : F).val = 1 := by
  have : Fact (1 < goldilocks) := ⟨one_lt_goldilocks⟩
  exact ZMod.val_one _

/-- **One row is enough.**  A row below the table height carrying the tuple `t` with a
multiplicity of non-zero canonical representative makes the bus count of `t` positive. -/
theorem count_pos_of_row {T : Type} [DecidableEq T] {N : ℕ} {tup : ℕ → T} {mul : ℕ → F}
    {t : T} {r : ℕ} (hr : r < N) (htup : tup r = t) (hmul : (mul r).val ≠ 0) :
    0 < count N tup mul t := by
  have hmem : r ∈ Finset.range N := Finset.mem_range.mpr hr
  have hle := Finset.single_le_sum
    (f := fun i => if tup i = t then (mul i).val else 0) (fun i _ => Nat.zero_le _) hmem
  simp only [htup, ite_eq_left] at hle
  have : 0 < (mul r).val := Nat.pos_of_ne_zero hmul
  unfold count
  omega

end Soundness.Analysis
