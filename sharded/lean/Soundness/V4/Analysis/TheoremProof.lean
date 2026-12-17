import Soundness.Model.ProblemSetting
import Soundness.Analysis.RupSound
import Soundness.Analysis.UnsatOfLRUP
import Soundness.V4.Analysis.StructuralReadOff
import Soundness.V4.Analysis.RupReadOff

/-!
# Assembly of the sharded v4 soundness theorem

`Soundness.V4.Model.main_theorem_sharded` is `lrupValid_readOff` (the AIR half) paired with
`unsat_of_lrupValid` (the semantic half, which needs no trace; `Soundness/Analysis/UnsatOfLRUP.lean`).  The eight fields of `LRUPValid`:

* `terminal`, `nonempty`, `chain_pos` — `StructuralReadOff` (D7 in the last shard, the D1
  ramp, H8/H9);
* `cite_eq` — the `ZMod` round trip;
* `cite_lt`, `replica` — `copy_cites` (COPY with the end-of-clause flag; the two RANGE limbs
  and P1);
* `rup` — `RupReadOff` (MEM, H4, R_ord and P2);
* `entails` — `entails_of_rup` (`Soundness/Analysis/RupSound.lean`), the classical soundness of a RUP chain.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (Formula LRUPValid Unsat)
open Soundness.V4.Model

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- `LRUPValid.cite_lt` for the sharded read-off. -/
theorem citeLt_readOff (hv : ValidShardedTrace m n L Φ tr) :
    ∀ j i, n ≤ j → j ≤ n + L → 1 ≤ i → i ≤ chainLen tr j + 1 → citeNat tr j i < j := by
  intro j i hj1 hj2 hi1 hi2
  obtain ⟨c, hcj, hcite, -⟩ := copy_cites hv hj1 hj2 hi1 hi2
  have := nL_lt hv
  rw [citeNat, hcite, val_natCast_small (by omega)]
  exact hcj

/-- **The AIR half.**  The certificate read off a valid sharded trace is a correct LRUP
refutation. -/
theorem lrupValid_readOff (hv : ValidShardedTrace m n L Φ tr) :
    LRUPValid m n L (readOff Φ tr) := by
  have hlt := citeLt_readOff hv
  have hrup := rup_readOff hv
  exact
    { terminal := terminal_readOff hv
      nonempty := nonempty_readOff hv
      chain_pos := chainPos_readOff hv
      cite_eq := fun j i _ _ _ _ => (ZMod.natCast_zmod_val (cite tr j i)).symm
      cite_lt := hlt
      replica := fun j i hj1 hj2 hi1 hi2 => (clause_eq_copy hv hj1 hj2 hi1 hi2).symm
      rup := hrup
      entails := Soundness.Analysis.entails_of_rup (κ := readOff Φ tr) hv.varBound hrup hlt }

/-- **The sharded soundness theorem.**  `Soundness.V4.Model.main_theorem_sharded` is this. -/
theorem main_theorem_sharded_proof (hv : ValidShardedTrace m n L Φ tr) :
    LRUPValid m n L (readOff Φ tr) ∧ Unsat m Φ := by
  have hκ := lrupValid_readOff hv
  refine ⟨hκ, Soundness.Analysis.unsat_of_lrupValid hκ hv.clauseCount ?_ ?_⟩
  · intro a ha
    show clauseAt tr Φ a = Φ.getD a []
    rw [clauseAt, ite_eq_left (by rw [hv.clauseCount]; exact ha)]
  · intro a ha _
    show clauseAt tr Φ a = derivedClause tr a
    rw [clauseAt, ite_eq_right (by rw [hv.clauseCount]; omega)]

end Soundness.V4.Analysis
