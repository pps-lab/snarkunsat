import Soundness.V4.Private.Model
import Soundness.V4.Private.Analysis.Core

/-!
# Soundness of the v4 constraint system with private shard boundaries

If the shards' traces form a `ValidPrivTrace` for the formula `Φ` — every shard satisfies the
private-boundary AIRs with the publics the verifier derives from the table heights, and the
three buses balance in `F` across all shards under the cross-shard multiplicity bound — then
`Φ` is unsatisfiable.  An unconditional implication over the traces, as
`Soundness.V4.Model.main_theorem_sharded`; no certificate is read off here.

The proof is semantic (`Soundness.V4.Private.Analysis`): for a satisfying `σ`, every id
below `2^40` is `CopyGood` by strong induction — input ids since `σ` satisfies `Φ`, derived
ids since each is a real conflict line of its shard (`end_binding`: `e_d ≤ e_c`), which by
`core` has a σ-true clause literal.  The final shard has a real conflict line `e_d + 1` that
owns no clause literal (`end_binding`: `e_d + 1 ≤ e_c`), and `core` contradicts that.
-/

namespace Soundness.V4.Private

open Soundness.Model (Formula Unsat)
open Soundness.V4.Private.Analysis

/-- **Soundness of the sharded v4 constraint system with private shard boundaries.** -/
theorem main_theorem_private {m n : ℕ} {Φ : Formula} {tr : PrivTrace}
    (hvalid : ValidPrivTrace m n Φ tr) : Unsat m Φ := by
  intro σ hσ
  have hgood : ∀ j, j ≤ 2 ^ 40 → CopyGood m σ tr j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    rcases Nat.lt_or_ge j n with hjn | hjn
    · exact copyGood_input hvalid hσ hjn
    · refine copyGood_derived hvalid hjn hj ?_
      rintro ⟨k, hk, i, hi, hre, hid⟩
      obtain ⟨ed, ec, hreal, -, hcov, hle⟩ := end_binding hvalid hk
      obtain ⟨d, hd, hdid⟩ := hreal i hi hre
      obtain ⟨r, hr, hrr, hrl⟩ := hcov d (by omega)
      exact core hvalid hj (fun c hc => ih c hc (by omega)) hk hr hrr
        (by rw [hrl, ← hdid, hid])
  -- the final shard derives `⊥` on a line that owns no clause literal
  have hS := hvalid.numSegs_pos
  have hk : tr.numSegs - 1 < tr.numSegs := by omega
  obtain ⟨ed, ec, hreal, hecs, hcov, hle⟩ := end_binding hvalid hk
  have hf : finalNat tr.numSegs (tr.numSegs - 1) = 1 := by
    unfold finalNat; rw [ite_eq_left (by omega)]
  obtain ⟨r, hr, hrr, hrl⟩ := hcov (ed + 1) (by omega)
  have hrng := range_le hvalid hk
  obtain ⟨k', hk', i, hi, hre, hid, -⟩ :=
    core hvalid (j := tr.starts (tr.numSegs - 1) + (ed + 1)) (by omega)
      (fun c hc => hgood c (by omega)) hk hr hrr hrl
  have hkk := derived_shard hvalid hk (d := ed + 1) (by omega) hk' hi hid
  subst hkk
  obtain ⟨d, hd, hdid⟩ := hreal i hi hre
  rw [hdid] at hid
  have := cast_inj40 (by omega) (by omega) hid
  omega

end Soundness.V4.Private
