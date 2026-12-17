import Soundness.Model.ProblemSetting
import Soundness.V4.Model.Valid
import Soundness.V4.Model.ReadOff
import Soundness.V4.Meta.ModelClosure
import Soundness.V4.Analysis.TheoremProof

/-!
# Soundness of the sharded v4 constraint system

The v4 headline, for a refutation proved as several shards (spec v4.1 §9): if the shards'
traces form a `ValidShardedTrace` for the formula `Φ` — every shard satisfies the v4 AIRs
with the publics the verifier derives, and the three buses balance in `F` across all shards
under the cross-shard multiplicity bound — then the certificate read off the concatenated
shards is a valid LRUP refutation (`Soundness.Model.LRUPValid`),
and `Φ` is unsatisfiable.

The statement is an **unconditional implication** over the traces; no probability
appears in it.  The LogUp and FRI errors belong to the separate end-to-end statement that an
accepting verifier yields a `ValidShardedTrace`.
-/

namespace Soundness.V4.Model

open Soundness.Model (Formula LRUPValid Unsat)

/-- **Soundness of the sharded v4 constraint system.**  For every sharded trace valid for
`Φ` (`n = |Φ|` clauses, terminal line `n + L`): the certificate read off the concatenation
of its shards is a correct LRUP refutation, and `Φ` is unsatisfiable. -/
theorem main_theorem_sharded {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}
    (hvalid : ValidShardedTrace m n L Φ tr) :
    LRUPValid m n L (readOff Φ tr) ∧ Unsat m Φ :=
  Soundness.V4.Analysis.main_theorem_sharded_proof hvalid

#v4ModelClosure readOff

#v4ModelClosureOfType main_theorem_sharded

#print axioms main_theorem_sharded

end Soundness.V4.Model
