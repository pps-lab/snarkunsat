import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.Distributions.Uniform
import Verifier.Spec.Fields
import Verifier.Exec.Verify

/-!
# The ideal permutation model

The verifier's only cryptographic primitive is the Poseidon2 permutation of a width-8
Goldilocks state: the Merkle leaf hash (a sponge), the Merkle compression (a truncated
permutation) and the Fiat–Shamir transcript (a duplex sponge) are all built from it, and
`verify perm` (`Exec/Verify.lean`) makes every call through `perm`.  The soundness theorems
(`Verifier/V4/Spec/`, over the width-12 state of `V4/Spec/Ideal.lean`) are stated in the
**ideal permutation model**: the
permutation is drawn uniformly from all permutations of the state space `St = Fp⁸`, and the
prover is an arbitrary algorithm that may evaluate it **and its inverse** — the inverse
matters, because Poseidon2 is efficiently invertible.  The prover is otherwise unbounded;
only its number of permutation calls is counted.

* `OracleComp D α`: a deterministic, adaptive algorithm that queries a permutation of `D`
  (`Query.fwd x` asks for `π x`, `Query.inv y` for `π⁻¹ y`) and returns an `α`.  A
  randomized prover is a mixture of these, so bounding every deterministic one suffices.
* `OracleComp.run π`: its result when the oracle is `π`.
* `OracleComp.Bounded A n`: on every path `A` makes at most `n` queries.
* `oraclePerm s`: the verifier's permutation call on the machine state `s : S8` (eight
  64-bit words), answered by the oracle: a forward query at the field state `s` denotes
  (`S8.toSt`, each word read as `FE.toF`), the answer written back as canonical words
  (`S8.ofSt`).  `verify oraclePerm` is the verifier with every call so answered.

The probability over the permutation is Mathlib's uniform distribution
`Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm St))` (Mathlib v4.35 replaced
`PMF.uniformOfFintype` by it), on the discrete σ-algebra (`permMeasurableSpace`: every set of
permutations is an event, so the measure of a set is its count over `|Perm St|`).
-/

namespace Verifier

/-- The discrete σ-algebra on permutations: every set of permutations is measurable.  (Mathlib's
uniform distribution `Measure.uniformOfFinset` is a measure, so the statements need one.) -/
instance permMeasurableSpace {D : Type} : MeasurableSpace (Equiv.Perm D) := ⊤

/-- The state space of the ideal permutation: a width-8 Goldilocks state. -/
abbrev St : Type := Fin 8 → Fp

/-- A query to a permutation: evaluate it (`fwd`) or its inverse (`inv`). -/
inductive Query (D : Type) where
  | fwd (x : D)
  | inv (y : D)

/-- An oracle algorithm: a tree of queries to a permutation of `D` (and its inverse), each
answer selecting the subtree, with results at the leaves. -/
inductive OracleComp (D : Type) (α : Type) where
  | pure (a : α)
  | query (q : Query D) (k : D → OracleComp D α)

namespace OracleComp

variable {D α β : Type}

/-- Sequencing. -/
def bind : OracleComp D α → (α → OracleComp D β) → OracleComp D β
  | pure a, f => f a
  | query q k, f => query q fun y => bind (k y) f

instance : Monad (OracleComp D) where
  pure := pure
  bind := bind

/-- Evaluate the permutation at `x`. -/
def perm (x : D) : OracleComp D D := query (.fwd x) pure

/-- Evaluate the inverse permutation at `y`. -/
def permInv (y : D) : OracleComp D D := query (.inv y) pure

/-- The oracle's answer to a query. -/
def answer (π : Equiv.Perm D) : Query D → D
  | .fwd x => π x
  | .inv y => π.symm y

/-- The result of the algorithm when the oracle is `π`. -/
def run (π : Equiv.Perm D) : OracleComp D α → α
  | pure a => a
  | query q k => run π (k (answer π q))

/-- On every path, at most `n` queries. -/
def Bounded : OracleComp D α → ℕ → Prop
  | pure _, _ => True
  | query _ _, 0 => False
  | query _ k, n + 1 => ∀ y, Bounded (k y) n

end OracleComp

/-! ## The verifier's calls, answered by the oracle -/

/-- The canonical word of a field element. -/
def FE.ofF (a : Fp) : FE := FE.ofNat a.val

/-- The field state a machine state denotes: each word read as a field element. -/
def S8.toSt (s : S8) : St := fun i => (s.get i.val).toF

/-- A field state written as canonical words. -/
def S8.ofSt (y : St) : S8 :=
  ⟨FE.ofF (y 0), FE.ofF (y 1), FE.ofF (y 2), FE.ofF (y 3), FE.ofF (y 4), FE.ofF (y 5),
    FE.ofF (y 6), FE.ofF (y 7)⟩

/-- A permutation call answered by the oracle: query `π` at the field state `s` denotes and
return the answer as canonical words. -/
def oraclePerm (s : S8) : OracleComp St S8 := do
  let y ← OracleComp.perm s.toSt
  pure (S8.ofSt y)

end Verifier
