import Verifier.V4.Spec.Ideal
import Verifier.V4.Meta.SpecClosure
import Verifier.V4.Proof.Adaptive
import Verifier.V4.Proof.CommitmentFile

/-!
# The headline theorem of the sharded v4 verifier

Everything this statement mentions is defined in `Verifier/Spec/`, `Verifier/Exec/`,
`Verifier/V4/Spec/`, `Verifier/V4/Exec/` (what is claimed, and the verifier program the claim
is about) or `Soundness/Model/` — checked below by `#specClosureV4`.  The proof is a one-line
reference into `Verifier/V4/Proof/`, which the kernel checks.

## `soundness_sharded`

The binary `starkunsat-verify-v4` verifies in two steps (`V4/Exec/FormulaCommitment.lean`):
once per formula, `--setup` runs `setup` (parse and check the formula, commit to its
preprocessed traces) and writes the resulting formula commitment to a file; then, for every
certificate, it runs the sharded verifier `verifyWithCommitment` against that commitment,
never recomputing it.  Both call the permutation through `perm`; the binary passes
`Poseidon2W12.permute`.  With every call answered by a uniformly random permutation of
`St12 = Fp¹²` that every party may evaluate **and invert** (the ideal permutation model,
`Spec/Ideal.lean`, `V4/Spec/Ideal.lean`): for every prover making, together with the setup
and the verifier, at most `T` permutation calls, the probability that the verifier, against
the setup's commitment for a satisfiable (or unparsable) formula, accepts is at most
`T / 2^128`.  FRI is analysed with
proven unique-decoding bounds only.

## `soundness_sharded_adaptive`

The same with the formula chosen by the prover, after it has queried the permutation (an
adaptive choice of statement): the prover outputs a formula and a certificate, the setup runs
on that formula, and the verifier checks the certificate against the setup's commitment.  The
probability that the formula is not unsatisfiable and the verifier accepts is at most
`T / 2^128`.  `soundness_sharded` is proved from it.  The commitment must still be computed by
the verifier from the formula (`--setup`): one supplied by the prover is not covered.

## `commitmentFile_roundtrip`

The commitment file `--setup` writes decodes to the setup's formula commitment, so the
verifier reads the commitment the theorem is about.
-/

namespace Verifier.V4

open Soundness.Model

/-- **Soundness of the sharded v4 verifier**, with a one-time setup, in the ideal permutation
model.

Let `cnfText` be a text that does not parse (`parseDimacs`) to an unsatisfiable formula:
whenever it parses to `cnf`, the core `Std.Sat.CNF` `cnfOf cnf` has a satisfying assignment.
Let `A` be any prover: an arbitrary deterministic algorithm (`OracleComp St12 ByteArray`; a
randomized prover is a mixture of these) that queries a permutation `π` of `St12 = Fp¹²` **and
its inverse**, adaptively, and outputs a certificate.  The experiment runs the setup on the
formula (`setup oraclePerm12 cnfText`, giving `com`), then `A`, then the sharded verifier
against `com` on `A`'s certificate (`verifyWithCommitment oraclePerm12 com`), every permutation
call answered by `π`; it counts all permutation calls, the setup's, the prover's and the
verifier's, and `hT` says it makes at most `T` of them on every path.  (`A` is not handed
`com`: the setup is deterministic, so `A` can compute it, within its own calls.)

Then, for `π` uniform over all permutations of `St12`, the probability that the verifier
accepts is at most `T / 2^128`, for every `T` (the bound is only informative for
`T < 2^128`).  The commitment file the binary reads is covered when it is the setup's output
for the formula: it must be trusted as far as the formula it stands for (it is public and
recomputable; no trusted party is involved).  That Poseidon2 behaves like
a random permutation is the model's assumption, not proved here. -/
theorem soundness_sharded (cnfText : String)
    (hsat : ∀ cnf, parseDimacs cnfText = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf))
    (A : OracleComp St12 ByteArray) (T : ℕ)
    (hT : (setup oraclePerm12 cnfText >>= fun com =>
      A >>= verifyWithCommitment oraclePerm12 com).Bounded T) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm St12))
        {π | (setup oraclePerm12 cnfText >>= fun com =>
          A >>= verifyWithCommitment oraclePerm12 com).run π = true} ≤ T / 2 ^ 128 :=
  uniform_le_of_probPerm_le _ T 128 (Ipm.soundness_commitment_of_adaptive cnfText hsat A T hT)

/-- **Adaptive soundness of the sharded v4 verifier**, with a one-time setup, in the ideal
permutation model: the prover chooses the formula.

Let `A` be any prover (`OracleComp St12 (String × ByteArray)`) that queries a permutation `π`
of `St12` and its inverse, adaptively, and outputs a formula text and a certificate.  The
experiment runs `A`, then the setup on `A`'s formula (`setup oraclePerm12`, giving `com`),
then the sharded verifier against `com` on `A`'s certificate (`verifyWithCommitment
oraclePerm12 com`), every permutation call answered by `π`; `hT` says it makes at most `T`
calls on every path, the setup's and the verifier's included.

Then, for `π` uniform over all permutations of `St12`, the probability that `A`'s formula does
not parse to an unsatisfiable formula and the verifier accepts is at most `T / 2^128`, for
every `T`.  `soundness_sharded` is the case of a prover whose formula is fixed, and is proved
from this theorem (`Ipm.soundness_commitment_of_adaptive`).

The commitment is the setup's output for `A`'s formula: a commitment file supplied by the
prover is not covered.  A verifier that receives a formula with a certificate must run
`--setup` on that formula itself (or check a commitment it was given against it). -/
theorem soundness_sharded_adaptive (A : OracleComp St12 (String × ByteArray)) (T : ℕ)
    (hT : (A >>= fun p => setup oraclePerm12 p.1 >>= fun com =>
      verifyWithCommitment oraclePerm12 com p.2).Bounded T) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm St12))
        {π | (∀ cnf, parseDimacs (A.run π).1 = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf)) ∧
          (A >>= fun p => setup oraclePerm12 p.1 >>= fun com =>
            verifyWithCommitment oraclePerm12 com p.2).run π = true} ≤ T / 2 ^ 128 :=
  uniform_le_of_probPerm_le _ T 128 (Ipm.soundness_adaptive_ipm A T hT)

/-- **The commitment file is the commitment**: `decodeCommitment` of the bytes
`encodeCommitment com` is `com`, for every formula commitment whose two numbers fit in 64 bits
(`--setup` writes no other). -/
theorem commitmentFile_roundtrip (com : FormulaCommitment) (h1 : com.firstDerivedId < 2 ^ 64)
    (h2 : com.inputDb < 2 ^ 64) : decodeCommitment (encodeCommitment com) = some com :=
  decodeCommitment_encodeCommitment com h1 h2

#specClosureV4 soundness_sharded
#specClosureV4 soundness_sharded_adaptive
#specClosureV4 commitmentFile_roundtrip

#print axioms soundness_sharded
#print axioms soundness_sharded_adaptive
#print axioms commitmentFile_roundtrip

end Verifier.V4
