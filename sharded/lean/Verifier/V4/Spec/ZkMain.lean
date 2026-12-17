import Verifier.V4.Spec.Ideal
import Verifier.V4.Exec.ZkOpening
import Verifier.V4.Meta.SpecClosure
import Verifier.V4.Proof.Zk.Adaptive
import Verifier.V4.Proof.Zk.CommitmentFile

/-!
# The headline theorems of the sharded ZK verifier (private formula)

A default target (imported by `Verifier.lean`).  Everything the statements mention is defined in
`Verifier/Spec/`, `Verifier/Exec/`, `Verifier/V4/Spec/` or `Verifier/V4/Exec/` — checked below
by `#specClosureV4`; the proofs are references into `Verifier/V4/Proof/Zk/`.

## The protocol

In ZK mode the formula is private.  The statement is `com_F`, the root
of the prover's **hiding** commitment to T_input's skeleton, with T_input's log height: the
`.fcom` file.  The binary `starkunsat-verify-v4 --zk <fcom> <cert>` runs
`zkVerify Poseidon2W12.permute fcom cert` (`V4/Exec/ZkVerify.lean`); the verifier never sees the
formula.

## What the theorems cover

The soundness theorems are stated for a prover that **exhibits an opening** of `com_F`
(`ZkOpening`, `V4/Exec/ZkOpening.lean`): T_input's log height, the committed matrix as the
hiding PCS commits it (skeleton rows interleaved with random rows, four random codeword
columns), and the Merkle salts.  The experiment recomputes the root from the opening
(`zkCommit`, every permutation call answered by the oracle and counted, as `setup` is for the
non-ZK theorems), runs the real verifier `zkVerify oraclePerm12` on the encoded statement
`encodeFormulaCommitment ⟨lh, root⟩` and the certificate, and reads the formula off the
opening (`decodeSkeleton`: the clause list of a canonical skeleton).
Every opening is quantified over (any random rows, codewords, salts): nothing about the
prover's randomness (ChaCha20, the `.fopen` seed) is modelled.  The model is the ideal
permutation model of `soundness_sharded` (`Spec/Ideal.lean`, `V4/Spec/Ideal.lean`).

* `soundness_sharded_zk_adaptive`: for every prover `A` outputting an opening and a
  certificate after querying the permutation and its inverse, and every `T` bounding the
  experiment's permutation calls (the prover's, the root's, the verifier's), the probability
  that the opening does not open to an unsatisfiable formula and the verifier accepts is at
  most `T / 2^128`.  An opening that is not canonical (`decodeSkeleton = none`) counts as not
  opening to an unsatisfiable formula.
* `soundness_sharded_zk`: the same for a fixed opening chosen before the permutation; proved
  from the adaptive theorem.
* `fcomFile_roundtrip`: the `.fcom` bytes decode to the statement, so the verifier reads the
  statement the theorems are about.

Consequence: a party holding an opening of `com_F` to a formula, for a certificate the verifier
accepted, learns that this formula is unsatisfiable (except with probability `T / 2^128`).

## What they do not cover

* **Hiding** (zero knowledge) is not covered: nothing here says the certificate or `com_F`
  reveals nothing about the formula.
* The opening is a proof device.  The protocol and the real prover reveal nothing of it, and
  the verifier does not check one: the theorem says what *any* opening of the accepted `com_F`
  that anyone may hold opens to; it does not say which formula the prover had in mind beyond
  that (binding is the Merkle commitment's, in the model).
* A Lean `--check-formula` (recomputing `com_F` from a CNF and the `.fopen` seed) does not
  exist; Rust's `check_formula` is outside the theorem.
* That Poseidon2 behaves like a random permutation is the model's assumption.
-/

namespace Verifier.V4

open Soundness.Model

/-- **Adaptive soundness of the sharded ZK verifier**, private formula, in the ideal permutation
model: the prover chooses the opening of `com_F`.

Let `A` be any prover (`OracleComp St12 (ZkOpening × ByteArray)`): an arbitrary deterministic
algorithm that queries a permutation `π` of `St12 = Fp¹²` and its inverse, adaptively, and
outputs an opening `p.1` of the formula commitment and a certificate `p.2`.  The experiment
runs `A`, recomputes the root `zkCommit oraclePerm12 p.1` from the opening, and runs the real
ZK verifier on the statement `encodeFormulaCommitment ⟨p.1.logHeight, root⟩` and the
certificate, every permutation call answered by `π`; `hT` says it makes at most `T` calls on
every path.

Then, for `π` uniform over all permutations of `St12`, the probability that the opening does not
decode to an unsatisfiable formula (`decodeSkeleton`; a non-canonical skeleton decodes to
none) and the verifier accepts is at most `T / 2^128`, for every `T`. -/
theorem soundness_sharded_zk_adaptive (A : OracleComp St12 (ZkOpening × ByteArray)) (T : ℕ)
    (hT : (A >>= fun p => zkCommit oraclePerm12 p.1 >>= fun root =>
      zkVerify oraclePerm12 (encodeFormulaCommitment ⟨p.1.logHeight, root⟩) p.2).Bounded T) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm St12))
        {π | (∀ cnf, decodeSkeleton (A.run π).1 = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf)) ∧
          (A >>= fun p => zkCommit oraclePerm12 p.1 >>= fun root =>
            zkVerify oraclePerm12 (encodeFormulaCommitment ⟨p.1.logHeight, root⟩) p.2).run π =
              true} ≤ T / 2 ^ 128 :=
  uniform_le_of_probPerm_le _ T 128 (Zk.soundness_zk_adaptive_ipm A T hT)

/-- **Soundness of the sharded ZK verifier** for a fixed opening, private formula, in the ideal
permutation model.

Let `o` be an opening that does not decode to an unsatisfiable formula.  Let `A` be any prover
(`OracleComp St12 ByteArray`) that queries `π` and its inverse and outputs a certificate.  The
experiment recomputes the root `zkCommit oraclePerm12 o`, runs `A`, then the real ZK verifier on
the statement `encodeFormulaCommitment ⟨o.logHeight, root⟩` and `A`'s certificate; `hT` bounds
all its permutation calls by `T`.  Then the verifier accepts with probability at most
`T / 2^128`.  Proved from `soundness_sharded_zk_adaptive`. -/
theorem soundness_sharded_zk (o : ZkOpening)
    (hsat : ∀ cnf, decodeSkeleton o = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf))
    (A : OracleComp St12 ByteArray) (T : ℕ)
    (hT : (zkCommit oraclePerm12 o >>= fun root =>
      A >>= zkVerify oraclePerm12 (encodeFormulaCommitment ⟨o.logHeight, root⟩)).Bounded T) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm St12))
        {π | (zkCommit oraclePerm12 o >>= fun root =>
          A >>= zkVerify oraclePerm12 (encodeFormulaCommitment ⟨o.logHeight, root⟩)).run π =
            true} ≤ T / 2 ^ 128 :=
  uniform_le_of_probPerm_le _ T 128 (Zk.soundness_zk_of_adaptive o hsat A T hT)

/-- **The `.fcom` file is the statement**: `decodeFormulaCommitment` of the bytes
`encodeFormulaCommitment f` is `f`, for every statement whose log height is in `[10, 30]`
(`ZK_MIN_HEIGHT = 2^10`, `MAX_INPUT_LOG_HEIGHT = 30`) and whose root words are canonical. -/
theorem fcomFile_roundtrip (f : ZkFormulaCommitment) (hlo : zkMinLogHeight ≤ f.logHeight)
    (hhi : f.logHeight ≤ zkMaxLogHeight) (hroot : ∀ w ∈ f.root.words, w < P) :
    decodeFormulaCommitment (encodeFormulaCommitment f) = some f :=
  Zk.decodeFormulaCommitment_encode f hlo hhi hroot

#specClosureV4 soundness_sharded_zk_adaptive
#specClosureV4 soundness_sharded_zk
#specClosureV4 fcomFile_roundtrip

#print axioms soundness_sharded_zk_adaptive
#print axioms soundness_sharded_zk
#print axioms fcomFile_roundtrip

end Verifier.V4
