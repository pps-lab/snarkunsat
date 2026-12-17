# Lean: verified verifier and soundness proof

A Lean 4 verifier for the sharded `starkunsat` certificates (`starkunsat-verify-v4`), with a
kernel-checked proof that it accepts only unsatisfiable formulas, up to a `T / 2^128` error in
the ideal permutation model.

```bash
lake exe cache get && lake build      # Lean v4.35.0, Mathlib v4.35.0
```

## The audit surface

To trust soundness, an auditor reads the theorem **statements** and the definitions that give
them their meaning. Nothing else needs to be read.

| Read | Why |
|---|---|
| `Verifier/V4/Spec/Main.lean`, `ZkMain.lean` | the headline theorems |
| `Verifier/Spec/Ideal.lean`, `Verifier/V4/Spec/Ideal.lean` | the ideal permutation model: what "probability" and "`T` calls" mean (`OracleComp`, `run`, `Bounded`, `oraclePerm12`, `St12 = Fp¹²`) |
| `parseDimacs` (`Verifier/Exec/Verify.lean`), `cnfOf` (`Verifier/Spec/Formula.lean`) | which formula the conclusion is about |
| `Verifier/V4/Exec/ZkOpening.lean` (for `--zk`) | which formula an opening decodes to (`decodeSkeleton`) |
| `VerifierV4Main.lean` (`main`, about 65 lines) | that in the two verification modes (`<commit> <certificate>` and `--zk`) the binary exits `0` only when the function the theorem names returned `true` |

**The verifier itself does not need to be read.** The theorems are about the exact functions
the binary runs (`setup`, `verifyWithCommitment`, `zkVerify`), so soundness holds whatever
those functions compute. Reading them only matters for *completeness*, that honest
certificates from the Rust prover are accepted. That is not proved; the crosscheck scripts in
`scripts/` test it.

Exit codes: `0` in a verification mode means accepted, `1` rejected, `2` a usage or file-format
error. `--setup` and the `--commits` diagnostic also exit `0` on their own success; neither is
a verdict about a certificate.

The statements cannot quietly depend on anything else. `#specClosureV4`
(`Verifier/V4/Meta/`) runs on every headline theorem and fails the build if a statement
unfolds to a project definition outside `Verifier/Spec/`, `Verifier/Exec/`, their `V4/`
counterparts, or `Soundness/Model/`. Proofs (`Verifier/Proof/`, `Verifier/V4/Proof/`,
`Soundness/`) are checked by the kernel.

The axioms are `propext`, `Classical.choice` and `Quot.sound` only (`#print axioms` runs during
the build).

## Adaptive soundness

`Verifier.V4.soundness_sharded_adaptive` (`Verifier/V4/Spec/Main.lean`):

```lean
theorem soundness_sharded_adaptive (A : OracleComp St12 (String × ByteArray)) (T : ℕ)
    (hT : (A >>= fun p => setup oraclePerm12 p.1 >>= fun com =>
      verifyWithCommitment oraclePerm12 com p.2).Bounded T) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm St12))
        {π | (∀ cnf, parseDimacs (A.run π).1 = some cnf → ¬ Std.Sat.CNF.Unsat (cnfOf cnf)) ∧
          (A >>= fun p => setup oraclePerm12 p.1 >>= fun com =>
            verifyWithCommitment oraclePerm12 com p.2).run π = true} ≤ T / 2 ^ 128
```

In words:
- `A` is any prover. It queries a permutation `π` of `Fp¹²` and its inverse, adaptively, then
  outputs a formula (DIMACS text) and a certificate.
- The experiment runs `A`, then the setup on `A`'s formula (giving the commitment `com`), then
  the verifier on `A`'s certificate against `com`.
- `hT`: the whole experiment makes at most `T` permutation calls on every path, including the
  setup's and the verifier's.
- Conclusion: over a uniformly random `π`, the probability that `A`'s formula is not
  unsatisfiable and the verifier accepts is at most `T / 2^128`.

Scope:
- **The commitment must come from the setup.** The verifier must run `--setup` on the formula
  itself; a commitment supplied by the prover is not covered.
- **Poseidon2 is modelled as a random permutation.** That is an assumption, not a theorem.

The zero-knowledge analogue is `soundness_sharded_zk_adaptive` (`Verifier/V4/Spec/ZkMain.lean`).
There the prover outputs an opening of the formula commitment instead of a formula, and the
conclusion is about the formula the opening decodes to. Hiding is not covered.
