/-
# Verifier

A formally verified verifier for the sharded `starkunsat` STARK certificates (spec v4.1,
non-ZK and ZK), run by the `starkunsat-verify-v4` binary (`VerifierV4Main.lean`).

* `Verifier/V4/Spec/` — **read this**: the headline theorems (`Main.lean`; the ZK mode's in
  `ZkMain.lean`) and every definition they mention outside `Exec/`.  No tactic proofs.
* `Verifier/V4/Exec/` — the verifier program; the theorems are about exactly this code.
* `Verifier/V4/Proof/`, `Verifier/V4/Meta/` — kernel-checked proofs and the `#specClosureV4`
  check that the statements stay on the surface.
* `Verifier/Spec/`, `Verifier/Exec/`, `Verifier/Proof/` — shared definitions, primitives and
  proofs (field, formula, ideal permutation model, FRI, hashing) that `V4/` builds on.
-/

import Verifier.V4.Spec.Main
import Verifier.V4.Spec.ZkMain
