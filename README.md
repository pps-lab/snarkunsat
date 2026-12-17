# snarkunsat

This implementation accompanies the paper: SNARKUNSAT: Verifiable UNSAT at Scale (A. Karthikeyan, K.S. Meel, A. Hithnawi).

- `sharded/`: sharded proving under a memory budget (`lrup/`), its zero-knowledge build (`zk-optimized-lrup/`), and a Lean 4 soundness proof and verifier (`lean/`).
- `recursive/`: recursion that folds the shard proofs into one succinct proof, optionally zero-knowledge (`recursion-zk/lrup-recursion/`).
- `preprocessing/`: scripts that turn a solver's trimmed proof into the prover's input.

The recursive build needs the Plonky3-recursion submodule:

```bash
git submodule update --init recursive/recursion-zk/Plonky3-recursion
```
