import Verifier.V4.Proof.Pcs.ExecFacts
import Verifier.V4.Proof.Pcs.Ideal

/-!
# The PCS bridge for one shard of the sharded v4 verifier

This file is the interface of `Verifier/V4/Proof/Pcs/` for the IPM assembly
(`Verifier/V4/Proof/Ipm/`).  It is the PCS bridge for one v4 batch (shard) — cubic
challenge field `K3`, 6-element digests, commit-phase leaves of `3·2^la` base coordinates,
query proof of work 22 bits, `commitPowBits = 0` — with the ideal-PCS objects of
`Verifier/V4/Proof/Model.lean` (`Oracles`, `LowDegree`, `Opens`, `PreHonest`).  Everything
holds for an **arbitrary** function `f : S12 → S12` (`Prog.eval f`), so it can be instantiated
with `liftPerm12 π`.

## Inputs the IPM assembly supplies (per shard `sh`, with `ζ` the shard transcript's `ζ`)

* **The committed contents** `C : Committed` (`Pcs/Objects.lean`), as field elements:
  - `C.input a b j : List Fp` — row `j`, **at the matrix's own LDE log-height** `lh`, of matrix
    `b` of input commitment `a` (`openingClaims sh ζ` order: `0` main — one matrix per instance;
    `1` quotient chunks — one matrix per chunk, instances in order; `2` preprocessed — one
    matrix per instance with preprocessed columns: `[input, range]` in shard `0`, `[range]`
    elsewhere; `3` permutation — one per instance).  From a leaf-indexed extraction at the
    commitment's max height `maxLh`: `C.input a b j := (rows at leaf j·2^{maxLh − lh}).getD b []`.
  - `C.fri r j : List Fp` — leaf `j` of commit-phase commitment `r`: the base-flattened row of
    `2^{la_r}` extension elements, **three coordinates each** (`c0` first), extracted with the
    shape `[(3·2^{la_r}, 2^{height (r+1)})]`.
* **Agreement** `C.Agrees f W claims proof` (`Pcs/Objects.lean`): every passing Merkle check
  (input commitments with `dimsOf`; commit-phase commitments with width `3·2^{la r}` and height
  `2^{heightOf proof (r+1)}`) whose calls all lie in `W` opens the rows of `C`.  Use
  `W := pcsLog f c claims proof` (the calls of the PCS check).
* **Honest preprocessing** (direction 2 only): in shard `0`, `C.input 2 0 m =
  rowF ((ldeMatrix (inputPreprocessed cnf) 4 (inputDb cnf)).getD m #[])` for
  `m < 2^{inputDb cnf + 1}`; in every shard, `C.input 2 (if withInput then 1 else 0) m =
  rowF ((ldeMatrix rngPreprocessed 1 rangeBits).getD m #[])` for `m < 2^(rangeBits+1) = 2^21` (the verifier recomputes
  `preRootWithInput` / `preRootRngOnly` from exactly these matrices).

## The challenges, as functions of the run (`Pcs/Objects.lean`)

From challenger state `c` (the shard transcript's state after `ζ`),
`pcsChallenges f c claims proof`: `alpha` (`alphaRun`: observe every claimed value, then
`sampleEF`), `betas` (`betaRun`/`betaLoop`: per round observe the commitment and `sampleEF`;
`pcsVerify`'s `checkWitness commitPowBits` between the two makes no call and accepts —
`commitLoop_eval'` in `Pcs/Exec.lean`), and `idxs` (`sampleIdxs` after `queryStart`: observe the
final polynomial and the arities, `checkWitness queryPowBits` with `queryPowBits = 22`).  The
arities are absorbed only after all `β`s, hence `betaBadSet` is a union over shapes.

## Direction 1: Exec ⟹ math (`pcs_exec_v4`, `Pcs/ExecFacts.lean`)

`ExecFactsV4`: the `Fri.Pcs` of the run (`pcsOf`, at `K3`, shift `ι3 7`, generators `omegaK3`) is
`Consistent`, every sampled index is in `passIdx omegaK3`, `L ≤ 32`, `L = maxHeight claims`,
arities in `{1,2,3}`, `g r = readG (C.fri r) (height r) (la r)`, the terms of height `h` are
`Σ_{i<k, db_i+1=h} friTerms3 (airs i)`, and **budgets**: the batching bad set and every
folding bad set have `card · 2^140 ≤ |K3|`, within the `2^-134` guard of `Ipm/Bad.lean`
(`|K3| = p³ ≥ 2^191`; the bounds behind them are
`Σ_h 2·m_h·2^h ≤ 2·360·2^33` and `12·2^L ≤ 12·2^32`, `Fri/Budget.lean`); `beta_good`.
`pcs_sound_v4` packages `sound_K3` (`Fri/Field.lean`).

## Direction 2: math ⟹ ideal PCS (`pcs_ideal_v4`)

From `Close P` (the second disjunct of `Pcs.sound`): `idealOracles` with
`LowDegree sh.numInst sh.db`, `Opens sh ζ`, and (with honest preprocessing) `PreHonest cnf sh`.

## Caveats

* No auto-generated matcher of `V4/Exec/Fri.lean` is named.  `OI.openInput_eq`,
  `VQ.verifyQuery_eq`, `pcsVerify_eq` restate the verifier's loop bodies with the
  repository's own helpers (`OI.brk`, `OI.fetchEntry`, source-level `match`) and are closed by
  `rfl` (a definitional check of the restated bodies — structural, no computation on field
  elements); the commit-phase loop of `pcsVerify` is matched by unification
  (`commitLoop_eval'`).  If `V4/Exec/Fri.lean` changes, re-copy the loop bodies.
* The extra check of `openInput` (a reduced opening at height `logBlowup` must vanish) is not
  needed by the FRI model of `Proof/Fri`.
-/

namespace Verifier.V4.Pcs

open Verifier.Fri Verifier.V4.Fri Finset Soundness.Model

/-- **Direction 2: math ⟹ ideal PCS, one shard.**  For a shard passing `shapeOK`: if the `Pcs`
of its PCS check (any `f`, `c`) is `Close`, the committed polynomials `idealOracles` have degree
`≤ 2^db`, open to the claimed values, and — when the preprocessed commitment holds the honest
LDEs — interpolate the public skeletons. -/
theorem pcs_ideal_v4 {cnf : Cnf} {sh : Shard} {zeta : EF3}
    (hS : shapeOK cnf sh.spec sh.proof = true) (f : S12 → S12) (c : Challenger) (C : Committed)
    (h32 : maxHeight (openingClaims sh zeta) ≤ 32)
    (hclose : Close (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C)) :
    LowDegree sh.numInst sh.db
        (idealOracles sh zeta C (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C)) ∧
      Opens sh zeta
        (idealOracles sh zeta C (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C)) ∧
      ((sh.spec.withInput = true → ∀ m < 2 ^ (inputDb cnf + 1), C.input 2 0 m =
          rowF ((ldeMatrix (inputPreprocessed cnf) 4 (inputDb cnf)).getD m #[])) →
        (∀ m < 2 ^ (rangeBits + 1), C.input 2 (if sh.spec.withInput then 1 else 0) m =
          rowF ((ldeMatrix rngPreprocessed 1 rangeBits).getD m #[])) →
        PreHonest cnf sh
          (idealOracles sh zeta C (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C))) := by
  obtain ⟨h1, h2⟩ := ideal_of_close_v4 hS C _ rfl rfl rfl h32 hclose
  exact ⟨h1, h2, fun hin hrng => preHonest_of_close_v4 hS C _ rfl rfl rfl h32 hclose hin hrng⟩

end Verifier.V4.Pcs
