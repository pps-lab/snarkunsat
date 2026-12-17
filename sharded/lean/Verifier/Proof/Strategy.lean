import Verifier.Proof.Iop

/-!
# Bad challenges are rare

The deterministic core of the soundness proof assumes that the challenges of the run are *good*
(`Verifier.Good`).  `Verifier/Proof/Counting.lean` bounds, **round by round**, the
challenges that are not good, for arbitrary data committed before the round:

* LogUp, `(α_L, β_L)`, `6 · #occurrences` bad pairs per `|K|`: for each `β` outside the
  `≤ 4(N−1)` roots of the differences of bus-tuple fingerprints, a denominator vanishes for
  `≤ N` values of `α_L` and the cleared LogUp sum, a nonzero polynomial of degree `< N` in
  `α_L`, for `≤ N − 1` more;
* α-batching, `Σᵢ #constraintsᵢ` bad `α`: unless every constraint value of table `i`
  vanishes on every row, a bad `α` is a root of the α-fold of one fixed row, a nonzero
  polynomial of degree `< #constraintsᵢ`;
* DEEP / out-of-domain, `Σᵢ 4 · 2^{dbᵢ}` bad `ζ`: `idPoly` has degree `≤ 4 · 2^{db}` when
  every committed polynomial has degree `≤ 2^{db}` (which FRI establishes).

This file defines the round-by-round prover of the IOP (`Strategy`) for the ideal-PCS
model: for any such prover with low-degree commitments, the challenge tuples
`(α_L, β_L, α, ζ) ∈ K⁴` that are *not* good form a set of size at most
`errorBound · |K|³`, the sum of the three rounds' counts (`Verifier.card_bad_le_proof`).
-/

namespace Verifier

open Polynomial Soundness.Model

/-- A prover for the IOP: each round may depend on the challenges drawn before it. -/
structure Strategy where
  main : ℕ → ℕ → Fp[X]
  pre : ℕ → ℕ → Fp[X]
  perm : K → K → ℕ → ℕ → Fp[X]
  terminal : K → K → ℕ → K
  quot : K → K → K → ℕ → ℕ → ℕ → Fp[X]

/-- The oracles a strategy commits to under given challenges. -/
def Strategy.oracles (P : Strategy) (aL bL a : K) : Oracles :=
  ⟨P.main, P.pre, P.perm aL bL, P.quot aL bL a⟩

/-- The degree bounds the PCS (FRI) enforces: `≤ 2^{db}`, as in `Verifier.LowDegree`. -/
structure Strategy.LowDegree (P : Strategy) (S : Shape) : Prop where
  main : ∀ i < 5, ∀ c, (P.main i c).natDegree ≤ 2 ^ S.db i
  pre : ∀ i < 5, ∀ c, (P.pre i c).natDegree ≤ 2 ^ S.db i
  perm : ∀ aL bL, ∀ i < 5, ∀ k, (P.perm aL bL i k).natDegree ≤ 2 ^ S.db i
  quot : ∀ aL bL a, ∀ i < 5, ∀ c k, (P.quot aL bL a i c k).natDegree ≤ 2 ^ S.db i

/-- The challenge tuple `(α_L, β_L, α, ζ)` is bad for the strategy. -/
def Strategy.Bad (P : Strategy) (S : Shape) (idStart idEnd : ℕ) (x : K × K × K × K) : Prop :=
  ¬ Good (P.oracles x.1 x.2.1 x.2.2.1) S (P.terminal x.1 x.2.1)
    ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ idStart idEnd

/-- The soundness error numerator, for `numOccs` lookup occurrences: the sum of the three
rounds' counts. -/
def errorBound (S : Shape) (numOccs : ℕ) : ℕ :=
  6 * numOccs +
  ∑ i ∈ Finset.range 5, (airs.getD i default).constraints.length +
  ∑ i ∈ Finset.range 5, 4 * 2 ^ S.db i

end Verifier
