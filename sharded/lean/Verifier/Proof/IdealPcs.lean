import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Defs
import Verifier.Proof.Basic

/-!
# The ideal-PCS interactive model

An intermediate model of the proof, not on the audit surface (the v4 proof reuses its
vocabulary).

`verify` (`Verifier/Exec/Verify.lean`) is, against Poseidon2, a deterministic function of the
formula and the certificate.  It does two things that only cryptography makes sound: it derives the
challenges `α_L, β_L, α, ζ` by hashing the transcript (Fiat–Shamir), and it checks the
claimed polynomial openings with FRI over Merkle commitments (`Run.pcsOK`).  This model
replaces exactly these two steps by their
ideal versions and keeps every other line of `verify` as it is (`Run.checks`):

* **Interaction.**  The challenges are uniform and independent, and each is drawn after the
  prover has committed to everything the transcript absorbs before it.  A `Prover` is
  therefore a strategy: its first-round commitments are fixed, its LogUp polynomials and
  terminals are functions of `(α_L, β_L)`, its quotient chunks of `(α_L, β_L, α)`, and the
  certificate it finally sends may depend on all four challenges.
* **Ideal PCS** (`IdealPcs`, in place of `pcsOK`).  The prover commits to polynomials of
  degree at most the trace height (`LowDegree` — what FRI establishes), every value the certificate
  claims for a committed polynomial is that polynomial's value (`Opens`), and the
  preprocessed polynomials — whose commitment the verifier computes itself from the formula
  — interpolate the public skeleton (`PreHonest`).

`Prover.acceptProb` is the probability, over uniform challenges, that this ideal verifier
accepts.  That FRI, Merkle commitments over Poseidon2 and the Fiat–Shamir transform
realize the ideal model (the BCS compiler, in the random-oracle model) is *not* proved
here.
-/

namespace Verifier

open Polynomial Soundness.Model

instance : Fintype K := Fintype.ofEquiv (Fp × Fp) (QuadraticAlgebra.equivProd 7 0).symm

/-! ## Committed polynomials -/

/-- The polynomials a prover commits to: `main i c`, `pre i c` for column `c` of instance
`i`; `perm i k` for base coordinate `k` of the permutation trace (`2c` and `2c + 1` are the
two coordinates of extension column `c`); `quot i c k` for coordinate `k` of quotient
chunk `c`. -/
structure Oracles where
  main : ℕ → ℕ → Fp[X]
  pre : ℕ → ℕ → Fp[X]
  perm : ℕ → ℕ → Fp[X]
  quot : ℕ → ℕ → ℕ → Fp[X]

/-- The challenges, in the challenge field. -/
structure ChallengesK where
  alphaL : K
  betaL : K
  alpha : K
  zeta : K

/-- The public shape fixed before any challenge: log-heights and public values. -/
structure Shape where
  db : ℕ → ℕ
  pub : ℕ → List Fp

/-- The generator of the trace subgroup of instance `i`. -/
def ωF (db : ℕ) : Fp := (twoAdicGen db).toF

/-- A base polynomial seen over `K`. -/
noncomputable def liftK (p : Fp[X]) : K[X] := p.map ι

/-! ## What a run claims -/

namespace Run

/-- Log-heights and public values. -/
def shape (r : Run) : Shape :=
  ⟨fun i => r.cert.proof.degreeBits[i]!, pubsF r.pub.idStart r.pub.idEnd⟩

/-- The LogUp terminals, in `K`. -/
def terminalsK (r : Run) (i : ℕ) : K := ((r.cert.proof.lookupTerminals[i]!).getD EF.zero).toK

/-- The challenges, in `K`. -/
def challengesK (r : Run) : ChallengesK :=
  ⟨r.ch.alphaL.toK, r.ch.betaL.toK, r.ch.alpha.toK, r.ch.zeta.toK⟩

/-- The opened values of instance `i`. -/
def inst (r : Run) (i : ℕ) : InstanceOpenings := r.cert.proof.instances[i]!

end Run

/-! ## The ideal PCS -/

/-- Every committed polynomial of instance `i` has degree at most its trace height
`2^{db i}`.  This is what FRI establishes: it tests the DEEP quotient
`q = (v − f)/(z − X)` at degree `< 2^{db i}`, so the column `f = v − (z − X)·q` has degree
`≤ 2^{db i}` (one more than the trace polynomials of an honest prover).  Indices beyond an
AIR's widths are never read; bounding them too is without loss of generality. -/
structure LowDegree (db : ℕ → ℕ) (O : Oracles) : Prop where
  main : ∀ i < 5, ∀ c, (O.main i c).natDegree ≤ 2 ^ db i
  pre : ∀ i < 5, ∀ c, (O.pre i c).natDegree ≤ 2 ^ db i
  perm : ∀ i < 5, ∀ k, (O.perm i k).natDegree ≤ 2 ^ db i
  quot : ∀ i < 5, ∀ c k, (O.quot i c k).natDegree ≤ 2 ^ db i

/-- Every claimed evaluation is the value of the committed polynomial at the opening point
(`ζ` for local values, `ω·ζ` for next-row values). -/
structure Opens (r : Run) (O : Oracles) : Prop where
  main : ∀ i < 5, ∀ c < (airs.getD i default).mainWidth,
    ((r.inst i).base.traceLocal.getD c EF.zero).toK =
      (liftK (O.main i c)).eval r.challengesK.zeta ∧
    (((r.inst i).base.traceNext.getD #[]).getD c EF.zero).toK =
      (liftK (O.main i c)).eval (ι (ωF (r.shape.db i)) * r.challengesK.zeta)
  pre : ∀ i < 5, ∀ c < (airs.getD i default).preWidth,
    ((((r.inst i).base.preprocessedLocal.getD #[]).getD c EF.zero).toK =
      (liftK (O.pre i c)).eval r.challengesK.zeta) ∧
    ((((r.inst i).base.preprocessedNext.getD #[]).getD c EF.zero).toK =
      (liftK (O.pre i c)).eval (ι (ωF (r.shape.db i)) * r.challengesK.zeta))
  perm : ∀ i < 5, ∀ k < permWidth (airs.getD i default),
    ((r.inst i).permutationLocal.getD k EF.zero).toK =
      (liftK (O.perm i k)).eval r.challengesK.zeta ∧
    ((r.inst i).permutationNext.getD k EF.zero).toK =
      (liftK (O.perm i k)).eval (ι (ωF (r.shape.db i)) * r.challengesK.zeta)
  quot : ∀ i < 5, ∀ c < numChunks (airs.getD i default), ∀ k < 2,
    (((r.inst i).base.quotientChunks.getD c #[]).getD k EF.zero).toK =
      (liftK (O.quot i c k)).eval r.challengesK.zeta

/-- The preprocessed polynomials interpolate the public skeletons — the input clauses and
the range `0, …, 2^16 − 1` — on the trace subgroup. -/
structure PreHonest (r : Run) (O : Oracles) : Prop where
  input : ∀ j < 2 ^ r.shape.db 0, ∀ c < 6,
    (O.pre 0 c).eval (ωF (r.shape.db 0) ^ j) = inputTableF r.pub.cnf j c
  rng : ∀ j : ℕ, j < 2 ^ 16 → (O.pre 4 0).eval (ωF (r.shape.db 4) ^ j) = (j : Fp)

/-- **The ideal PCS check**, in place of `Run.pcsOK`. -/
structure IdealPcs (r : Run) (O : Oracles) : Prop where
  lowDegree : LowDegree r.shape.db O
  opens : Opens r O
  pre : PreHonest r O

/-! ## Provers and the acceptance probability -/

/-- A prover, committing round by round in the order of the transcript (`transcript`):

1. before `(α_L, β_L)`: the log-heights, `id_end` (absorbed as a public value) and the main
   and preprocessed polynomials;
2. before `α`: the LogUp polynomials and terminals, as functions of `(α_L, β_L)`;
3. before `ζ`: the quotient chunks, as functions of `(α_L, β_L, α)`;
4. finally the certificate, as a function of all four challenges. -/
structure Prover where
  degreeBits : Array ℕ
  idEnd : ℕ
  main : ℕ → ℕ → Fp[X]
  pre : ℕ → ℕ → Fp[X]
  perm : K → K → ℕ → ℕ → Fp[X]
  terminal : K → K → ℕ → K
  quot : K → K → K → ℕ → ℕ → ℕ → Fp[X]
  cert : K → K → K → K → Certificate

/-- The polynomials the prover has committed to under challenges `(α_L, β_L, α)`. -/
def Prover.oracles (P : Prover) (aL bL a : K) : Oracles :=
  ⟨P.main, P.pre, P.perm aL bL, P.quot aL bL a⟩

/-- An element of `K` as a pair of canonical words. -/
def EF.ofK (x : K) : EF := ⟨FE.ofNat x.re.val, FE.ofNat x.im.val⟩

/-- The run of the verifier on the prover's certificate, with challenges `x`. -/
def Prover.run (P : Prover) (cnf : Cnf) (x : K × K × K × K) : Run :=
  let c := P.cert x.1 x.2.1 x.2.2.1 x.2.2.2
  ⟨Publics.ofCnf cnf c.idEnd, c, default,
    ⟨EF.ofK x.1, EF.ofK x.2.1, EF.ofK x.2.2.1, EF.ofK x.2.2.2⟩⟩

/-- **The ideal verifier accepts** the prover on challenges `x = (α_L, β_L, α, ζ)`: the
formula parses; the certificate carries what the prover committed to before each challenge;
the ideal PCS check holds for the committed polynomials; and every other check of `verify`
passes (`Run.checks`). -/
def Prover.Accepts (P : Prover) (cnfText : String) (x : K × K × K × K) : Prop :=
  ∃ cnf, parseDimacs cnfText = some cnf ∧
    (P.run cnf x).cert.proof.degreeBits = P.degreeBits ∧
    (P.run cnf x).cert.idEnd = P.idEnd ∧
    (∀ i < 5, (P.run cnf x).terminalsK i = P.terminal x.1 x.2.1 i) ∧
    IdealPcs (P.run cnf x) (P.oracles x.1 x.2.1 x.2.2.1) ∧
    (P.run cnf x).checks = true

open Classical in
/-- The probability, over uniform challenges in `K⁴`, that the ideal verifier accepts. -/
noncomputable def Prover.acceptProb (P : Prover) (cnfText : String) : ℚ :=
  ((Finset.univ.filter (P.Accepts cnfText)).card : ℚ) / Fintype.card (K × K × K × K)

end Verifier
