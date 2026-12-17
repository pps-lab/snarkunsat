import Mathlib.Algebra.Ring.GeomSum
import Verifier.Proof.IdealPcs

/-!
# The polynomial IOP behind the certificate

A STARK certificate is a compiled polynomial IOP: the prover commits to polynomials
(`Oracles`, `Verifier/Proof/IdealPcs.lean`), the verifier samples challenges, and at the end the
verifier checks one algebraic identity per AIR at a random point `ζ` and one sum.  This file
names the objects of that IOP the proof reasons about:

* `polyAssign` — the AIR variables as polynomials over `K` (columns, their shifts
  `p(ω·X)`, the Lagrange selectors of the trace subgroup, the challenges as constants);
* `numPoly` — the α-folded constraint numerator `N(X) = Σₖ α^{K−1−k} Cₖ(X)`;
* `quotPoly` — the quotient recomposed from its chunks with the vanishing-polynomial
  selectors `zp_c` of the chunk cosets, exactly as the verifier recomposes `quotient(ζ)`;
* `idPoly = N − Z_H · Q` — the identity the verifier tests at `ζ`.

The three *good-challenge* predicates say that the challenges did not hit the finitely many
values at which a false statement passes a test:

* `GoodLogUp` — `(α_L, β_L)` separate the multiset of lookup tuples: no denominator
  vanishes, and the rational LogUp sum vanishes only if every (bus, tuple) is balanced;
* `GoodAlpha` — `α` separates constraints: for each table, if the α-fold of the constraint
  values vanishes on every row then every value does;
* `GoodZeta` — `ζ` is not a root of a nonzero `idPoly`.

Each is also stated round by round, as a predicate on exactly the data the prover has
committed when the challenge of that round is drawn (`LogUpRoundGood`, `AlphaRoundGood`,
`ZetaRoundGood`; `Verifier.good_iff_rounds` identifies their conjunction with `Good`), and
each round fails for a provably small set of challenges (`Verifier.card_bad_logup_round`,
`Verifier.card_bad_alpha_round`, `Verifier.card_bad_zeta_round`,
`Verifier/Proof/Counting.lean`).
-/

namespace Verifier

open Polynomial Soundness.Model

/-! ## Rows and lookup occurrences

`rowAssign` evaluates an AIR's variables on row `j` of a table of height `n` with field
cells (`next` is the row below, cyclically; `isFirst`/`isLast`/`isTrans` are 0/1
indicators).  A lookup *occurrence* is one (bus, tuple, multiplicity) contributed by one
tuple of one packed lookup on one row; `NetZero` says every (bus, tuple) balances in `Fp`.
-/

/-- The value of each AIR variable on row `j` (of `n`) of a table with field cells. -/
def rowAssign (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j : ℕ) : Var → Fp
  | .main false c => main j c
  | .main true c => main ((j + 1) % n) c
  | .pre false c => pre j c
  | .pre true c => pre ((j + 1) % n) c
  | .pub k => pub.getD k 0
  | .isFirst => if j = 0 then 1 else 0
  | .isLast => if j + 1 = n then 1 else 0
  | .isTrans => if j + 1 = n then 0 else 1
  | _ => 0

/-- One lookup occurrence. -/
structure Occ where
  bus : ℕ
  tuple : List Fp
  mult : Fp

/-- The occurrences contributed by row `j` of a table. -/
def rowOccs (a : Air) (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j : ℕ) : List Occ :=
  a.lookups.flatMap fun l => (l.tuples.zip l.mults).map fun (t, mu) =>
    ⟨l.bus, t.map (Expr.eval (rowAssign n main pre pub j)), mu.eval (rowAssign n main pre pub j)⟩

/-- All occurrences of a table. -/
def tableOccs (a : Air) (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) : List Occ :=
  (List.range n).flatMap (rowOccs a n main pre pub)

/-- The net multiplicity of `(b, t)`. -/
def netCount (occs : List Occ) (b : ℕ) (t : List Fp) : Fp :=
  ((occs.filter fun o => decide (o.bus = b ∧ o.tuple = t)).map (·.mult)).sum

/-- LogUp's conclusion: every (bus, tuple) is balanced in `Fp`. -/
def NetZero (occs : List Occ) : Prop := ∀ b t, netCount occs b t = 0

/-- The occurrences of all five tables. -/
def allOccs (db : ℕ → ℕ) (main pre : ℕ → ℕ → ℕ → Fp) (idStart idEnd : ℕ) : List Occ :=
  (List.range 5).flatMap fun i =>
    tableOccs (airs.getD i default) (2 ^ db i) (main i) (pre i) (pubsF idStart idEnd i)

/-! ## The polynomial IOP -/

/-- `p(ω·X)`: the column one row down. -/
noncomputable def shiftK (db : ℕ) (p : K[X]) : K[X] := p.comp (C (ι (ωF db)) * X)

/-- Extension column `c` of the permutation trace. -/
noncomputable def permColK (O : Oracles) (i c : ℕ) : K[X] :=
  liftK (O.perm i (2 * c)) + C ωK * liftK (O.perm i (2 * c + 1))

/-- `Σ_{k<n} r^{n−1−k} X^k`, which is `(Xⁿ − rⁿ)/(X − r)`.  With `r = 1` it is the
first-row selector `Z_H(X)/(X − 1)`; with `r = ω⁻¹` the last-row selector. -/
noncomputable def lagSel (r : K) (n : ℕ) : K[X] :=
  ∑ k ∈ Finset.range n, C (r ^ (n - 1 - k)) * X ^ k

/-- The AIR variables of instance `i`, as polynomials. -/
noncomputable def polyAssign (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK) (i : ℕ) :
    Var → K[X]
  | .main false c => liftK (O.main i c)
  | .main true c => shiftK (S.db i) (liftK (O.main i c))
  | .pre false c => liftK (O.pre i c)
  | .pre true c => shiftK (S.db i) (liftK (O.pre i c))
  | .perm false c => permColK O i c
  | .perm true c => shiftK (S.db i) (permColK O i c)
  | .pub k => C (ι ((S.pub i).getD k 0))
  | .isFirst => lagSel 1 (2 ^ S.db i)
  | .isLast => lagSel (ι (ωF (S.db i))⁻¹) (2 ^ S.db i)
  | .isTrans => X - C (ι (ωF (S.db i))⁻¹)
  | .beta => C ch.betaL
  | .busPrefix b => C (ch.alphaL + ((b + 1 : ℕ) : K) * ch.betaL ^ 4)
  | .terminal => C (τ i)
  | .mask => C 0
  | .gamma => C 0

/-- Horner fold, `Σₖ α^{K−1−k} vₖ`, in any commutative ring. -/
def hornerFold {R : Type*} [CommRing R] (α : R) (vs : List R) : R :=
  vs.foldl (fun acc v => acc * α + v) 0

/-- The folded constraint numerator of instance `i`. -/
noncomputable def numPoly (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK) (i : ℕ) : K[X] :=
  hornerFold (C ch.alpha) ((airs.getD i default).constraints.map
    (Expr.eval (polyAssign O S τ ch i)))

/-- `Z_D(X) = (X / s)^{2^db} − 1` for the coset `s·⟨ω_db⟩`. -/
noncomputable def vanPoly (s : Fp) (db : ℕ) : K[X] := (C (ι s⁻¹) * X) ^ (2 ^ db) - 1

/-- The shift of quotient chunk `c`: `7 · ω_{db+lc}^c`. -/
def chunkShift (db lc c : ℕ) : Fp := 7 * ωF (db + lc) ^ c

/-- `zp_c(X) = Π_{j≠c} Z_{D_j}(X) / Z_{D_j}(first point of D_c)`. -/
noncomputable def zpPoly (db lc c : ℕ) : K[X] :=
  ∏ j ∈ (Finset.range (2 ^ lc)).erase c,
    vanPoly (chunkShift db lc j) db * C ((vanPoly (chunkShift db lc j) db).eval
      (ι (chunkShift db lc c)))⁻¹

/-- The quotient recomposed from its chunks. -/
noncomputable def quotPoly (O : Oracles) (S : Shape) (i : ℕ) : K[X] :=
  let lc := (airs.getD i default).logChunks
  ∑ c ∈ Finset.range (2 ^ lc),
    zpPoly (S.db i) lc c * (liftK (O.quot i c 0) + C ωK * liftK (O.quot i c 1))

/-- `N − Z_H · Q`: the verifier tests that this vanishes at `ζ`. -/
noncomputable def idPoly (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK) (i : ℕ) : K[X] :=
  numPoly O S τ ch i - (X ^ (2 ^ S.db i) - 1) * quotPoly O S i

/-! ## The trace an oracle set determines -/

/-- Cell `(j, c)` of the main trace of instance `i`: the column evaluated at `ω^j`. -/
noncomputable def mainCell (O : Oracles) (S : Shape) (i j c : ℕ) : Fp :=
  (O.main i c).eval (ωF (S.db i) ^ j)

noncomputable def preCell (O : Oracles) (S : Shape) (i j c : ℕ) : Fp :=
  (O.pre i c).eval (ωF (S.db i) ^ j)

/-- The lookup occurrences of the trace the oracles determine. -/
noncomputable def oracleOccs (O : Oracles) (S : Shape) (idStart idEnd : ℕ) : List Occ :=
  allOccs S.db (mainCell O S) (preCell O S) idStart idEnd

/-- `combine` over `K`: `t₀β^{k−1} + … + t_{k−1}`. -/
def combineK (β : K) (t : List Fp) : K := t.foldl (fun acc e => ι e + acc * β) 0

/-- The LogUp denominator of an occurrence. -/
def denom (ch : ChallengesK) (o : Occ) : K :=
  ch.alphaL + ((o.bus + 1 : ℕ) : K) * ch.betaL ^ 4 - combineK ch.betaL o.tuple

/-! ## Good challenges -/

/-- `(α_L, β_L)` separate the lookup multiset: no denominator vanishes, and the LogUp sum
vanishes only if every (bus, tuple) balances. -/
def GoodLogUp (occs : List Occ) (ch : ChallengesK) : Prop :=
  (∀ o ∈ occs, denom ch o ≠ 0) ∧
  ((occs.map fun o => ι o.mult / denom ch o).sum = 0 → NetZero occs)

/-- The constraint values of instance `i` on row `j`. -/
noncomputable def rowValues (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK) (i j : ℕ) :
    List K :=
  (airs.getD i default).constraints.map fun C =>
    (C.eval (polyAssign O S τ ch i)).eval (ι (ωF (S.db i) ^ j))

/-- `α` separates the constraints of every instance: if the α-fold vanishes on every row,
every constraint value does.  (A per-table, not per-row, condition: a bad `α` is a root of
the fold of one fixed row, so there are fewer than `#constraints` of them per table.) -/
def GoodAlpha (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK) : Prop :=
  ∀ i < 5, (∀ j < 2 ^ S.db i, hornerFold ch.alpha (rowValues O S τ ch i j) = 0) →
    ∀ j < 2 ^ S.db i, ∀ v ∈ rowValues O S τ ch i j, v = 0

/-- `ζ` is not a root of any nonzero identity polynomial. -/
def GoodZeta (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK) : Prop :=
  ∀ i < 5, (idPoly O S τ ch i).eval ch.zeta = 0 → idPoly O S τ ch i = 0

/-- The challenges are good for the oracles: all three conditions hold. -/
structure Good (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK) (idStart idEnd : ℕ) :
    Prop where
  logup : GoodLogUp (oracleOccs O S idStart idEnd) ch
  alpha : GoodAlpha O S τ ch
  zeta : GoodZeta O S τ ch

/-- The challenges of the run are good for the oracles. -/
def Run.Good (r : Run) (O : Oracles) : Prop :=
  Verifier.Good O r.shape r.terminalsK r.challengesK r.pub.idStart r.pub.idEnd

/-! ## Good challenges, round by round

The prover commits in the order of the transcript, and each challenge is drawn after the
commitments of its round.  The predicates below are the three conditions of `Good` as
functions of exactly the data fixed when the challenge is drawn, and of that challenge:

1. `(α_L, β_L)`: the shape (log-heights and public values), the public ids
   `idStart, idEnd`, and the main and preprocessed polynomials;
2. `α`: in addition `(α_L, β_L)`, the permutation (LogUp) polynomials and the terminals —
   these may depend on `(α_L, β_L)`;
3. `ζ`: in addition `α` and the quotient chunks — these may depend on `α`.

The unused fields of `Oracles` and `ChallengesK` are filled with zeros; the conditions do not
read them (`Verifier.good_iff_rounds`). -/

/-- Round 1: `(α_L, β_L)` is good for the lookups of the main and preprocessed polynomials. -/
def LogUpRoundGood (S : Shape) (idStart idEnd : ℕ) (main pre : ℕ → ℕ → Fp[X]) (aL bL : K) :
    Prop :=
  GoodLogUp (oracleOccs ⟨main, pre, fun _ _ => 0, fun _ _ _ => 0⟩ S idStart idEnd)
    ⟨aL, bL, 0, 0⟩

/-- Round 2: `α` separates the constraints, given everything committed before it. -/
def AlphaRoundGood (S : Shape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K) (aL bL a : K) :
    Prop :=
  GoodAlpha ⟨main, pre, perm, fun _ _ _ => 0⟩ S τ ⟨aL, bL, a, 0⟩

/-- Round 3: `ζ` is not a root of a nonzero identity polynomial, given everything committed
before it. -/
def ZetaRoundGood (S : Shape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K)
    (quot : ℕ → ℕ → ℕ → Fp[X]) (aL bL a z : K) : Prop :=
  GoodZeta ⟨main, pre, perm, quot⟩ S τ ⟨aL, bL, a, z⟩

end Verifier
