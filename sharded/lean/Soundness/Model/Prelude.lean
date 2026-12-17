import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Vocabulary of the soundness theorem

The definitions the soundness statements share, independent of any trace layout: the
field, the literal/clause semantics, bus counts and what it means for one to balance, and
the shape of an LRUP certificate and its validity.  The sharded trace model and its
constraints are in `Soundness/V4/Model/`.

## Encodings chosen here, and why

* **The field.** `F := ZMod goldilocks` with `goldilocks = 2^64 - 2^32 + 1` kept
  concrete, as in the paper.  Only the commutative-ring structure of `F` and the *size*
  of `goldilocks` are ever used; primality is not, so there is deliberately no
  `Fact (Nat.Prime goldilocks)` anywhere.  Keeping it out is not a weakening — it is
  what lets the whole development elaborate without a primality certificate.

* **Literals are field elements, clauses are `List F`.**  The `lit` column of
  `T_derived` is a free witness: nothing in the AIR forces it to encode a literal of a
  variable in `[1, m]`.  So a valid trace may perfectly well contain derived clauses
  holding field elements that decode to no literal at all, and the theorem must be read
  over the field-element alphabet.  `SatLit` therefore calls every such junk element
  σ-false, which only makes clauses harder to satisfy, and the conclusion is unharmed.
  Clauses are *lists*, not sets or multisets: the AIR is position-indexed (`pos` runs
  `1..|C|`), duplicate literals are permitted and order is significant, so a set-valued
  encoding could not even state "the copy is an exact ordered replica of what it cites".

* **Bus balance is an equality in `ℕ`.**  Multiplicity columns are free witnesses in
  `F`; "the sums agree as integers" only means something after choosing a lift, and the
  canonical representative `ZMod.val` is that lift.  Over `F` alone the inference the
  proof lives on — *a consumed tuple was provided by somebody* — is simply false (a sum
  of `p` provides vanishes).  Reading balance in `ℕ` is exactly what the paper's
  preconditions P3/P4 exist to justify, which is why they do not appear as hypotheses.

* **`RupChain` is the all-but-one-falsified condition.**  The paper's "Not required"
  paragraph rules out the textbook reading (units genuinely unassigned, propagation
  order as a solver would produce it), so "correct reverse-unit-propagation derivation"
  is pinned to what an LRAT/LRUP checker actually checks, and that is what makes the
  semantic step provable.
-/

namespace Soundness.Model

/-! ## The field -/

/-- The Goldilocks prime `p = 2^64 - 2^32 + 1`.  Only its *size* is used; primality is
never invoked, so no `Fact` instance is attached to it anywhere. -/
def goldilocks : ℕ := 2 ^ 64 - 2 ^ 32 + 1

/-- The field the trace lives in.  An `abbrev` so that the ring and decidable-equality
instances of `ZMod` are found by unification. -/
abbrev F : Type := ZMod goldilocks

/-! ## Formulas and assignments -/

/-- A clause is a list of field elements: positions `1..|C|` in the AIR, duplicates
permitted, order significant. The empty list is `⊥`. -/
abbrev Clause : Type := List F

/-- A formula is a list of clauses, indexed `0..n-1` by clause id. -/
abbrev Formula : Type := List Clause

/-- `ℓ` is σ-true: it encodes a literal of a variable in `[1, m]` that `σ` makes true.
Every other field element — including every element encoding no literal at all — is
σ-false.  Well-definedness and the negation-reversing property need `2 * m < goldilocks`,
which the paper leaves implicit and the theorems state as a hypothesis. -/
def SatLit (m : ℕ) (σ : ℕ → Bool) (ℓ : F) : Prop :=
  ∃ v, 1 ≤ v ∧ v ≤ m ∧ ((ℓ = (v : F) ∧ σ v = true) ∨ (ℓ = -(v : F) ∧ σ v = false))

/-- `σ` satisfies a clause iff some entry is σ-true.  The empty clause is unsatisfiable
by construction. -/
def SatClause (m : ℕ) (σ : ℕ → Bool) (C : Clause) : Prop := ∃ ℓ ∈ C, SatLit m σ ℓ

/-! ## The buses

A bus interaction is a provider count and a consumer count, each a function from tuple
values to `ℕ`.  Balance is pointwise equality *in `ℕ`*: see the note in the module
docstring. -/

/-- The total multiplicity with which rows `0, …, N-1` carry the tuple value `t`, read
as a natural number through the canonical representative of the multiplicity column. -/
def count {T : Type} [DecidableEq T] (N : ℕ) (tup : ℕ → T) (mul : ℕ → F) (t : T) : ℕ :=
  ∑ i ∈ Finset.range N, if tup i = t then (mul i).val else 0

/-- Bus balance: provided equals consumed, tuple by tuple, as integers. -/
def Balanced {T : Type} (provide consume : T → ℕ) : Prop := ∀ t, provide t = consume t

/-! ## LRUP certificates -/

/-- The falsified set available to hint `i` of a line: the target clause `C`, plus the
negations of the units designated by the strictly earlier hints. -/
def Falsified (C : Clause) (u : ℕ → F) (i : ℕ) (ℓ : F) : Prop :=
  ℓ ∈ C ∨ ∃ t, 1 ≤ t ∧ t < i ∧ ℓ = -(u t)

/-- "A correct reverse-unit-propagation derivation of `C`", pinned as the
all-but-one-falsified condition an LRAT/LRUP checker verifies: hint `i` cites a clause
`D i` all of whose entries except one designated occurrence of `u i` are falsified by
`C` and the earlier units, and the conflict clause `D (k+1)` has all its entries
falsified.

Deliberately *not* required (the paper's "Not required" paragraph): that `u i` is
unassigned before step `i`, that `1, …, k` is the order a propagation engine would
produce, or any bound on `k`. -/
structure RupChain (C : Clause) (k : ℕ) (D : ℕ → Clause) (u : ℕ → F)
    (upos : ℕ → ℕ) : Prop where
  unit_mem : ∀ i, 1 ≤ i → i ≤ k → (D i)[upos i]? = some (u i)
  others : ∀ i, 1 ≤ i → i ≤ k → ∀ q ℓ, q ≠ upos i → (D i)[q]? = some ℓ →
    Falsified C u i ℓ
  conflict : ∀ ℓ ∈ D (k + 1), Falsified C u (k + 1) ℓ

/-- Everything the read-off extracts from a trace: the derived clauses, the clause each
id names (input clause below `n`, derived clause above), the chain lengths, the
citations both as field elements and as the naturals they are claimed to be, the copies,
and the designated unit of each copy with its position inside the copy. -/
structure Certificate where
  /-- `C_j`, the derived clause of line `j`. -/
  clause : ℕ → Clause
  /-- `D_a`: `C_a` for `a < n`, the derived clause otherwise. -/
  clauseOf : ℕ → Clause
  /-- `k_j`, the number of hint copies of line `j`. -/
  chainLen : ℕ → ℕ
  /-- `h_i` of line `j`, as it appears in the trace. -/
  cite : ℕ → ℕ → F
  /-- The natural number `h_i` is claimed to be. -/
  citeNat : ℕ → ℕ → ℕ
  /-- `D^i`, the literals of copy `i` of line `j` in position order.  Copy `k_j + 1` is
  the conflict copy. -/
  copy : ℕ → ℕ → Clause
  /-- `u_i`, the designated unit of copy `i` of line `j`. -/
  unit : ℕ → ℕ → F
  /-- The position of the designated unit occurrence inside `copy j i`. -/
  unitPos : ℕ → ℕ → ℕ

/-- What the theorem asserts of the certificate read off a valid trace: the derived
clauses run from `n` to `n + L` with the terminal one empty, every line cites at least
one hint plus a conflict, every citation is a natural strictly below the line *as an
integer*, every copy is an exact ordered replica of the clause it cites, the citations
form a RUP derivation of the line, and consequently the line is entailed by the clauses
below it. -/
structure LRUPValid (m n L : ℕ) (κ : Certificate) : Prop where
  /-- The terminal line is `⊥`. -/
  terminal : κ.clause (n + L) = []
  /-- Every earlier derived line has at least one literal. -/
  nonempty : ∀ j, n ≤ j → j < n + L → κ.clause j ≠ []
  /-- Every line has at least one hint copy. -/
  chain_pos : ∀ j, n ≤ j → j ≤ n + L → 1 ≤ κ.chainLen j
  /-- Each citation is the field image of the natural it is read as. -/
  cite_eq : ∀ j i, n ≤ j → j ≤ n + L → 1 ≤ i → i ≤ κ.chainLen j + 1 →
    κ.cite j i = ((κ.citeNat j i : ℕ) : F)
  /-- Each citation names an *earlier* clause, as an inequality of integers. -/
  cite_lt : ∀ j i, n ≤ j → j ≤ n + L → 1 ≤ i → i ≤ κ.chainLen j + 1 →
    κ.citeNat j i < j
  /-- Each copy is a complete exact ordered replica of the clause it cites. -/
  replica : ∀ j i, n ≤ j → j ≤ n + L → 1 ≤ i → i ≤ κ.chainLen j + 1 →
    κ.copy j i = κ.clauseOf (κ.citeNat j i)
  /-- The citations of line `j` constitute a correct RUP derivation of `C_j`. -/
  rup : ∀ j, n ≤ j → j ≤ n + L →
    RupChain (κ.clause j) (κ.chainLen j) (fun i => κ.clauseOf (κ.citeNat j i))
      (κ.unit j) (κ.unitPos j)
  /-- The semantic half: a line is entailed by the clauses below it. -/
  entails : ∀ j (σ : ℕ → Bool), n ≤ j → j ≤ n + L →
    (∀ a, a < j → SatClause m σ (κ.clauseOf a)) → SatClause m σ (κ.clause j)

end Soundness.Model
