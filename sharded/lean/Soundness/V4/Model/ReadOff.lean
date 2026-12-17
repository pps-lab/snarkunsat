import Soundness.V4.Model.Tables

/-!
# The read-off: from a sharded trace to an LRUP certificate

The read-off runs over the **concatenation of the shards**: each table is read as the rows
of shard `0`, then those of shard `1`, and so on.  A row is addressed by the pair `(k, r)` —
shard `k`, row `r` of that shard's table — and `allRows` lists the pairs in that order.
Copies are selected by `(line, hidx)`, `k_j` is counted by copy-closing rows, and citations
are read through `ZMod.val`.  Every function here is total: none presupposes a fact about
valid traces (such as a copy having exactly one unit row), since those facts are what the
theorem claims.

Nothing here knows which shard owns a line: that every line's rows sit in one shard is a
theorem about valid traces, not an assumption of the read-off.
-/

namespace Soundness.V4.Model

open Soundness.Model (F Clause Formula Certificate)

/-- The rows of one table across all shards, in order: `(k, r)` for `k < numSegs` and
`r < height (seg k)`, shard by shard. -/
def allRows (tr : ShardedTrace) (height : Segment → ℕ) : List (ℕ × ℕ) :=
  (List.range tr.numSegs).flatMap fun k => (List.range (height (tr.seg k))).map fun r => (k, r)

/-! ## Derived clauses -/

/-- The real rows of `T_derived`, over all shards, carrying id `j`. -/
def derivedRows (tr : ShardedTrace) (j : ℕ) : List (ℕ × ℕ) :=
  (allRows tr fun s => s.derived.height).filter fun x =>
    decide ((tr.seg x.1).derived.isReal x.2 = 1 ∧ (tr.seg x.1).derived.id x.2 = (j : F))

/-- `C_j`: the clause line `j` derives. -/
def derivedClause (tr : ShardedTrace) (j : ℕ) : Clause :=
  (derivedRows tr j).map fun x => (tr.seg x.1).derived.lit x.2

/-- `D_a`: the clause id `a` names — an input clause of `Φ` below `Φ.length`, a derived
clause at or above it. -/
def clauseAt (tr : ShardedTrace) (Φ : Formula) (a : ℕ) : Clause :=
  if a < Φ.length then Φ.getD a [] else derivedClause tr a

/-! ## Hint copies -/

/-- The real rows of `T_hint`, over all shards, belonging to copy `i` of line `j`. -/
def hintCopyRows (tr : ShardedTrace) (j i : ℕ) : List (ℕ × ℕ) :=
  (allRows tr fun s => s.hint.height).filter fun x =>
    decide ((tr.seg x.1).hint.isReal x.2 = 1 ∧ (tr.seg x.1).hint.line x.2 = (j : F) ∧
      (tr.seg x.1).hint.hidx x.2 = (i : F))

/-- `k_j`: the number of hint copies of line `j`, counted by the real rows that close one. -/
def chainLen (tr : ShardedTrace) (j : ℕ) : ℕ :=
  ((allRows tr fun s => s.hint.height).filter fun x =>
    decide ((tr.seg x.1).hint.isReal x.2 = 1 ∧ (tr.seg x.1).hint.line x.2 = (j : F) ∧
      (tr.seg x.1).hint.last x.2 = 1)).length

/-- `h_i`: the citation of hint copy `i` of line `j` (read off its first row). -/
def hintCite (tr : ShardedTrace) (j i : ℕ) : F :=
  ((hintCopyRows tr j i).map fun x => (tr.seg x.1).hint.h x.2).headD 0

/-- `D^i`: the literals of hint copy `i` of line `j`, in row order. -/
def hintCopyLits (tr : ShardedTrace) (j i : ℕ) : Clause :=
  (hintCopyRows tr j i).map fun x => (tr.seg x.1).hint.lit x.2

/-- `u_i`: the literal of the first row of copy `i` of line `j` flagged `is_unit`. -/
def unitLit (tr : ShardedTrace) (j i : ℕ) : F :=
  (((hintCopyRows tr j i).filter fun x => decide ((tr.seg x.1).hint.isUnit x.2 = 1)).map
    fun x => (tr.seg x.1).hint.lit x.2).headD 0

/-- The position of that unit occurrence inside `hintCopyLits tr j i`. -/
def unitPos (tr : ShardedTrace) (j i : ℕ) : ℕ :=
  (hintCopyRows tr j i).findIdx fun x => decide ((tr.seg x.1).hint.isUnit x.2 = 1)

/-! ## The conflict copy -/

/-- The real rows of `T_conflict`, over all shards, carrying line `j`. -/
def conflictRows (tr : ShardedTrace) (j : ℕ) : List (ℕ × ℕ) :=
  (allRows tr fun s => s.conflict.height).filter fun x =>
    decide ((tr.seg x.1).conflict.isReal x.2 = 1 ∧ (tr.seg x.1).conflict.line x.2 = (j : F))

/-- `h_{k_j+1}`: the citation of the conflict copy of line `j`. -/
def conflictCite (tr : ShardedTrace) (j : ℕ) : F :=
  ((conflictRows tr j).map fun x => (tr.seg x.1).conflict.h x.2).headD 0

/-- `D^{k_j+1}`: the literals of the conflict copy of line `j`, in row order. -/
def conflictLits (tr : ShardedTrace) (j : ℕ) : Clause :=
  (conflictRows tr j).map fun x => (tr.seg x.1).conflict.lit x.2

/-! ## The chain of a line: copies `1 … k_j` from `T_hint`, copy `k_j + 1` from
`T_conflict` -/

/-- The citation of copy `i` of line `j`. -/
def cite (tr : ShardedTrace) (j i : ℕ) : F :=
  if i ≤ chainLen tr j then hintCite tr j i else conflictCite tr j

/-- The natural number a citation is read as: the canonical representative in `[0, p)`. -/
def citeNat (tr : ShardedTrace) (j i : ℕ) : ℕ := (cite tr j i).val

/-- The literals of copy `i` of line `j`. -/
def copyLits (tr : ShardedTrace) (j i : ℕ) : Clause :=
  if i ≤ chainLen tr j then hintCopyLits tr j i else conflictLits tr j

/-- The LRUP certificate a sharded trace determines, for the public formula `Φ`. -/
def readOff (Φ : Formula) (tr : ShardedTrace) : Certificate where
  clause := derivedClause tr
  clauseOf := clauseAt tr Φ
  chainLen := chainLen tr
  cite := cite tr
  citeNat := citeNat tr
  copy := copyLits tr
  unit := unitLit tr
  unitPos := unitPos tr

end Soundness.V4.Model
