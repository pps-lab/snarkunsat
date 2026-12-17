import Verifier.V4.Exec.ZkVerify

/-!
# An opening of `com_F`: what the ZK soundness theorem is about

The ZK statement `com_F` (`V4/Exec/ZkCommit.lean`) is the root of the prover's hiding
commitment to T_input's skeleton.  The soundness theorem (`Verifier/V4/Spec/ZkMain.lean`) is
stated for a prover that, besides the certificate, *exhibits an opening* of `com_F`: the
committed matrix and the salts.  The experiment recomputes the root from the opening
(`zkCommit`, every permutation call through the oracle and counted), runs the verifier
against that root, and reads the formula off the opening (`decodeSkeleton`).  The opening is
a proof device: the protocol and the real prover reveal nothing of it.

## The commitment (`HidingFriPcs::commit`, `p3-fri 0.6.3 hiding_pcs.rs:105–131`)

The fork commits the single preprocessed round with the PCS's ordinary `commit`
(`PreprocessedSource::Commit`, `vendor/p3-batch-stark/src/common.rs:376–378`; `FORK.md`
"Prover-committed preprocessed round"), exactly as a main trace:

1. T_input's skeleton has `2^lh` rows of width 7 (`input_zk.rs`, `skeleton`, `cols`
   `id, pos, lit, is_last, is_real, inv, is_final`; `inv` is the field inverse of `lit` on a
   real row, `0` on a pad row).
2. `mat.with_random_cols(w + 2·4)` then `width := w + 4` (`hiding_pcs.rs:119–123`;
   `p3-matrix 0.6.3 dense.rs:645`): every row `i` of width `w` gets `w + 8` random cells on its
   right, and the result is re-read at width `w + 4`.  So the matrix handed to the inner PCS has
   `2^(lh+1)` rows of width `7 + 4 = 11`: **row `2i` is skeleton row `i` followed by 4 random
   cells, row `2i+1` is 11 random cells**.  The 4 random codeword columns are appended before
   the LDE, on every row; the random rows sit at the odd indices.
3. The inner `TwoAdicFriPcs::commit` (`two_adic_pcs.rs:302–326`) takes it as evaluations over
   the natural domain of size `2^(lh+1)` (`common.rs:318–320`: `ext_db = lh + 1`,
   `natural_domain_for_degree(2^ext_db)`), extends by blowup 2 onto the coset `7·K` and
   bit-reverses the rows: `ldeMatrix · 11 (lh+1)` (`Exec/Dft.lean`), `2^(lh+2)` rows.
4. `MerkleTreeHidingMmcs::commit` (`hiding_mmcs.rs:122–135`) appends a row of
   `SALT_ELEMS = 4` salt cells to every LDE row; the leaves are `ldeRow ‖ salt`, and the tree
   is the plain Merkle tree over the one salted matrix: `merkleRoot` (`Exec/Merkle.lean`).

Rust draws the random cells and the salts from ChaCha20 streams keyed by the `.fopen` seed
(`formula_commit_config`, `zk_config.rs:364`).  Nothing here models that: the theorem
quantifies over **every** opening, any random cells and any salts.

## Normalisation

An opening is two arrays of words.  `zkCommitProg` reads them only through `ZkOpening.cell` and
`ZkOpening.saltRow` (`getD`, missing cells are zero), at exactly the committed shape
(`2^(lh+1)` rows of 11 cells, `2^(lh+2)` salt rows of 4), so every opening, however
malformed, commits to a tree of the shape the verifier's hiding Merkle check reads
(`hidingMerkleVerify`, `Exec/ZkFri.lean`), and `decodeSkeleton` reads the same cells.

## The formula (`decodeSkeleton`)

T_input row `i` is the 7 skeleton cells of committed row `2i` (the trace domain of size
`2^lh` is the even-indexed half of the domain of size `2^(lh+1)`), each read as its canonical
value in `[0, p)`.  The skeleton is **canonical** iff there is an `r` with `1 ≤ r < 2^lh` and

* rows `i < r` are real: `is_real = 1`; `is_last ∈ {0, 1}`; `lit ≠ 0` and `inv` is its field
  inverse (`lit · inv ≡ 1 (mod p)`); `is_final = 1` iff `i = r − 1`;
* row `0` has `id = 1`, `pos = 1`; for `i + 1 < r`, `id_{i+1} = id_i + is_last_i` and
  `pos_{i+1} = 1` if `is_last_i = 1`, else `pos_i + 1`; row `r − 1` has `is_last = 1`;
* rows `i ≥ r` are padding: all 7 cells are `0`.

(This is what I1'–I8' of `lrup-air/src/input_zk.rs` force on a satisfying trace; I8' is the
local check `lit · inv = is_real`.)

**Literals.**  A real row's literal is the nonzero field element `lit`, decoded canonically
(`skelLit`): the integer `x` if its canonical value `x` is at most `(p − 1)/2`, and
`x − p` otherwise.  So a literal is any nonzero integer of magnitude at most
`(p − 1)/2 = 2^63 − 2^31`, a variable index is in `[1, (p − 1)/2]`, and negating a literal is
negating the field element; there is no other bound.  (Rust's honest prover encodes a DIMACS
literal `v : i32` as `v` or `p − |v|`, which decodes back to `v`.)

A canonical skeleton spells the clauses `1, …, n` in order, each the literals of its rows,
closed by `is_last`; `decodeSkeleton` returns them as the `Cnf` that `parseDimacs` produces, so
`cnfOf` applies; otherwise `none`.
-/

set_option autoImplicit false

namespace Verifier.V4

/-- T_input's skeleton width (`input_zk::cols::PREPROCESSED_WIDTH`). -/
def zkSkelWidth : Nat := 7

/-- The width of the committed matrix: the skeleton and `NUM_RANDOM_CODEWORDS = 4` random
codeword columns. -/
def zkCommittedWidth : Nat := zkSkelWidth + numRandomCodewords

/-- **An opening of `com_F`**: T_input's log height `lh` (`2^lh` skeleton rows), the matrix
`HidingFriPcs::commit` hands to the inner PCS (`2^(lh+1)` rows of `7 + 4` cells, before the
LDE: skeleton rows at the even indices with 4 random cells each, random rows at the odd
indices), and the salts (one row of `SALT_ELEMS = 4` per LDE leaf, `2^(lh+2)` rows).  Cells are
read with `ZkOpening.cell` / `ZkOpening.saltRow`: absent cells are zero, extra ones ignored. -/
structure ZkOpening where
  logHeight : Nat
  matrix : Array (Array FE)
  salts : Array (Array FE)
  deriving Inhabited

namespace ZkOpening

variable (o : ZkOpening)

/-- Cell `(r, c)` of the committed matrix (zero when absent). -/
def cell (r c : Nat) : FE := (o.matrix.getD r #[]).getD c FE.zero

/-- The committed matrix at its exact shape: `2^(lh+1)` rows of `zkCommittedWidth` cells. -/
def committed : Array (Array FE) :=
  (Array.range (2 ^ (o.logHeight + 1))).map fun r =>
    (Array.range zkCommittedWidth).map fun c => o.cell r c

/-- Its low-degree extension, as committed: blowup 2 onto `7·K`, rows bit-reversed,
`2^(lh+2)` rows (`TwoAdicFriPcs::commit`). -/
def lde : Array (Array FE) := ldeMatrix o.committed zkCommittedWidth (o.logHeight + 1)

/-- The salt of LDE leaf `r`: `SALT_ELEMS = 4` cells (zero when absent). -/
def saltRow (r : Nat) : Array FE :=
  (Array.range saltElems).map fun j => (o.salts.getD r #[]).getD j FE.zero

/-- The Merkle leaves: every LDE row followed by its salt (`MerkleTreeHidingMmcs::commit`). -/
def leaves : Array (Array FE) :=
  (Array.range (2 ^ (o.logHeight + 2))).map fun r => (o.lde.getD r #[]) ++ o.saltRow r

/-- T_input row `i`: the 7 skeleton cells of committed row `2i`, as canonical values in
`[0, p)`.  Columns `id 0, pos 1, lit 2, is_last 3, is_real 4, inv 5, is_final 6`. -/
def skelRow (i : Nat) : Array Nat :=
  (Array.range zkSkelWidth).map fun c => (o.cell (2 * i) c).canon.toNat

end ZkOpening

/-- **The commitment of an opening**, as a program: the hiding Merkle root over the leaves
`ldeRow ‖ salt`. -/
def zkCommitProg (o : ZkOpening) : Prog Digest := merkleRoot [o.leaves]

/-- **The commitment of an opening**, every permutation call answered by `perm`, in the monad
`m` (as `setup` and `zkVerify`). -/
@[specialize] def zkCommit {m : Type → Type} [Monad m] (perm : S12 → m S12) (o : ZkOpening) :
    m Digest :=
  (zkCommitProg o).runWith perm

/-! ## Decoding the skeleton -/

/-- The literal of a real skeleton row: the field element `lit` (canonical value `x`) decoded
canonically, `x` when `x ≤ (p − 1)/2` and `x − p` otherwise. -/
def skelLit (row : Array Nat) : Int :=
  let x := row.getD 2 0
  if x ≤ (P - 1) / 2 then (x : Int) else (x : Int) - (P : Int)

/-- A real row's own conditions: `is_real = 1`, `is_last` boolean, `lit ≠ 0` with `inv` its
inverse (`lit · inv ≡ 1 (mod p)`, I8'), `is_final = 1` iff `last`. -/
def skelRealRowOK (row : Array Nat) (last : Bool) : Bool :=
  let isLast := row.getD 3 0
  let lit := row.getD 2 0
  row.getD 4 0 == 1 && (isLast == 0 || isLast == 1) &&
  lit != 0 && lit * row.getD 5 0 % P == 1 &&
  row.getD 6 0 == (if last then 1 else 0)

/-- The ramp between consecutive real rows: `id' = id + is_last`; `pos' = 1` after a clause's
last literal, `pos + 1` otherwise. -/
def skelStepOK (row next : Array Nat) : Bool :=
  next.getD 0 0 == row.getD 0 0 + row.getD 3 0 &&
  next.getD 1 0 == (if row.getD 3 0 == 1 then 1 else row.getD 1 0 + 1)

/-- The clauses spelled by the real rows: literals in row order, a clause closed by each
`is_last = 1`. -/
def skelClauses (real : List (Array Nat)) : Array (Array Int) :=
  (real.foldl (fun (acc : Array (Array Int) × Array Int) row =>
    let cur := acc.2.push (skelLit row)
    if row.getD 3 0 == 1 then (acc.1.push cur, #[]) else (acc.1, cur)) (#[], #[])).1

/-- **The formula an opening commits to**: the clause list of its T_input skeleton when the
skeleton is canonical (module docstring), `none` otherwise.
`numVars` is the largest variable index (`cnfOf` does not read it). -/
def decodeSkeleton (o : ZkOpening) : Option Cnf :=
  let n := 2 ^ o.logHeight
  let rows := (List.range n).map o.skelRow
  let r := (rows.takeWhile fun row => row.getD 4 0 == 1).length
  let real := rows.take r
  let canonical :=
    1 ≤ r && r < n &&
    (List.range r).all (fun i => skelRealRowOK (o.skelRow i) (i + 1 == r)) &&
    (o.skelRow 0).getD 0 0 == 1 && (o.skelRow 0).getD 1 0 == 1 &&
    (List.range (r - 1)).all (fun i => skelStepOK (o.skelRow i) (o.skelRow (i + 1))) &&
    (o.skelRow (r - 1)).getD 3 0 == 1 &&
    (rows.drop r).all (fun row => row.all (· == 0))
  if canonical then
    some ⟨(real.map fun row => (skelLit row).natAbs).foldl max 0, skelClauses real⟩
  else none

/-! The verifier's hiding Merkle check accepts every leaf of `zkCommit`'s tree:
`Verifier.V4.ZkPcs.hidingMerkleVerify_zkCommit` (`V4/Proof/Zk/Pcs/Salted.lean`). -/

end Verifier.V4
