import Verifier.Exec.Merkle
import Verifier.V4.Exec.Poseidon2

/-!
# Mixed-height Merkle commitments, 6-element digests

`MerkleTreeMmcs<…, MyHash, MyCompress, N = 2, DIGEST_ELEMS = 6>` with `cap_height = 0`
(`p3-merkle-tree mmcs/batch.rs`, `merkle_tree.rs`) over the width-12 sponge and compression
of `V4/Exec/Poseidon2.lean`; otherwise exactly `Exec/Merkle.lean`: every committed height is
a power of two, so the arity schedule is all `2`s and there is no padding; a matrix of
height `h` is injected at the layer of size `h` as `compress(node, H(row))`; matrices are
taken tallest first, stably, and the rows of all matrices of one height are hashed as one
concatenated sponge input.  The height helpers `log2`, `isPow2`, `tallestFirst` are shared
(`Verifier/Exec/Merkle.lean`).
-/

namespace Verifier.V4

/-- `verify_batch`.  `dims` are `(width, height)` per matrix (verifier-known), `rows` the
opened rows, `index` the leaf index, `path` the sibling digests from the leaves up.  Shape
checks first (no permutation call); then the leaf hash, and per level the compression with
the sibling followed, where matrices of that height are injected, by the hash of their rows
and its compression into the node.  As in Rust, the result is compared with the cap's first
root (`cap_index = 0` at `cap_height = 0`); further cap entries are not looked at. -/
def merkleVerify (commit : Array Digest) (dims : List (Nat × Nat)) (index : Nat)
    (rows : Array (Array FE)) (path : Array Digest) : Prog Bool := do
  if dims.length != rows.size then return false
  let heights := dims.map (·.2)
  if heights.isEmpty || !heights.all Verifier.isPow2 then return false
  let maxH := heights.foldl max 0
  let levels := Verifier.log2 maxH
  if path.size != levels then return false
  if !(dims.zip rows.toList).all (fun (d, r) => d.1 == r.size) then return false
  if index ≥ maxH then return false
  let order := Verifier.tallestFirst heights
  let rowsAt (h : Nat) : List FE :=
    (order.filter (·.2 == h)).flatMap fun (i, _) => (rows.getD i #[]).toList
  let mut digest ← hashList (rowsAt maxH)
  let mut idx := index
  let mut h := maxH
  for k in [0:levels] do
    let sib := path.getD k default
    digest ← if idx % 2 == 0 then compress digest sib else compress sib digest
    idx := idx / 2
    h := h / 2
    if heights.contains h then
      digest ← compress digest (← hashList (rowsAt h))
  match commit[0]? with
  | some root => return Digest.beq root digest
  | none => return false

/-- The root of a commitment to `mats` (each a row-major list of rows, height a power of
two), built as `MerkleTree::new` does: leaves hashed in row order, each layer left to right,
each node compressed from its children and, where matrices of that height are injected,
with the hash of their rows.  Used only for the transparent preprocessed commitment. -/
def merkleRoot (mats : List (Array (Array FE))) : Prog Digest := do
  let heights := mats.map (·.size)
  let maxH := heights.foldl max 0
  let order := Verifier.tallestFirst heights
  let rowsAt (h : Nat) (r : Nat) : List FE :=
    (order.filter (·.2 == h)).flatMap fun (i, _) => ((mats.getD i #[]).getD r #[]).toList
  let mut layer : Array Digest ← (Array.range maxH).mapM fun r => hashList (rowsAt maxH r)
  let mut h := maxH
  for _ in [0:Verifier.log2 maxH] do
    h := h / 2
    let inject := heights.contains h
    let prev := layer
    layer ← (Array.range h).mapM fun i => do
      let d ← compress (prev.getD (2 * i) default) (prev.getD (2 * i + 1) default)
      if inject then compress d (← hashList (rowsAt h i)) else pure d
  return layer.getD 0 default

end Verifier.V4
