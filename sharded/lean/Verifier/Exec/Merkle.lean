import Verifier.Exec.Poseidon2

/-!
# Mixed-height Merkle commitments

`MerkleTreeMmcs<…, MyHash, MyCompress, N = 2, DIGEST_ELEMS = 4>` with `cap_height = 0`
(`p3-merkle-tree mmcs/batch.rs`, `merkle_tree.rs`), specialised to what this protocol
commits: every matrix height is a power of two, so the arity schedule is all `2`s, there is
no padding, and a matrix of height `h` is injected at the layer of size `h` as
`compress(node, H(row))`.  Matrices are taken tallest first, stably; the rows of all
matrices of one height are hashed as one concatenated sponge input.

Hashing and compression are permutation calls, so `merkleVerify` and `merkleRoot` are
programs (`Prog`): the calls they make, in order, are the leaf hash and then, level by
level, the compressions (and the hashes of injected rows).
-/

namespace Verifier

/-- `log2` of a power of two (`0` for `0`). -/
def log2 (n : Nat) : Nat := if n ≤ 1 then 0 else 1 + log2 (n / 2)
termination_by n
decreasing_by omega

def isPow2 (n : Nat) : Bool := n > 0 && 2 ^ log2 n == n

/-- Sort `(index, height)` pairs tallest first, keeping index order among equals. -/
def tallestFirst (hs : List Nat) : List (Nat × Nat) :=
  let idx := (List.range hs.length).zip hs
  idx.mergeSort (fun a b => a.2 ≥ b.2)

/-- `verify_batch`.  `dims` are `(width, height)` per matrix (verifier-known), `rows` the
opened rows, `index` the leaf index, `path` the sibling digests from the leaves up.  The
shape checks come first and make no permutation call; then the leaf hash, and per level the
compression with the sibling followed, where matrices of that height are injected, by the
hash of their rows and its compression into the node. -/
def merkleVerify (commit : Array Digest) (dims : List (Nat × Nat)) (index : Nat)
    (rows : Array (Array FE)) (path : Array Digest) : Prog Bool := do
  if dims.length != rows.size then return false
  let heights := dims.map (·.2)
  if heights.isEmpty || !heights.all isPow2 then return false
  let maxH := heights.foldl max 0
  let levels := log2 maxH
  if path.size != levels then return false
  if !(dims.zip rows.toList).all (fun (d, r) => d.1 == r.size) then return false
  if index ≥ maxH then return false
  let order := tallestFirst heights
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

/-- Build the root of a commitment to `mats` (each a row-major list of rows, height a power
of two).  Used only for the transparent preprocessed commitment.  The leaves are hashed in
row order, then each layer is built left to right, each node compressed from its children
and, where matrices of that height are injected, with the hash of their rows.  The number
of layers above the leaves is `log2 maxH` (the number of halvings of `maxH` down to `1`). -/
def merkleRoot (mats : List (Array (Array FE))) : Prog Digest := do
  let heights := mats.map (·.size)
  let maxH := heights.foldl max 0
  let order := tallestFirst heights
  let rowsAt (h : Nat) (r : Nat) : List FE :=
    (order.filter (·.2 == h)).flatMap fun (i, _) => ((mats.getD i #[]).getD r #[]).toList
  let mut layer : Array Digest ← (Array.range maxH).mapM fun r => hashList (rowsAt maxH r)
  let mut h := maxH
  for _ in [0:log2 maxH] do
    h := h / 2
    let inject := heights.contains h
    let prev := layer
    layer ← (Array.range h).mapM fun i => do
      let d ← compress (prev.getD (2 * i) default) (prev.getD (2 * i + 1) default)
      if inject then compress d (← hashList (rowsAt h i)) else pure d
  return layer.getD 0 default

end Verifier
