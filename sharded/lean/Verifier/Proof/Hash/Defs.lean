import Verifier.Proof.Exec.Log

/-!
# Hash structures in the ideal permutation model: definitions

The definitions behind the hash analysis (the argument is set out, for the width-12 hash, in
`V4/Proof/Hash/Interface.lean`).  Everything
is stated at the level of the oracle's states `St = Fp⁸` and histories
`Hist = List (Query St × St)` (`OracleComp.trace`).

* blocks: `lo x`, `hi x` (the two halves of a state), `cat l r` (`l ‖ r`), `off j` (the block
  `(j, 0, 0, 0)`), `window j xc x'` (the last `j` rate cells of `xc` then the first `4 − j`
  rate cells of `x'`);
* the field-level hash computations: `duplexIn` (the input of a duplex call), `spongeRun`
  (the leaf sponge), `comp` (the truncated-permutation node), `mroot` (a mixed-height Merkle
  path), with the lists of permutation inputs they use (`spongeIns`, `mcalls`);
* the collision bad set `collBad` (a `BadSet St`);
* forward-first edges (`ffEdge`) and the searches over them (`findFF`, `findOut`,
  `findPred`); transcript reconstruction `absorbedBlocks` / `absorbedOf`; Merkle extraction
  `unsponge`, `mextract`, `extractRows`.
-/

namespace Verifier.Hash

open OracleComp

/-! ## Blocks -/

/-- A 4-element block: a digest, or half a state. -/
abbrev Blk : Type := Fin 4 → Fp

/-- A history of oracle queries with their answers (`OracleComp.trace`). -/
abbrev Hist : Type := List (Query St × St)

/-- The rate half `s[0..4)` of a state (the digest of a hash output). -/
def lo (x : St) : Blk := fun i => x (Fin.castAdd 4 i)

/-- The capacity half `s[4..8)` of a state. -/
def hi (x : St) : Blk := fun i => x (Fin.natAdd 4 i)

/-- `lo` (`false`) or `hi` (`true`). -/
def half : Bool → St → Blk
  | false, x => lo x
  | true, x => hi x

/-- `l ‖ r`, the input of `compress l r`. -/
def cat (l r : Blk) : St := Fin.append l r

/-- The block `(j, 0, 0, 0)`: the duplex challenger adds the number of absorbed inputs to
`s[4]`. -/
def off (j : ℤ) : Blk := fun i => if i = 0 then (j : Fp) else 0

/-- The last `j` rate cells of `xc`, then the first `4 − j` rate cells of `x'`: a digest
absorbed across two consecutive duplex calls. -/
def window (j : ℕ) (xc x' : St) : Blk := fun i =>
  if h : i.val < j then xc ⟨4 - j + i.val, by omega⟩ else x' ⟨i.val - j, by omega⟩

/-- The input of an edge revealed by a trace entry. -/
def inp (e : Query St × St) : St := (edgeOf e.1 e.2).1

/-- The output of an edge revealed by a trace entry. -/
def out (e : Query St × St) : St := (edgeOf e.1 e.2).2

/-- The state a query names (its input if forward, its output if inverse). -/
def known : Query St → St
  | .fwd x => x
  | .inv y => y

/-! ## Field-level hash computations -/

/-- Overwrite the first `b.length` cells of `s` with `b`. -/
def setRate (s : St) (b : List Fp) : St := fun i => if i.val < b.length then b.getD i.val 0 else s i

/-- The input of a duplex call that absorbs the block `b` (`0 ≤ b.length ≤ 4`) from the state
`s`: with `k = b.length > 0`, the rate is overwritten by `b` and zeros and `s[4] += k`; with
`k = 0` the state is permuted as it is (`Challenger.duplexing`). -/
def duplexIn (s : St) (b : List Fp) : St :=
  if b = [] then s else fun i =>
    if i.val < b.length then b.getD i.val 0
    else if i.val < 4 then 0
    else if i.val = 4 then s i + (b.length : Fp)
    else s i

/-- `some k` iff `x` is the input of a duplex call absorbing `k ≤ 4` elements from `s`
(`x = duplexIn s (first k cells of x)`). -/
def stepK (s x : St) : Option ℕ :=
  if (x 4 - s 4).val ≤ 4 ∧ x = duplexIn s ((List.ofFn (lo x)).take (x 4 - s 4).val) then
    some (x 4 - s 4).val
  else none

/-- The leaf sponge `PaddingFreeSponge<8,4,4>` (`hashList.go`): the state after absorbing
`xs` from `s`. -/
def spongeRun (π : St → St) (s : St) : List Fp → St
  | [] => s
  | [a] => π (setRate s [a])
  | [a, b] => π (setRate s [a, b])
  | [a, b, c] => π (setRate s [a, b, c])
  | a :: b :: c :: d :: rest => spongeRun π (π (setRate s [a, b, c, d])) rest

/-- The inputs of the permutation calls of `spongeRun π s xs`, in order. -/
def spongeIns (π : St → St) (s : St) : List Fp → List St
  | [] => []
  | [a] => [setRate s [a]]
  | [a, b] => [setRate s [a, b]]
  | [a, b, c] => [setRate s [a, b, c]]
  | a :: b :: c :: d :: rest =>
    setRate s [a, b, c, d] :: spongeIns π (π (setRate s [a, b, c, d])) rest

/-- The sponge hash of `xs` (`hashList`): the rate of the final state, from the zero state. -/
def spongeF (π : St → St) (xs : List Fp) : Blk := lo (spongeRun π 0 xs)

/-- `compress l r = (π (l ‖ r))[0..4)`. -/
def comp (π : St → St) (l r : Blk) : Blk := lo (π (cat l r))

/-- One level of a Merkle path, from the top: the index bit (`true`: the node is the right
child), the sibling digest, and the rows injected at this level (`none` if no matrix has
this height). -/
abbrev MStep : Type := Bool × Blk × Option (List Fp)

/-- The root a Merkle path computes: the leaf hash of `G0`, then per level (the list is
top-down) the compression with the sibling and, if rows are injected, the compression of
the node with their hash. -/
def mroot (π : St → St) (G0 : List Fp) : List MStep → Blk
  | [] => spongeF π G0
  | (b, s, g) :: ss =>
    let d := mroot π G0 ss
    let c := if b then comp π s d else comp π d s
    match g with
    | none => c
    | some G => comp π c (spongeF π G)

/-- The permutation inputs `mroot` uses, bottom-up. -/
def mcalls (π : St → St) (G0 : List Fp) : List MStep → List St
  | [] => spongeIns π 0 G0
  | (b, s, g) :: ss =>
    let d := mroot π G0 ss
    let x := if b then cat s d else cat d s
    mcalls π G0 ss ++ x ::
      match g with
      | none => []
      | some G => spongeIns π 0 G ++ [cat (lo (π x)) (spongeF π G)]

/-! ## Forward-first edges and searches -/

open Classical in
/-- Entry `i` of `h`, if it is a forward query on a state never queried before (the first
occurrence of its edge, made forward): its edge `(x, π x)`. -/
noncomputable def ffEdge (h : Hist) (i : ℕ) : Option (St × St) :=
  match h[i]? with
  | some (.fwd x, y) => if Fresh (h.take i) (.fwd x) then some (x, y) else none
  | _ => none

open Classical in
/-- The earliest forward-first edge of `h` satisfying `P`, with its index. -/
noncomputable def findFF (h : Hist) (P : St × St → Prop) : Option (ℕ × St × St) :=
  (List.range h.length).findSome? fun i =>
    (ffEdge h i).bind fun e => if P e then some (i, e) else none

/-- The earliest forward-first edge of `h` whose output's half `s` is `b`. -/
noncomputable def findOut (h : Hist) (s : Bool) (b : Blk) : Option (St × St) :=
  (findFF h fun e => half s e.2 = b).map (·.2)

/-- The earliest forward-first edge of `h` from whose output `x` is a duplex step. -/
noncomputable def findPred (h : Hist) (x : St) : Option (ℕ × St × St) :=
  findFF h fun e => (stepK e.2 x).isSome

/-! ## Transcript reconstruction -/

/-- `absorbedBlocks` with explicit fuel. -/
noncomputable def absorbedAux : ℕ → Hist → St → Option (List (List Fp))
  | fuel, h, x =>
    match stepK 0 x with
    | some k => some [(List.ofFn (lo x)).take k]
    | none =>
      match fuel with
      | 0 => none
      | n + 1 =>
        match findPred h x with
        | some (i, e) =>
          (absorbedAux n (h.take i) e.1).map
            (· ++ [(List.ofFn (lo x)).take ((stepK e.2 x).getD 0)])
        | none => none

/-- **Transcript reconstruction.**  The blocks absorbed by the duplex calls ending with the
call whose input is `x` (one block per call, oldest first), read off the history `h`: walk
back the chain of forward-first edges (each call's input a duplex step from the previous
call's output) to the initial (zero-capacity) state. -/
noncomputable def absorbedBlocks (h : Hist) (x : St) : Option (List (List Fp)) :=
  absorbedAux h.length h x

/-- The sequence of elements absorbed up to and including the duplex call with input `x`. -/
noncomputable def absorbedOf (h : Hist) (x : St) : Option (List Fp) :=
  (absorbedBlocks h x).map List.flatten

/-! ## The collision bad set -/

/-- The states fixed before a query: the one it names and both ends of every earlier edge. -/
def pts (h : Hist) (q : Query St) : List St := known q :: h.flatMap fun e => [inp e, out e]

/-- The fixed blocks: the halves of the fixed states, and the zero block. -/
def blocks (h : Hist) (q : Query St) : List Blk := 0 :: (pts h q).flatMap fun v => [lo v, hi v]

/-- The fixed windows: for every fixed input `x'` with a forward-first duplex predecessor
`xc` in `h`, the digests absorbed across `xc` and `x'`. -/
noncomputable def windows (h : Hist) (q : Query St) : List Blk :=
  (known q :: h.map inp).flatMap fun x' =>
    match findPred h x' with
    | some (_, xc, _) => [window 1 xc x', window 2 xc x', window 3 xc x']
    | none => []

/-- The offsets `−4, …, 4`. -/
def offsets : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]

/-- The targets `(s, b)`: an answer is bad when its half `s` is `b`. -/
noncomputable def targets (h : Hist) (q : Query St) : List (Bool × Blk) :=
  (offsets.flatMap fun j => (blocks h q).flatMap fun b => [(false, b + off j), (true, b + off j)])
    ++ (windows h q).map fun w => (false, w)

/-- The states whose half `s` is `b`. -/
def halfSet (s : Bool) (b : Blk) : Finset St := Finset.univ.filter fun a => half s a = b

/-- **The collision bad set.**  A fresh answer (output of a forward query, input of an
inverse query) is bad when one of its halves equals a fixed block shifted by `(j,0,0,0)`,
`|j| ≤ 4`, or its rate equals a fixed window. -/
noncomputable def collBad : BadSet St := fun h q =>
  (targets h q).toFinset.biUnion fun sb => halfSet sb.1 sb.2

/-- No fresh answer of `t` is a collision. -/
def NoColl (t : Hist) : Prop := ¬ HitsBad collBad t

/-! ## Merkle extraction -/

/-- Walk a sponge chain back from the call with input `x`, `n` more calls, to an input with
zero capacity: the inputs, first call first. -/
noncomputable def spongeBack (h : Hist) : ℕ → St → Option (List St)
  | 0, x => if hi x = 0 then some [x] else none
  | n + 1, x => (findOut h true (hi x)).bind fun e => (spongeBack h n e.1).map (· ++ [x])

/-- The `w` elements absorbed by a forward sponge chain of `h` with digest `d`. -/
noncomputable def unsponge (h : Hist) (d : Blk) (w : ℕ) : Option (List Fp) :=
  if w = 0 then (if d = 0 then some [] else none) else
    (findOut h false d).bind fun e => (spongeBack h ((w + 3) / 4 - 1) e.1).map
      fun xs => (xs.flatMap fun x => List.ofFn (lo x)).take w

/-- One level of extraction, the injection: if rows of width `w` are injected at this level,
the node `d` is `compress(c, hash(rows))`; return `c` and the rows. -/
noncomputable def injStep (h : Hist) (d : Blk) : Option ℕ → Option (Blk × Option (List Fp))
  | none => some (d, none)
  | some w => (findOut h false d).bind fun e =>
    (unsponge h (hi e.1) w).map fun G => (lo e.1, some G)

/-- Extract a Merkle path from its root, top-down: the leaf rows (`w0` elements) and the rows
injected at each level.  `shape` lists, from the top, the index bit and the width of the
injected rows. -/
noncomputable def mextract (h : Hist) (w0 : ℕ) :
    Blk → List (Bool × Option ℕ) → Option (List Fp × List (Option (List Fp)))
  | d, [] => (unsponge h d w0).map fun G => (G, [])
  | d, (b, gw) :: shape => (injStep h d gw).bind fun cg => (findOut h false cg.1).bind fun e =>
    (mextract h w0 (if b then hi e.1 else lo e.1) shape).map fun r => (r.1, cg.2 :: r.2)

/-- The verifier's Merkle geometry for `dims` (`merkleVerify`): `(heights, maxH, levels,
order)`. -/
def mgeom (dims : List (ℕ × ℕ)) : List ℕ × ℕ × ℕ × List (ℕ × ℕ) :=
  let heights := dims.map (·.2)
  let maxH := heights.foldl max 0
  (heights, maxH, log2 maxH, tallestFirst heights)

/-- The total width of the matrices of height `h`. -/
def widthAt (dims : List (ℕ × ℕ)) (h : ℕ) : ℕ :=
  (((mgeom dims).2.2.2.filter (·.2 == h)).map fun ih => (dims.getD ih.1 (0, 0)).1).sum

/-- The shape of an opening at `index` (`mextract`): from the top level down, the index bit
and the width of the rows injected there. -/
def mshape (dims : List (ℕ × ℕ)) (index : ℕ) : List (Bool × Option ℕ) :=
  let (heights, maxH, levels, _) := mgeom dims
  (List.range levels).reverse.map fun k =>
    (index / 2 ^ k % 2 == 1,
     if heights.contains (maxH / 2 ^ (k + 1)) then some (widthAt dims (maxH / 2 ^ (k + 1)))
     else none)

/-- Split the extracted rows by height back into per-matrix rows (in `dims` order), in the
verifier's concatenation order (`tallestFirst`). -/
def assemble (dims : List (ℕ × ℕ)) (G0 : List Fp) (gs : List (Option (List Fp))) :
    List (List Fp) :=
  let (_, maxH, levels, order) := mgeom dims
  let groupOf (h : ℕ) : List Fp :=
    if h = maxH then G0 else ((gs.getD (levels - log2 (maxH / h)) none).getD [])
  (List.range dims.length).map fun i =>
    let wh := dims.getD i (0, 0)
    let before := ((order.filter (·.2 == wh.2)).takeWhile (·.1 != i)).map
      fun ih => (dims.getD ih.1 (0, 0)).1
    ((groupOf wh.2).drop before.sum).take wh.1

/-- **Merkle extraction.**  The rows at `index` of the matrices of shape `dims` committed
under `root`, read off the forward-first edges of `h` (`none` if no such path). -/
noncomputable def extractRows (h : Hist) (root : Blk) (dims : List (ℕ × ℕ)) (index : ℕ) :
    Option (List (List Fp)) :=
  (mextract h (widthAt dims (mgeom dims).2.1) root (mshape dims index)).map
    fun r => assemble dims r.1 r.2

/-- The rows of an opening, as field elements. -/
def rowsF (rows : Array (Array FE)) : List (List Fp) := rows.toList.map fun r => r.toList.map FE.toF

/-- The shape `(width, height)` of each matrix, the width read off its first row. -/
def matDims (mats : List (Array (Array FE))) : List (ℕ × ℕ) :=
  mats.map fun m => ((m.getD 0 #[]).size, m.size)

/-- The rows of `mats` at leaf `index` of their mixed-height tree: for a matrix of height
`h`, its row `index / (maxH / h)`. -/
def honestRows (mats : List (Array (Array FE))) (index : ℕ) : List (List Fp) :=
  let maxH := (mats.map (·.size)).foldl max 0
  mats.map fun m => (m.getD (index / (maxH / m.size)) #[]).toList.map FE.toF

/-! ## Duplex chains -/

/-- `DChain π xs x bs`: `x` is the input of a duplex call reached from the zero state, after
earlier calls with inputs `xs`; the calls absorbed the blocks `bs` (one per call, oldest
first, each of at most 4 elements). -/
inductive DChain (π : St → St) : List St → St → List (List Fp) → Prop
  | init (b : List Fp) (hb : b.length ≤ 4) : DChain π [] (duplexIn 0 b) [b]
  | step {xs : List St} {x : St} {bs : List (List Fp)} (b : List Fp) (hb : b.length ≤ 4) :
      DChain π xs x bs → DChain π (xs ++ [x]) (duplexIn (π x) b) (bs ++ [b])

/-- The digest `r` is absorbed by the last call of a duplex chain with blocks `bs`: as that
call's whole block, or as the last `j` elements of the previous (full) block followed by the
first `4 − j` of the last block. -/
def DigestIn (r : Blk) (bs : List (List Fp)) : Prop :=
  (∃ bs0, bs = bs0 ++ [List.ofFn r]) ∨
  ∃ bs0 b1 b2 j, bs = bs0 ++ [b1, b2] ∧ b1.length = 4 ∧ 1 ≤ j ∧ j ≤ 3 ∧
    b1.drop (4 - j) ++ b2.take (4 - j) = List.ofFn r

/-! ## Traces -/

/-- The digest `r` is absorbed by a duplex chain of `t` whose last call has input `x'`. -/
def AbsorbedIn (π : Equiv.Perm St) (t : Hist) (r : Blk) (x' : St) : Prop :=
  ∃ xs bs, DChain π xs x' bs ∧ (∀ y ∈ xs ++ [x'], y ∈ t.map inp) ∧ DigestIn r bs


/-- The index of the first entry of `t` whose edge has input `x`. -/
def firstIdx (t : Hist) (x : St) : ℕ := t.findIdx fun e => decide (inp e = x)

/-- The first occurrence of the edge with input `x` is a fresh forward query. -/
def FFirst (t : Hist) (x : St) : Prop :=
  ∃ y, t[firstIdx t x]? = some (.fwd x, y) ∧ Fresh (t.take (firstIdx t x)) (.fwd x)

/-- The words of a digest, as a block of field elements. -/
def digestBlk (d : Digest) : Blk := ![d.1.toF, d.2.1.toF, d.2.2.1.toF, d.2.2.2.toF]

end Verifier.Hash
