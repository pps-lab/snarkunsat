import Verifier.Proof.Hash.Defs

/-!
# Hash structures in the ideal permutation model, generic in the rate: definitions

`Proof/Hash/Defs.lean`, generalized from rate 4 / width 8 to rate `w` / width `2w`
(`StW w = Fp^(w+w)`: the rate `x[0..w)`, then the capacity `x[w..2w)`; digests are rate-sized
blocks `Blk w`).  The v4 verifier is the instance `w = 6`.  See
`V4/Proof/Hash/Interface.lean` for the argument.

* blocks: `lo x`, `hi x`, `cat l r`, `off j` (the block `(j, 0, …, 0)`), `window j xc x'`
  (the last `j` rate cells of `xc` then the first `w − j` rate cells of `x'`);
* field-level hash computations: `duplexIn`, `stepK`; the padding-free sponge on the input
  split into rate-sized blocks (`chunk`, `spongeRun`, `spongeIns`, `spongeF`); the truncated
  permutation `comp`; Merkle paths `mroot`, `mcalls`;
* the collision bad set `collBad` (targets: `2w + 1` offsets, `w − 1` windows per duplex
  step);
* forward-first edges and the searches over them; transcript reconstruction
  (`absorbedBlocks`, `absorbedOf`); Merkle extraction (`unsponge`, `mextract`,
  `extractRows`).  The width-independent Merkle geometry (`mgeom`, `widthAt`, `mshape`,
  `assemble`, `rowsF`, `matDims`, `honestRows`) is that of `Proof/Hash/Defs.lean`.
-/

namespace Verifier.HashW

open OracleComp
open Verifier.Hash (mgeom widthAt mshape assemble)

/-- The rate is positive, and small compared with `p` (so that `k ≤ w` is read back from
`(k : Fp)`). -/
class Rate (w : ℕ) : Prop where
  pos : 0 < w
  small : w ≤ 2 ^ 32

instance : Rate 6 := ⟨by norm_num, by norm_num⟩

/-! ## States and blocks -/

/-- A state of width `2w`: the rate `x[0..w)`, then the capacity `x[w..2w)`. -/
abbrev StW (w : ℕ) : Type := Fin (w + w) → Fp

/-- A `w`-element block: a digest, or half a state. -/
abbrev Blk (w : ℕ) : Type := Fin w → Fp

/-- A history of oracle queries with their answers (`OracleComp.trace`). -/
abbrev Hist (w : ℕ) : Type := List (Query (StW w) × StW w)

variable {w : ℕ}

/-- The rate half `s[0..w)` of a state. -/
def lo (x : StW w) : Blk w := fun i => x (Fin.castAdd w i)

/-- The capacity half `s[w..2w)` of a state. -/
def hi (x : StW w) : Blk w := fun i => x (Fin.natAdd w i)

/-- `lo` (`false`) or `hi` (`true`). -/
def half : Bool → StW w → Blk w
  | false, x => lo x
  | true, x => hi x

/-- `l ‖ r`, the input of `compress l r`. -/
def cat (l r : Blk w) : StW w := Fin.append l r

/-- The block `(j, 0, …, 0)`: the duplex challenger adds the number of absorbed inputs to
`s[w]`. -/
def off (j : ℤ) : Blk w := fun i => if i.val = 0 then (j : Fp) else 0

/-- The last `j` rate cells of `xc`, then the first `w − j` rate cells of `x'`: a digest
absorbed across two consecutive duplex calls. -/
def window (j : ℕ) (xc x' : StW w) : Blk w := fun i =>
  if h : i.val < j then xc ⟨w - j + i.val, by omega⟩ else x' ⟨i.val - j, by omega⟩

/-- The input of an edge revealed by a trace entry. -/
def inp (e : Query (StW w) × StW w) : StW w := (edgeOf e.1 e.2).1

/-- The output of an edge revealed by a trace entry. -/
def out (e : Query (StW w) × StW w) : StW w := (edgeOf e.1 e.2).2

/-- The state a query names (its input if forward, its output if inverse). -/
def known : Query (StW w) → StW w
  | .fwd x => x
  | .inv y => y

/-! ## Field-level hash computations -/

/-- Overwrite the first `b.length` cells of `s` with `b`. -/
def setRate (s : StW w) (b : List Fp) : StW w :=
  fun i => if i.val < b.length then b.getD i.val 0 else s i

/-- The input of a duplex call that absorbs the block `b` (`0 ≤ b.length ≤ w`) from the
state `s`: with `k = b.length > 0`, the rate is overwritten by `b` and zeros and
`s[w] += k`; with `k = 0` the state is permuted as it is. -/
def duplexIn (s : StW w) (b : List Fp) : StW w :=
  if b = [] then s else fun i =>
    if i.val < b.length then b.getD i.val 0
    else if i.val < w then 0
    else if i.val = w then s i + (b.length : Fp)
    else s i

/-- The first capacity cell `s[w]` (`0` if `w = 0`). -/
def cap0 (x : StW w) : Fp := if h : 0 < w then x ⟨w, by omega⟩ else 0

/-- `some k` iff `x` is the input of a duplex call absorbing `k ≤ w` elements from `s`. -/
def stepK (s x : StW w) : Option ℕ :=
  if (cap0 x - cap0 s).val ≤ w ∧
      x = duplexIn s ((List.ofFn (lo x)).take (cap0 x - cap0 s).val) then
    some (cap0 x - cap0 s).val
  else none

set_option linter.unusedVariables false in
/-- Split a list into blocks of `w > 0` elements; the last block may be shorter
(`V4.chunks`). -/
def chunk {α : Type} (w : ℕ) (l : List α) : List (List α) :=
  if h : w = 0 ∨ l = [] then [] else l.take w :: chunk w (l.drop w)
termination_by l.length
decreasing_by
  simp only [not_or] at h
  have : l.length ≠ 0 := by simpa using h.2
  simp only [List.length_drop]; omega

/-- The inputs of the sponge calls absorbing the blocks `bs` from the state `s`: each call
overwrites the first cells of the previous output with its block. -/
def spongeIns (π : StW w → StW w) (s : StW w) : List (List Fp) → List (StW w)
  | [] => []
  | b :: bs => setRate s b :: spongeIns π (π (setRate s b)) bs

/-- The state after the sponge absorbs the blocks `bs` from `s`. -/
def spongeRun (π : StW w → StW w) (s : StW w) : List (List Fp) → StW w
  | [] => s
  | b :: bs => spongeRun π (π (setRate s b)) bs

/-- The padding-free sponge hash of `xs` (`PaddingFreeSponge<Perm, 2w, w, w>`): absorb the
rate-sized blocks of `xs` from the zero state, output the rate. -/
def spongeF (π : StW w → StW w) (xs : List Fp) : Blk w := lo (spongeRun π 0 (chunk w xs))

/-- `compress l r = (π (l ‖ r))[0..w)`. -/
def comp (π : StW w → StW w) (l r : Blk w) : Blk w := lo (π (cat l r))

/-- One level of a Merkle path, from the top: the index bit (`true`: the node is the right
child), the sibling digest, and the rows injected at this level (`none` if no matrix has
this height). -/
abbrev MStep (w : ℕ) : Type := Bool × Blk w × Option (List Fp)

/-- The root a Merkle path computes (top-down list of levels). -/
def mroot (π : StW w → StW w) (G0 : List Fp) : List (MStep w) → Blk w
  | [] => spongeF π G0
  | (b, s, g) :: ss =>
    let d := mroot π G0 ss
    let c := if b then comp π s d else comp π d s
    match g with
    | none => c
    | some G => comp π c (spongeF π G)

/-- The permutation inputs `mroot` uses, bottom-up. -/
def mcalls (π : StW w → StW w) (G0 : List Fp) : List (MStep w) → List (StW w)
  | [] => spongeIns π 0 (chunk w G0)
  | (b, s, g) :: ss =>
    let d := mroot π G0 ss
    let x := if b then cat s d else cat d s
    mcalls π G0 ss ++ x ::
      match g with
      | none => []
      | some G => spongeIns π 0 (chunk w G) ++ [cat (lo (π x)) (spongeF π G)]

/-! ## Forward-first edges and searches -/

open Classical in
/-- Entry `i` of `h`, if it is a forward query on a state never queried before: its edge. -/
noncomputable def ffEdge (h : Hist w) (i : ℕ) : Option (StW w × StW w) :=
  match h[i]? with
  | some (.fwd x, y) => if Fresh (h.take i) (.fwd x) then some (x, y) else none
  | _ => none

open Classical in
/-- The earliest forward-first edge of `h` satisfying `P`, with its index. -/
noncomputable def findFF (h : Hist w) (P : StW w × StW w → Prop) :
    Option (ℕ × StW w × StW w) :=
  (List.range h.length).findSome? fun i =>
    (ffEdge h i).bind fun e => if P e then some (i, e) else none

/-- The earliest forward-first edge of `h` whose output's half `s` is `b`. -/
noncomputable def findOut (h : Hist w) (s : Bool) (b : Blk w) : Option (StW w × StW w) :=
  (findFF h fun e => half s e.2 = b).map (·.2)

/-- The earliest forward-first edge of `h` from whose output `x` is a duplex step. -/
noncomputable def findPred (h : Hist w) (x : StW w) : Option (ℕ × StW w × StW w) :=
  findFF h fun e => (stepK e.2 x).isSome

/-! ## Transcript reconstruction -/

/-- `absorbedBlocks` with explicit fuel. -/
noncomputable def absorbedAux : ℕ → Hist w → StW w → Option (List (List Fp))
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
call whose input is `x` (one block per call, oldest first), read off the history `h`. -/
noncomputable def absorbedBlocks (h : Hist w) (x : StW w) : Option (List (List Fp)) :=
  absorbedAux h.length h x

/-- The sequence of elements absorbed up to and including the duplex call with input `x`. -/
noncomputable def absorbedOf (h : Hist w) (x : StW w) : Option (List Fp) :=
  (absorbedBlocks h x).map List.flatten

/-! ## The collision bad set -/

/-- The states fixed before a query: the one it names and both ends of every earlier edge. -/
def pts (h : Hist w) (q : Query (StW w)) : List (StW w) :=
  known q :: h.flatMap fun e => [inp e, out e]

/-- The fixed blocks: the halves of the fixed states, and the zero block. -/
def blocks (h : Hist w) (q : Query (StW w)) : List (Blk w) :=
  0 :: (pts h q).flatMap fun v => [lo v, hi v]

/-- The fixed windows: for every fixed input `x'` with a forward-first duplex predecessor
`xc` in `h`, the digests absorbed across `xc` and `x'` (`window j`, `1 ≤ j < w`). -/
noncomputable def windows (h : Hist w) (q : Query (StW w)) : List (Blk w) :=
  (known q :: h.map inp).flatMap fun x' =>
    match findPred h x' with
    | some (_, xc, _) => (List.range (w - 1)).map fun j => window (j + 1) xc x'
    | none => []

/-- The offsets `−w, …, w`. -/
def offsets (w : ℕ) : List ℤ := (List.range (2 * w + 1)).map fun i : ℕ => (i : ℤ) - (w : ℤ)

/-- The targets `(s, b)`: an answer is bad when its half `s` is `b`. -/
noncomputable def targets (h : Hist w) (q : Query (StW w)) : List (Bool × Blk w) :=
  ((offsets w).flatMap fun j => (blocks h q).flatMap fun b =>
      [(false, b + off j), (true, b + off j)])
    ++ (windows h q).map fun v => (false, v)

/-- The states whose half `s` is `b`. -/
def halfSet (s : Bool) (b : Blk w) : Finset (StW w) :=
  Finset.univ.filter fun a => half s a = b

/-- **The collision bad set.**  A fresh answer is bad when one of its halves equals a fixed
block shifted by `(j, 0, …, 0)`, `|j| ≤ w`, or its rate equals a fixed window. -/
noncomputable def collBad : BadSet (StW w) := fun h q =>
  (targets h q).toFinset.biUnion fun sb => halfSet sb.1 sb.2

/-- No fresh answer of `t` is a collision. -/
def NoColl (t : Hist w) : Prop := ¬ HitsBad collBad t

/-! ## Merkle extraction -/

/-- Walk a sponge chain back from the call with input `x`, `n` more calls, to an input with
zero capacity: the inputs, first call first. -/
noncomputable def spongeBack (h : Hist w) : ℕ → StW w → Option (List (StW w))
  | 0, x => if hi x = 0 then some [x] else none
  | n + 1, x => (findOut h true (hi x)).bind fun e => (spongeBack h n e.1).map (· ++ [x])

/-- The number of sponge calls absorbing `n` elements: `⌈n / w⌉`. -/
def nCalls (w n : ℕ) : ℕ := (n + w - 1) / w

/-- The `n` elements absorbed by a forward sponge chain of `h` with digest `d`. -/
noncomputable def unsponge (h : Hist w) (d : Blk w) (n : ℕ) : Option (List Fp) :=
  if n = 0 then (if d = 0 then some [] else none) else
    (findOut h false d).bind fun e => (spongeBack h (nCalls w n - 1) e.1).map
      fun xs => (xs.flatMap fun x => List.ofFn (lo x)).take n

/-- One level of extraction, the injection: if rows of width `n` are injected at this level,
the node `d` is `compress(c, hash(rows))`; return `c` and the rows. -/
noncomputable def injStep (h : Hist w) (d : Blk w) :
    Option ℕ → Option (Blk w × Option (List Fp))
  | none => some (d, none)
  | some n => (findOut h false d).bind fun e =>
    (unsponge h (hi e.1) n).map fun G => (lo e.1, some G)

/-- Extract a Merkle path from its root, top-down: the leaf rows (`w0` elements) and the
rows injected at each level. -/
noncomputable def mextract (h : Hist w) (w0 : ℕ) :
    Blk w → List (Bool × Option ℕ) → Option (List Fp × List (Option (List Fp)))
  | d, [] => (unsponge h d w0).map fun G => (G, [])
  | d, (b, gw) :: shape => (injStep h d gw).bind fun cg => (findOut h false cg.1).bind fun e =>
    (mextract h w0 (if b then hi e.1 else lo e.1) shape).map fun r => (r.1, cg.2 :: r.2)

/-- **Merkle extraction.**  The rows at `index` of the matrices of shape `dims` committed
under `root`, read off the forward-first edges of `h` (`none` if no such path). -/
noncomputable def extractRows (h : Hist w) (root : Blk w) (dims : List (ℕ × ℕ)) (index : ℕ) :
    Option (List (List Fp)) :=
  (mextract h (widthAt dims (mgeom dims).2.1) root (mshape dims index)).map
    fun r => assemble dims r.1 r.2

/-! ## Duplex chains -/

/-- `DChain π xs x bs`: `x` is the input of a duplex call reached from the zero state, after
earlier calls with inputs `xs`; the calls absorbed the blocks `bs` (one per call, oldest
first, each of at most `w` elements). -/
inductive DChain (π : StW w → StW w) : List (StW w) → StW w → List (List Fp) → Prop
  | init (b : List Fp) (hb : b.length ≤ w) : DChain π [] (duplexIn 0 b) [b]
  | step {xs : List (StW w)} {x : StW w} {bs : List (List Fp)} (b : List Fp)
      (hb : b.length ≤ w) :
      DChain π xs x bs → DChain π (xs ++ [x]) (duplexIn (π x) b) (bs ++ [b])

/-- The digest `r` is absorbed by the last call of a duplex chain with blocks `bs`: as that
call's whole block, or as the last `j` elements of the previous (full) block followed by the
first `w − j` of the last block. -/
def DigestIn (r : Blk w) (bs : List (List Fp)) : Prop :=
  (∃ bs0, bs = bs0 ++ [List.ofFn r]) ∨
  ∃ bs0 b1 b2 j, bs = bs0 ++ [b1, b2] ∧ b1.length = w ∧ 1 ≤ j ∧ j < w ∧
    b1.drop (w - j) ++ b2.take (w - j) = List.ofFn r

/-! ## Traces -/

/-- The digest `r` is absorbed by a duplex chain of `t` whose last call has input `x'`. -/
def AbsorbedIn (π : Equiv.Perm (StW w)) (t : Hist w) (r : Blk w) (x' : StW w) : Prop :=
  ∃ xs bs, DChain π xs x' bs ∧ (∀ y ∈ xs ++ [x'], y ∈ t.map inp) ∧ DigestIn r bs

/-- The index of the first entry of `t` whose edge has input `x`. -/
def firstIdx (t : Hist w) (x : StW w) : ℕ := t.findIdx fun e => decide (inp e = x)

/-- The first occurrence of the edge with input `x` is a fresh forward query. -/
def FFirst (t : Hist w) (x : StW w) : Prop :=
  ∃ y, t[firstIdx t x]? = some (.fwd x, y) ∧ Fresh (t.take (firstIdx t x)) (.fwd x)

end Verifier.HashW
