import Verifier.V4.Proof.Pcs.Main
import Verifier.V4.Proof.Counting
import Verifier.V4.Proof.Hash.Interface
import Verifier.V4.Proof.Ipm.Chains

/-!
# What a history determines: the data of each challenge round (sharded v4)

In the ideal permutation model a challenge is read from the outputs of a fresh forward call
`x` of a duplex chain; the history `h` before that call, and the blocks `bs` the chain
absorbed (`absorbedBlocks h x`), determine everything the challenge's round depends on.
This file reads that data off `(h, bs)`.

## The transcripts, element by element (every commitment one root, `commitsOK`)

`observeUsize v` absorbs `[v, 0, 0]`; a digest `6` elements; an extension element its
`3` coefficients.  A shard's **binding** (`observeBinding`, `k = 5` instances in shard `0`,
`4` elsewhere) is `bindLen k = 22 + 15k` elements: `k` (at `0`); per instance `db, db, width,
chunks` (`db_i` at `3 + 12i`); the main root (at `3 + 12k`); the public values `[s, e, f],
[s, e], [s, e]` (at `9 + 12k`, preceded in shard `0` by the input table's empty list); the
`k` preprocessed widths; the preprocessed root (at `16 + 15k`).

* The **cross-shard transcript**: the tag (`shardTag`, at `0`), the shard count `n` (at `3`),
  then the `n` bindings; then `(α_L, β_L)` (six samples: one call `π x`, the whole rate).
* A **batch transcript** (one per shard): its binding (`B = bindLen k` elements), the shared
  pair (`6`, at `B`), the permutation root (at `B + 6`), the `k` terminals (at
  `B + 12 + 3i`) — `α` (absorbed length `lenAlpha k = 34 + 18k`) — the quotient root — `ζ`
  (`lenZeta k = lenAlpha k + 6`) — the claimed evaluations (`cObs k` elements, three per
  (column, point) term) — FRI's `α` (`lenFri k = lenZeta k + cObs k`) — per commit-phase
  round `r` its root (at `lenFri k + 6r`) and `β_r` (`lenFri k + 6(r + 1)`) — the final
  polynomial (`3`), the `R` log-arities, the proof-of-work witness — the query phase
  (`lenFri k + 7R + 4`).

The first absorbed element (`shardTag` vs `4`/`5`) tells the two kinds apart, and the absorbed
length names the round.

## Data

* earlier challenges: `outAt h bs n`, the output of the chain's call whose absorbed prefix has
  `n` elements (each output looked up in `h`), read as `chalOf`;
* committed contents: Merkle extraction at the root's **creation** (`extractC`: the history up
  to the first forward-first call whose output rate is the root), so that every round reads the
  same rows; `leafRow`, `inputAt`, `friAt`, `committedAt`;
* committed polynomials: canonical unique decodings (`decCol`, `oraclesOf`) — the polynomials
  of degree `≤ 2^{h−1}` agreeing with the column on more than `3/4` of its domain;
* claims: the verifier's claims for the absorbed shape (`skelClaims`), with the absorbed claimed
  values (`termsK`, `opsK`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.Fri Verifier.V4.Fri
open Finset Polynomial Soundness.Model OracleComp

/-! ## Reading absorbed lists -/

/-- Element `k` of an absorbed list. -/
def rd (A : List Fp) (k : ℕ) : Fp := A.getD k 0

/-- The digest absorbed at positions `k, …, k + 5`. -/
def blkAt (A : List Fp) (k : ℕ) : Blk 6 := fun i => rd A (k + i)

/-- The extension element absorbed at positions `k, k + 1, k + 2`. -/
noncomputable def efAt (A : List Fp) (k : ℕ) : K3 := ofCoeffs3 fun i => rd A (k + i)

/-- The extension element sampled first from a fresh output `y`: cells `5, 4, 3`. -/
noncomputable def chalOf (y : St12) : K3 := ofCoeffs3 ![y 5, y 4, y 3]

/-- The same element as the words the challenger returns. -/
def chalWord (y : St12) : EF3 :=
  ⟨FE.ofF (y 5), FE.ofF (y 4), FE.ofF (y 3)⟩

/-! ## Positions -/

/-- The length of a binding of `k` instances. -/
def bindLen (k : ℕ) : ℕ := 22 + 15 * k

/-- The offsets of `n` consecutive bindings starting at `o`, each of the length its first
element names. -/
def bindOffs (A : List Fp) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, o => o :: bindOffs A n (o + bindLen (rd A o).val)

/-- The offset just past `n` bindings starting at `o`. -/
def bindEnd (A : List Fp) : ℕ → ℕ → ℕ
  | 0, o => o
  | n + 1, o => bindEnd A n (o + bindLen (rd A o).val)

/-- The number of instances of the binding at `o`. -/
def bK (A : List Fp) (o : ℕ) : ℕ := (rd A o).val

/-- The binding at `o` is shard `0`'s (five instances). -/
def bW (A : List Fp) (o : ℕ) : Bool := bK A o == 5

/-- The log-heights of the binding at `o`. -/
def bDb (A : List Fp) (o i : ℕ) : ℕ := if i < bK A o then (rd A (o + 3 + 12 * i)).val else 0

/-- The main root of the binding at `o`. -/
def bMain (A : List Fp) (o : ℕ) : Blk 6 := blkAt A (o + 3 + 12 * bK A o)

/-- The preprocessed root of the binding at `o`. -/
def bPre (A : List Fp) (o : ℕ) : Blk 6 := blkAt A (o + 16 + 15 * bK A o)

/-- The public values of the shard's instances (`build_pvs`), from `id_start`, `id_end` and the
final flag. -/
def pubsOf (w : Bool) (s e f : Fp) (i : ℕ) : List Fp :=
  (if w then [[], [s, e, f], [s, e], [s, e], []] else [[s, e, f], [s, e], [s, e], []]).getD i []

/-- The public values of the binding at `o`. -/
def bPub (A : List Fp) (o : ℕ) : ℕ → List Fp :=
  pubsOf (bW A o) (rd A (o + 9 + 12 * bK A o)) (rd A (o + 10 + 12 * bK A o))
    (rd A (o + 11 + 12 * bK A o))

/-- The shape of the shard of the binding at `o`. -/
def bShape (A : List Fp) (o : ℕ) : ShardShape := ⟨shardAirs (bW A o), bDb A o, bPub A o⟩

/-- The number of absorbed claimed-evaluation elements of a shard (three per (column, point)
term): main (two points), quotient chunks (three coordinates, one point), preprocessed and
permutation (two points). -/
def cObs (w : Bool) : ℕ :=
  ∑ i ∈ range (shardAirs w).length,
    (6 * ((shardAirs w).getD i default).mainWidth +
      9 * numChunks ((shardAirs w).getD i default) +
      6 * ((shardAirs w).getD i default).preWidth +
      6 * permWidth ((shardAirs w).getD i default))

/-- Absorbed length when a batch transcript samples `α`. -/
def lenAlpha (k : ℕ) : ℕ := 34 + 18 * k

/-- … `ζ`. -/
def lenZeta (k : ℕ) : ℕ := lenAlpha k + 6

/-- … FRI's batching challenge. -/
def lenFri (k : ℕ) : ℕ := lenZeta k + cObs (k == 5)

/-! ## Earlier calls of the chain -/

/-- The output of the call with input `z`, if `h` has one. -/
def outOf (h : Hist 6) (z : St12) : Option St12 :=
  (h.find? fun e => decide (inp e = z)).map out

/-- The output of the last call of the duplex chain absorbing the blocks `bs` from `s`, every
output looked up in `h`. -/
def runH (h : Hist 6) : St12 → List (List Fp) → Option St12
  | s, [] => some s
  | s, b :: bs => (outOf h (duplexIn s b)).bind fun y => runH h y bs

/-- The shortest prefix of the blocks absorbing exactly `n` elements. -/
def prefixWithLen (bs : List (List Fp)) (n : ℕ) : Option (List (List Fp)) :=
  ((List.range (bs.length + 1)).find? fun j => (bs.take j).flatten.length = n).map bs.take

/-- The output of the call of the chain whose absorbed prefix has `n` elements. -/
def outAt (h : Hist 6) (bs : List (List Fp)) (n : ℕ) : St12 :=
  ((prefixWithLen bs n).bind (runH h 0)).getD 0

/-! ## Committed data, extracted at the root's creation -/

/-- The index of the first forward-first call of `h` whose output rate is `root`. -/
noncomputable def rootIdx (h : Hist 6) (root : Blk 6) : Option ℕ :=
  (findFF h fun e => lo e.2 = root).map (·.1)

/-- **Merkle extraction at the root's creation.** -/
noncomputable def extractC (h : Hist 6) (root : Blk 6) (dims : List (ℕ × ℕ)) (idx : ℕ) :
    Option (List (List Fp)) :=
  match rootIdx h root with
  | some i => extractRows (h.take (i + 1)) root dims idx
  | none => none

open Classical in
/-- Row `j` of matrix `b` of a tree with root `root`, a matrix whose rows sit `2^s` leaves
apart: read from the smallest leaf `idx` with `idx >>> s = j` that extracts. -/
noncomputable def leafRow (h : Hist 6) (root : Blk 6) (dims : List (ℕ × ℕ)) (s b j : ℕ) :
    List Fp :=
  if hx : ∃ idx, idx >>> s = j ∧ (extractC h root dims idx).isSome then
    ((extractC h root dims (Nat.find hx)).getD []).getD b []
  else []

/-- Row `j` of matrix `b` of input commitment `a`. -/
noncomputable def inputAt (h : Hist 6) (OC : List RoundClaim) (roots : ℕ → Blk 6) (a b j : ℕ) :
    List Fp :=
  leafRow h (roots a) (dimsOf (OC.getD a default))
    (maxLhOf (OC.getD a default) - lhOf ((OC.getD a default).mats.getD b default)) b j

/-- Leaf `j` of a commit-phase tree of log-arity `la` over a folded domain of log-size `n`. -/
noncomputable def friAt (h : Hist 6) (root : Blk 6) (la n j : ℕ) : List Fp :=
  ((extractC h root [(3 * 2 ^ la, 2 ^ n)] j).getD []).getD 0 []

/-- **The committed contents** extracted from `h`: the input commitments (roots `roots a`, shapes
from the claims `OC`) and the commit-phase trees (roots `froots r`, log-arities `las r`, folded
log-sizes `hts (r + 1)`). -/
noncomputable def committedAt (h : Hist 6) (OC : List RoundClaim) (roots : ℕ → Blk 6)
    (froots : ℕ → Blk 6) (las hts : ℕ → ℕ) : Committed :=
  ⟨inputAt h OC roots, fun r j => friAt h (froots r) (las r) (hts (r + 1)) j⟩

/-! ## Canonical unique decoding -/

/-- `G` decodes the column `f` of LDE log-height `h`: degree `≤ 2^{h−1}`, and agreement with
`f` on `7·T` for a set `T` of more than `3/4` of `H_h`. -/
def Decodes (f : K3 → K3) (h : ℕ) (G : Fp[X]) : Prop :=
  G.natDegree ≤ 2 ^ (h - 1) ∧ ∃ T ⊆ (dom h : Finset K3), 3 * 2 ^ h < 4 * T.card ∧
    ∀ y ∈ T, f (ι3 7 * y) = (G.map ι3).eval (ι3 7 * y)

open Classical in
/-- **The canonical decoding** of a column: the polynomial decoding it, if any, else `0`. -/
noncomputable def decCol (f : K3 → K3) (h : ℕ) : Fp[X] :=
  if hx : ∃ G, Decodes f h G then hx.choose else 0

/-- The positions of the preprocessed matrices: the instances with preprocessed columns. -/
def preIdxW (w : Bool) : List ℕ :=
  (List.range (shardAirs w).length).filter fun i => ((shardAirs w).getD i default).preWidth != 0

/-- The index of instance `i`'s matrix in the preprocessed commitment. -/
def prePosW (w : Bool) (i : ℕ) : ℕ := (preIdxW w).idxOf i

/-- The index of chunk `ch` of instance `i` among the quotient-chunk matrices. -/
def qIdx (w : Bool) (i ch : ℕ) : ℕ :=
  (∑ j ∈ range i, numChunks ((shardAirs w).getD j default)) + ch

/-- Column `c` of matrix `b` of commitment `a`, of LDE log-height `h`, decoded. -/
noncomputable def decAt (C : Committed) (a b c h : ℕ) : Fp[X] :=
  decCol (colFun (C.input a b) h c) h

/-- **The committed polynomials**: the canonical decodings of the committed columns. -/
noncomputable def oraclesOf (C : Committed) (w : Bool) (db : ℕ → ℕ) : Oracles where
  main i c := decAt C 0 i c (db i + 1)
  pre i c := decAt C 2 (prePosW w i) c (db i + 1)
  perm i k := decAt C 3 i k (db i + 1)
  quot i ch k := decAt C 1 (qIdx w i ch) k (db i + 1)

/-! ## The claims of an absorbed shape -/

/-- `n` zeros. -/
def zerosEF (n : ℕ) : Array EF3 := Array.replicate n EF3.zero

/-- An instance's openings of the checked sizes. -/
def skelInst (a : Air) : InstanceOpenings :=
  { base := { traceLocal := zerosEF a.mainWidth, traceNext := some (zerosEF a.mainWidth),
              preprocessedLocal := if a.preWidth = 0 then none else some (zerosEF a.preWidth),
              preprocessedNext := if a.preWidth = 0 then none else some (zerosEF a.preWidth),
              quotientChunks := Array.replicate (numChunks a) (zerosEF 3), random := none },
    permutationLocal := zerosEF (permWidth a), permutationNext := zerosEF (permWidth a) }

/-- A shard with `withInput = w`, log-heights `db` and the checked sizes (every value zero). -/
def skelShard (w : Bool) (db : ℕ → ℕ) : Shard :=
  { spec := ⟨0, 0, false, w⟩
    proof := { mainCommit := #[], permutationCommit := none, quotientCommit := #[],
               randomCommit := none,
               instances := ((List.range (shardAirs w).length).map fun i =>
                 skelInst ((shardAirs w).getD i default)).toArray,
               openingProof := default, lookupTerminals := #[],
               degreeBits := ((List.range (shardAirs w).length).map db).toArray }
    preRoot := default }

/-- The claims of the absorbed shape: the verifier's claims up to the claimed values and the
commitments. -/
def skelClaims (w : Bool) (db : ℕ → ℕ) (zeta : EF3) : List RoundClaim :=
  openingClaims (skelShard w db) zeta

/-- A (column, point) term with its point and value in `K3`. -/
structure TermK where
  a : ℕ
  b : ℕ
  c : ℕ
  lh : ℕ
  z : K3
  v : K3

noncomputable instance : Inhabited TermK := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- The terms of the absorbed shape, with the absorbed values (three elements per term). -/
noncomputable def termsK (ts : List Term) (vals : List Fp) : List TermK :=
  ts.zipIdx.map fun tg => ⟨tg.1.a, tg.1.b, tg.1.c, tg.1.lh, tg.1.z.toK3, efAt vals (3 * tg.2)⟩

/-- The `Fri.Openings` of a list of terms (`openingsOf` is `opsK` of the claims' terms). -/
noncomputable def opsK (ts : List TermK) (C : Committed) : Openings K3 where
  m h := (ts.filter (·.lh == h)).length
  col h k := colFun (C.input ((ts.filter (·.lh == h)).getD k default).a
    ((ts.filter (·.lh == h)).getD k default).b) h ((ts.filter (·.lh == h)).getD k default).c
  z h k := ((ts.filter (·.lh == h)).getD k default).z
  v h k := ((ts.filter (·.lh == h)).getD k default).v

/-! ## The data of a batch transcript -/

/-- The data a batch transcript's absorbed blocks `bs` fix, given the history `h`. -/
structure BatchData where
  /-- shard `0`'s (five instances)? -/
  w : Bool
  /-- the number of instances -/
  k : ℕ
  /-- the shape -/
  S : ShardShape
  /-- the shared pair, as absorbed -/
  aL : K3
  bL : K3
  /-- the terminals, as absorbed -/
  tau : ℕ → K3
  /-- `ζ` (the word sampled from the `ζ` call's output) -/
  zeta : EF3
  /-- the claims of the shape at `ζ` -/
  OC : List RoundClaim
  /-- the input roots, in claim order: main, quotient, preprocessed, permutation -/
  roots : ℕ → Blk 6
  /-- the absorbed claimed values -/
  vals : List Fp

/-- **The batch data** of the absorbed list `A` (blocks `bs`) given `h`. -/
noncomputable def batchData (h : Hist 6) (bs : List (List Fp)) : BatchData :=
  let A := bs.flatten
  let k := bK A 0
  let w := bW A 0
  let B := bindLen k
  let zeta := chalWord (outAt h bs (lenZeta k))
  { w := w, k := k, S := bShape A 0
    aL := efAt A B, bL := efAt A (B + 3)
    tau := fun i => if i < k then efAt A (B + 12 + 3 * i) else 0
    zeta := zeta
    OC := skelClaims w (bDb A 0) zeta
    roots := fun a => if a = 0 then bMain A 0 else if a = 1 then blkAt A (lenAlpha k)
      else if a = 2 then bPre A 0 else blkAt A (B + 6)
    vals := (A.drop (lenZeta k)).take (cObs w) }

/-- The committed contents of the input commitments (no commit-phase trees). -/
noncomputable def BatchData.C (D : BatchData) (h : Hist 6) : Committed :=
  committedAt h D.OC D.roots (fun _ => 0) (fun _ => 0) (fun _ => 0)

/-- The committed polynomials. -/
noncomputable def BatchData.O (D : BatchData) (h : Hist 6) : Oracles :=
  oraclesOf (D.C h) D.w D.S.db

/-- The openings of the PCS check, with commit-phase data `C`. -/
noncomputable def BatchData.ops (D : BatchData) (C : Committed) : Openings K3 :=
  opsK (termsK (termList D.OC) D.vals) C

/-- The FRI batching challenge (read from the output of the call at `lenFri`). -/
noncomputable def friAlpha (h : Hist 6) (bs : List (List Fp)) : K3 :=
  chalOf (outAt h bs (lenFri (bK bs.flatten 0)))

/-- The number of commit-phase rounds named by a proof-of-work call's absorbed length. -/
def roundsOf (A : List Fp) : ℕ := (A.length - lenFri (bK A 0) - 4) / 7

/-- The log-arities (absorbed after the final polynomial). -/
def lasOf (A : List Fp) (r : ℕ) : ℕ := (rd A (lenFri (bK A 0) + 6 * roundsOf A + 3 + r)).val

/-- The commit-phase root of round `r`. -/
def friRootAt (A : List Fp) (r : ℕ) : Blk 6 := blkAt A (lenFri (bK A 0) + 6 * r)

/-- **The `Fri.Pcs` object the history fixes at a proof-of-work call.** -/
noncomputable def pcsAt (h : Hist 6) (bs : List (List Fp)) : Pcs K3 :=
  let A := bs.flatten
  let D := batchData h bs
  let R := roundsOf A
  let la : ℕ → ℕ := fun r => if r < R then lasOf A r else 0
  let L := (∑ r ∈ range R, la r) + logBlowup
  let ht : ℕ → ℕ := fun r => L - ∑ t ∈ range r, la t
  let C := committedAt h D.OC D.roots (friRootAt A) la ht
  let alpha := friAlpha h bs
  { run :=
      { L := L
        R := R
        la := la
        g := fun r => readG (C.fri r) (ht r) (la r)
        beta := fun r => chalOf (outAt h bs (lenFri D.k + 6 * (r + 1)))
        final := efAt A (lenFri D.k + 6 * R)
        input := fun hh => (D.ops C).batched (ι3 7) alpha hh }
    op := D.ops C
    shift := ι3 7
    H := heightsOf D.OC
    alpha := alpha }

/-! ## The data of the cross-shard transcript -/

/-- The shard count of the cross-shard transcript. -/
def sharedN (A : List Fp) : ℕ := (rd A 3).val

/-- The offset of shard `j`'s binding in the cross-shard transcript. -/
def sharedOff (A : List Fp) (j : ℕ) : ℕ := (bindOffs A (sharedN A) 6).getD j 0

/-- The committed polynomials of shard `j` of the cross-shard transcript (main and
preprocessed columns are all that LogUp reads). -/
noncomputable def sharedO (h : Hist 6) (A : List Fp) (j : ℕ) : Oracles :=
  let o := sharedOff A j
  let OC := skelClaims (bW A o) (bDb A o) EF3.zero
  oraclesOf (committedAt h OC (fun a => if a = 0 then bMain A o else bPre A o) (fun _ => 0)
    (fun _ => 0) (fun _ => 0)) (bW A o) (bDb A o)

end Verifier.V4.Ipm
