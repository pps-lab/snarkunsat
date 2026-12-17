import Verifier.V4.Proof.Ipm.Data
import Verifier.V4.Proof.Zk.Model

/-!
# What a history determines, ZK layout (definitions only)

The ZK analogue of `V4/Proof/Ipm/Data.lean`: the generic half (`rd`, `blkAt`, `efAt`,
`chalOf`, `chalWord`, `outAt`, `rootIdx`, `extractC`, `leafRow`, `committedAt`, `decCol`,
`decAt`, `termsK`, `opsK`) is imported; the layout of the ZK transcripts
(`zkObserveBinding`, `zkSharedTranscript`, `zkBatchTranscript`, `zkPcsVerify`) is new.

## The transcripts, element by element (every commitment one root, `zkCommitsOK`)

A ZK **binding** of `k` instances (`k = 5` in shard `0`, `4` elsewhere) is `bindLenZk k`
elements: `k` (`[0, 3)`); per instance `db, db − 1, width, 4` (`db_i` at `3 + 12i`); the
main root (at `3 + 12k`); the public values, elements only (`id_start, is_final`,
`id_start`, `id_start`: 4, at `9 + 12k`; no `id_end`); the `k` preprocessed
widths; the preprocessed root `com_F` (at `13 + 15k`) in shard `0` only.  Shard 0: `94`;
others: `73`.

* The **cross-shard transcript**: the tag (at `0`), the shard count (at `3`), the bindings;
  then `α_L, β_L, γ` (nine samples).
* A **batch transcript**: its binding (`B`), `α_L, β_L, γ` (9, at `B`), the permutation root
  (at `B + 9`), the `k` terminals (at `B + 15 + 3i`) — `α` (`lenAlphaZk`) — the quotient root
  (at `lenAlphaZk`), the randomization root (at `lenAlphaZk + 6`) — `ζ` (`lenZetaZk =
  lenAlphaZk + 12`) — the claimed values with the hidden openings merged (`cObsZk`) — FRI's
  `α` (`lenFriZk`) — then the FRI transcript of the non-ZK verifier.
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.Fri Verifier.V4.Fri
open Verifier.V4.Ipm Finset Polynomial Soundness.Model OracleComp Verifier Verifier.V4

noncomputable section

/-! ## Positions -/

/-- The length of a ZK binding of `k` instances (with `com_F` when `k = 5`). -/
def bindLenZk (k : ℕ) : ℕ := 13 + 15 * k + (if k = 5 then 6 else 0)

/-- The offsets of `n` consecutive ZK bindings starting at `o`. -/
def bindOffsZk (A : List Fp) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, o => o :: bindOffsZk A n (o + bindLenZk (rd A o).val)

/-- The offset just past `n` ZK bindings starting at `o`. -/
def bindEndZk (A : List Fp) : ℕ → ℕ → ℕ
  | 0, o => o
  | n + 1, o => bindEndZk A n (o + bindLenZk (rd A o).val)

/-- The extended `degree_bits` of the binding at `o`. -/
def bDbZk (A : List Fp) (o i : ℕ) : ℕ := if i < bK A o then (rd A (o + 3 + 12 * i)).val else 0

/-- The main root of the binding at `o`. -/
def bMainZk (A : List Fp) (o : ℕ) : Blk 6 := blkAt A (o + 3 + 12 * bK A o)

/-- The preprocessed root (`com_F`) of the binding at `o` (shard `0`). -/
def bPreZk (A : List Fp) (o : ℕ) : Blk 6 := blkAt A (o + 13 + 15 * bK A o)

/-- The public values of a ZK shard's instances: line tables `[s, f]`, `[s]`, `[s]` (`s` the
shard's base, `0` in shard `0`); T_input and T_range none. -/
def pubsOfZk (w : Bool) (s f : Fp) (i : ℕ) : List Fp :=
  (if w then [[], [s, f], [s], [s], []] else [[s, f], [s], [s], []]).getD i []

/-- The public values of the binding at `o`. -/
def bPubZk (A : List Fp) (o : ℕ) : ℕ → List Fp :=
  pubsOfZk (bW A o) (rd A (o + 9 + 12 * bK A o)) (rd A (o + 10 + 12 * bK A o))

/-- The shape of the ZK shard of the binding at `o`: base log-heights `db − 1`. -/
def bShapeZk (A : List Fp) (o : ℕ) : ShardShape :=
  ⟨zkShardAirs (bW A o), fun i => bDbZk A o i - 1, bPubZk A o⟩

/-- The number of absorbed claimed-value elements of a ZK shard (three per value; every
point's values followed by its `4` hidden values): random (`3` at `ζ`), main (two points),
quotient (`4` chunks of `3`, at `ζ`), preprocessed (two points, if any), permutation (two
points). -/
def cObsZk (w : Bool) : ℕ :=
  ∑ i ∈ range (zkShardAirs w).length,
    let a := (zkShardAirs w).getD i default
    3 * ((3 + 4) + 2 * (a.mainWidth + 4) + zkNumChunks * (3 + 4) +
      (if a.preWidth = 0 then 0 else 2 * (a.preWidth + 4)) + 2 * (permWidth a + 4))

/-- Absorbed length when a ZK batch transcript samples `α`. -/
def lenAlphaZk (k : ℕ) : ℕ := bindLenZk k + 15 + 3 * k

/-- … `ζ` (after the quotient and randomization roots). -/
def lenZetaZk (k : ℕ) : ℕ := lenAlphaZk k + 12

/-- … FRI's batching challenge. -/
def lenFriZk (k : ℕ) : ℕ := lenZetaZk k + cObsZk (k == 5)

/-! ## Committed data under the hiding MMCS, extracted at the root's creation

A hiding leaf is `row ‖ salt` (`hidingMerkleVerify`: widths `+ saltElems`); the extraction reads
the salted tree and keeps each matrix's first `width` cells. -/

/-- The salted dimensions of a commitment's matrices. -/
def saltDims (dims : List (ℕ × ℕ)) : List (ℕ × ℕ) := dims.map fun d => (d.1 + saltElems, d.2)

/-- Row `j` of matrix `b` of input commitment `a`, salt dropped. -/
def inputAtZk (h : Hist 6) (OC : List RoundClaim) (roots : ℕ → Blk 6) (a b j : ℕ) : List Fp :=
  let rnd := OC.getD a default
  (leafRow h (roots a) (saltDims (dimsOf rnd))
    (maxLhOf rnd - lhOf (rnd.mats.getD b default)) b j).take ((dimsOf rnd).getD b (0, 0)).1

/-- Leaf `j` of a hiding commit-phase tree, salt dropped. -/
def friAtZk (h : Hist 6) (root : Blk 6) (la n j : ℕ) : List Fp :=
  (((extractC h root [(3 * 2 ^ la + saltElems, 2 ^ n)] j).getD []).getD 0 []).take (3 * 2 ^ la)

/-- **The committed contents under the hiding MMCS** extracted from `h` (as `committedAt`). -/
def committedAtZk (h : Hist 6) (OC : List RoundClaim) (roots : ℕ → Blk 6)
    (froots : ℕ → Blk 6) (las hts : ℕ → ℕ) : Committed :=
  ⟨inputAtZk h OC roots, fun r j => friAtZk h (froots r) (las r) (hts (r + 1)) j⟩

/-! ## Committed polynomials -/

/-- The round of each kind in `zkOpeningClaims` order: random `0`, main `1`, quotient `2`,
preprocessed `3` (shard `0`), permutation `3` or `4`. -/
def permRoundZk (w : Bool) : ℕ := if w then 4 else 3

/-- **The committed polynomials of a ZK shard**: the canonical decodings of the committed
columns at the LDE log-height `db + 1` (`db` extended).  The preprocessed round (shard `0`)
has one matrix, instance `0`'s; the random round is never read. -/
def oraclesOfZk (C : Committed) (w : Bool) (db : ℕ → ℕ) : Oracles where
  main i c := decAt C 1 i c (db i + 1)
  pre i c := if w then decAt C 3 i c (db i + 1) else 0
  perm i k := decAt C (permRoundZk w) i k (db i + 1)
  quot i ch k := decAt C 2 (zkNumChunks * i + ch) k (db i + 1)

/-! ## The claims of an absorbed shape -/

/-- An instance's openings of the checked ZK sizes. -/
def skelInstZk (a : Air) : InstanceOpenings :=
  { base := { traceLocal := zerosEF a.mainWidth, traceNext := some (zerosEF a.mainWidth),
              preprocessedLocal := if a.preWidth = 0 then none else some (zerosEF a.preWidth),
              preprocessedNext := if a.preWidth = 0 then none else some (zerosEF a.preWidth),
              quotientChunks := Array.replicate zkNumChunks (zerosEF 3),
              random := some (zerosEF 3) },
    permutationLocal := zerosEF (permWidth a), permutationNext := zerosEF (permWidth a) }

/-- A ZK shard with `withInput = w`, extended log-heights `db`, the checked sizes. -/
def skelShardZk (w : Bool) (db : ℕ → ℕ) : ZkShard :=
  { spec := ⟨0, false, w⟩
    proof := { mainCommit := #[], permutationCommit := none, quotientCommit := #[],
               randomCommit := none,
               instances := ((List.range (zkShardAirs w).length).map fun i =>
                 skelInstZk ((zkShardAirs w).getD i default)).toArray,
               hiddenOpenings := ((hiddenShape (zkShardAirs w)).map fun rnd =>
                 (rnd.map fun n => Array.replicate n (zerosEF numRandomCodewords)).toArray).toArray,
               openingProof := default, lookupTerminals := #[],
               degreeBits := ((List.range (zkShardAirs w).length).map db).toArray }
    preRoot := if w then some default else none }

/-- The claims of the absorbed shape, hidden values merged (`HidingFriPcs::verify`). -/
def skelClaimsZk (w : Bool) (db : ℕ → ℕ) (zeta : EF3) : List RoundClaim :=
  (mergeHidden (zkOpeningClaims (skelShardZk w db) zeta)
    (skelShardZk w db).proof.hiddenOpenings).getD []

/-! ## The data of a ZK batch transcript -/

/-- The data a ZK batch transcript's absorbed blocks fix, given the history. -/
structure BatchDataZk where
  w : Bool
  k : ℕ
  /-- the shape (base log-heights) -/
  S : ShardShape
  /-- the extended log-heights -/
  db : ℕ → ℕ
  aL : K3
  bL : K3
  gamma : K3
  tau : ℕ → K3
  zeta : EF3
  /-- the merged claims of the shape at `ζ` -/
  OC : List RoundClaim
  /-- the input roots, in claim order -/
  roots : ℕ → Blk 6
  vals : List Fp

/-- **The ZK batch data** of the absorbed blocks `bs` given `h`. -/
def batchDataZk (h : Hist 6) (bs : List (List Fp)) : BatchDataZk :=
  let A := bs.flatten
  let k := bK A 0
  let w := bW A 0
  let B := bindLenZk k
  let zeta := chalWord (outAt h bs (lenZetaZk k))
  { w := w, k := k, S := bShapeZk A 0, db := bDbZk A 0
    aL := efAt A B, bL := efAt A (B + 3), gamma := efAt A (B + 6)
    tau := fun i => if i < k then efAt A (B + 15 + 3 * i) else 0
    zeta := zeta
    OC := skelClaimsZk w (bDbZk A 0) zeta
    roots := fun a => if a = 0 then blkAt A (lenAlphaZk k + 6) else if a = 1 then bMainZk A 0
      else if a = 2 then blkAt A (lenAlphaZk k)
      else if a = 3 ∧ w then bPreZk A 0 else blkAt A (B + 9)
    vals := (A.drop (lenZetaZk k)).take (cObsZk w) }

/-- The committed contents of the input commitments. -/
def BatchDataZk.C (D : BatchDataZk) (h : Hist 6) : Committed :=
  committedAtZk h D.OC D.roots (fun _ => 0) (fun _ => 0) (fun _ => 0)

/-- The committed polynomials. -/
def BatchDataZk.O (D : BatchDataZk) (h : Hist 6) : Oracles := oraclesOfZk (D.C h) D.w D.db

/-- The openings of the PCS check, with commit-phase data `C`. -/
def BatchDataZk.ops (D : BatchDataZk) (C : Committed) : Openings K3 :=
  opsK (termsK (termList D.OC) D.vals) C

/-- The FRI batching challenge. -/
def friAlphaZk (h : Hist 6) (bs : List (List Fp)) : K3 :=
  chalOf (outAt h bs (lenFriZk (bK bs.flatten 0)))

/-- The number of commit-phase rounds named by a proof-of-work call's absorbed length. -/
def roundsOfZk (A : List Fp) : ℕ := (A.length - lenFriZk (bK A 0) - 4) / 7

/-- The log-arities. -/
def lasOfZk (A : List Fp) (r : ℕ) : ℕ := (rd A (lenFriZk (bK A 0) + 6 * roundsOfZk A + 3 + r)).val

/-- The commit-phase root of round `r`. -/
def friRootAtZk (A : List Fp) (r : ℕ) : Blk 6 := blkAt A (lenFriZk (bK A 0) + 6 * r)

/-- **The FRI layer's PCS object the history fixes at a ZK proof-of-work call.** -/
def pcsAtZk (h : Hist 6) (bs : List (List Fp)) : Pcs K3 :=
  let A := bs.flatten
  let D := batchDataZk h bs
  let R := roundsOfZk A
  let la : ℕ → ℕ := fun r => if r < R then lasOfZk A r else 0
  let L := (∑ r ∈ range R, la r) + logBlowup
  let ht : ℕ → ℕ := fun r => L - ∑ t ∈ range r, la t
  let C := committedAtZk h D.OC D.roots (friRootAtZk A) la ht
  let alpha := friAlphaZk h bs
  { run :=
      { L := L
        R := R
        la := la
        g := fun r => readG (C.fri r) (ht r) (la r)
        beta := fun r => chalOf (outAt h bs (lenFriZk D.k + 6 * (r + 1)))
        final := efAt A (lenFriZk D.k + 6 * R)
        input := fun hh => (D.ops C).batched (ι3 7) alpha hh }
    op := D.ops C
    shift := ι3 7
    H := heightsOf D.OC
    alpha := alpha }

/-! ## The data of the ZK cross-shard transcript -/

/-- The offset of shard `j`'s binding in the cross-shard transcript. -/
def sharedOffZk (A : List Fp) (j : ℕ) : ℕ := (bindOffsZk A (sharedN A) 6).getD j 0

/-- The committed polynomials of shard `j` of the cross-shard transcript (main and
preprocessed columns: all the shared round reads). -/
def sharedOZk (h : Hist 6) (A : List Fp) (j : ℕ) : Oracles :=
  let o := sharedOffZk A j
  let OC := skelClaimsZk (bW A o) (bDbZk A o) EF3.zero
  oraclesOfZk (committedAtZk h OC (fun a => if a = 1 then bMainZk A o else bPreZk A o)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)) (bW A o) (bDbZk A o)

end

end Verifier.V4.Zk
