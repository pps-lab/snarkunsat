import Verifier.V4.Proof.Ipm.Bad
import Verifier.V4.Proof.Zk.Chal3
import Verifier.V4.Proof.Zk.Ipm.Data

/-!
# The bad chains of the sharded ZK verifier (definitions only)

`chainBadZk` is `chainBadV4` (`V4/Proof/Ipm/Bad.lean`) over the ZK layout (`Zk/Ipm/Data.lean`):

* the **cross-shard round** draws `(α_L, β_L, γ)` (nine samples, `chal3Set`, `Zk/Chal3.lean`),
  bad when `SharedRoundGoodZk` fails for the shards the transcript announces;
* a **batch transcript** at `lenAlphaZk` (`α`, `AlphaRoundGoodZk`), `lenZetaZk` (`ζ`,
  `ZetaRoundGoodZk`), `lenFriZk` (FRI's batching, `alphaBadSet`), `lenFriZk + 6(r + 1)`
  (`β_r`, `betaBadSet`); the **query chains** at `lenFriZk + 7R + 4` over `pcsAtZk`.

The guards (`guard1`, `guard3`) and the chain sets are the non-ZK ones and `Zk/Chal3.lean`'s.
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.Fri Verifier.V4.Fri
open Verifier.V4.Ipm Finset Polynomial Soundness.Model OracleComp Verifier Verifier.V4

noncomputable section

open Classical in
/-- The shared round: the triples bad for the `n` shards the ZK cross-shard transcript `A`
announces. -/
def badSharedZk (h : Hist 6) (A : List Fp) : Finset (K3 × K3 × K3) :=
  univ.filter fun x => ¬ SharedRoundGoodZk (sharedN A) (fun j => bShapeZk A (sharedOffZk A j))
    (fun j => (sharedOZk h A j).main) (fun j => (sharedOZk h A j).pre) x.1 x.2.1 x.2.2

open Classical in
/-- A ZK shard's constraint-batching round. -/
def badAlphaZk (h : Hist 6) (bs : List (List Fp)) : Finset K3 :=
  let D := batchDataZk h bs
  univ.filter fun a =>
    ¬ AlphaRoundGoodZk D.S (D.O h).main (D.O h).pre (D.O h).perm D.tau D.aL D.bL D.gamma a

open Classical in
/-- A ZK shard's out-of-domain round (`α` read from the output of the `α` call). -/
def badZetaZk (h : Hist 6) (bs : List (List Fp)) : Finset K3 :=
  let D := batchDataZk h bs
  univ.filter fun z => ¬ ZetaRoundGoodZk D.S (D.O h).main (D.O h).pre (D.O h).perm D.tau
    (D.O h).quot D.aL D.bL D.gamma (chalOf (outAt h bs (lenAlphaZk D.k))) z

/-- FRI's batching round. -/
def badFriAlphaZk (h : Hist 6) (bs : List (List Fp)) : Finset K3 :=
  let D := batchDataZk h bs
  (D.ops (D.C h)).alphaBadSet (ι3 7) (heightsOf D.OC)

/-- FRI's folding round `r`. -/
def badBetaZk (h : Hist 6) (bs : List (List Fp)) (r : ℕ) : Finset K3 :=
  let D := batchDataZk h bs
  betaBadSet (fun n la => readG (fun j => friAtZk h (friRootAtZk bs.flatten r) la (n - la) j) n la)
    (fun hh => (D.ops (D.C h)).batched (ι3 7) (friAlphaZk h bs) hh) (maxHeight D.OC)

/-- `A` is a complete ZK cross-shard transcript: the tag, a shard count, exactly that many
bindings of four or five instances. -/
def IsSharedZk (A : List Fp) : Prop :=
  rd A 0 = (shardTag : Fp) ∧ A.length = bindEndZk A (sharedN A) 6 ∧
    ∀ o ∈ bindOffsZk A (sharedN A) 6, bK A o = 4 ∨ bK A o = 5

open Classical in
/-- **The round chains** of the call with blocks `bs` (ZK). -/
def roundChainsZk (h : Hist 6) (bs : List (List Fp)) : Finset (List St12) :=
  let A := bs.flatten
  if IsSharedZk A then chal3Set (badSharedZk h A)
  else if IsBatch A then
    if A.length = lenAlphaZk (bK A 0) then chal1Set (badAlphaZk h bs)
    else if A.length = lenZetaZk (bK A 0) then chal1Set (badZetaZk h bs)
    else if A.length = lenFriZk (bK A 0) then chal1Set (badFriAlphaZk h bs)
    else if lenFriZk (bK A 0) < A.length ∧ (A.length - lenFriZk (bK A 0)) % 6 = 0 then
      chal1Set (badBetaZk h bs ((A.length - lenFriZk (bK A 0)) / 6 - 1))
    else ∅
  else ∅

open Classical in
/-- **The query chains** of the call with blocks `bs` (ZK). -/
def queryChainsZk (h : Hist 6) (bs : List (List Fp)) : Finset (List St12) :=
  let A := bs.flatten
  if IsBatch A ∧ lenFriZk (bK A 0) + 4 ≤ A.length ∧ (A.length - lenFriZk (bK A 0) - 4) % 7 = 0
  then querySet (pcsAtZk h bs).run.L ((pcsAtZk h bs).passIdx omegaK3)
  else ∅

/-- **The bad chains of the sharded ZK verifier.** -/
def chainBadZk : ChainBad St12 := fun h q =>
  match q with
  | .fwd x =>
    match absorbedBlocks h x with
    | some bs => roundChainsZk h bs ∪ queryChainsZk h bs
    | none => ∅
  | .inv _ => ∅

end

end Verifier.V4.Zk
