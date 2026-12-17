import Verifier.V4.Proof.Ipm.Data

/-!
# The bad chains of the sharded v4 verifier

One history-dependent set of bad chains (`chainBadV4`, for `HitsChainBad 42`), besides the
collisions of `Hash/Interface.lean`.  For a forward query `fwd x` whose duplex chain absorbed the blocks `bs`
(`absorbedBlocks h x`), the chains `π x, π² x, …, π^43 x` that are bad are:

* **round chains** (`roundChains`): those whose first samples are a bad challenge of the round
  the absorbed list `A = bs.flatten` names —
  - the cross-shard transcript (`A` starts with `shardTag` and has exactly the length of the
    `n` bindings it announces): the shared LogUp pair `(α_L, β_L)` (six samples, one state),
    bad for all `n` shards' main and preprocessed polynomials jointly (`LogUpRoundGood`);
  - a batch transcript (`A` starts with `4` or `5`) at length `lenAlpha`: the shard's `α`
    (`AlphaRoundGood`); at `lenZeta`: its `ζ` (`ZetaRoundGood`); at `lenFri`: FRI's batching
    challenge (`alphaBadSet`); at `lenFri + 6(r + 1)`: the folding challenge `β_r`
    (`betaBadSet`, over every shape `(n, la)` the prover may still claim);

  each relative to the data the history fixes (`Ipm/Data.lean`), and **guarded**: the set is
  kept only if it has at most `|K3| / 2^134` elements (`|K3|² / 2^134` pairs).  For the
  verifier's actual rounds the guards hold (`round_margin`; the FRI budgets of `Pcs/`, which give
  `|K3| / 2^140`).
* **query chains** (`queryChains`): at a proof-of-work call (`A.length = lenFri + 7R + 4`), if
  the PCS object the history fixes (`pcsAt`) is far — at most `3/4` of the `2^L` query indices
  pass, `L ≤ 32` — the chains whose first sample passes the `22`-bit proof of work and whose
  next `256` samples are all passing indices.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.Fri Verifier.V4.Fri
open Finset Polynomial Soundness.Model OracleComp

/-! ## Guards and chain sets of challenges -/

/-- `B`, if it has at most `|K3| / 2^134` elements. -/
noncomputable def guard1 (B : Finset K3) : Finset K3 :=
  if B.card * 2 ^ 134 ≤ Fintype.card K3 then B else ∅

/-- `B`, if it has at most `|K3|² / 2^134` elements. -/
noncomputable def guard2 (B : Finset (K3 × K3)) : Finset (K3 × K3) :=
  if B.card * 2 ^ 134 ≤ Fintype.card K3 ^ 2 then B else ∅

/-- A budget `b · 2^140 ≤ q` (the FRI budgets) gives the guard's `b · 2^134 ≤ q`. -/
theorem mul_two_pow_134_le {b q : ℕ} (h : b * 2 ^ 140 ≤ q) : b * 2 ^ 134 ≤ q :=
  le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))) h

open Classical in
/-- The chains whose first three samples are a challenge in `guard1 B`. -/
noncomputable def chal1Set (B : Finset K3) : Finset (List St12) :=
  chainSet 3 fun u => chalAt u 0 ∈ guard1 B

open Classical in
/-- The chains whose first six samples are a pair of challenges in `guard2 B`. -/
noncomputable def chal2Set (B : Finset (K3 × K3)) : Finset (List St12) :=
  chainSet 6 fun u => (chalAt u 0, chalAt u 3) ∈ guard2 B

open Classical in
/-- The chains that pass the query phase of a far PCS object: `L ≤ 32`, at most `3/4` of the
`2^L` indices in `pass`; the first sample passes the proof of work, the next `256` are in
`pass`. -/
noncomputable def querySet (L : ℕ) (pass : Finset ℕ) : Finset (List St12) :=
  if L ≤ 32 ∧ 4 * pass.card ≤ 3 * 2 ^ L then
    chainSet (numQueries + 1) fun u =>
      (u 0).val % 2 ^ queryPowBits = 0 ∧ ∀ j : Fin numQueries, (u j.succ).val % 2 ^ L ∈ pass
  else ∅

/-! ## The bad challenges of each round -/

open Classical in
/-- The shared LogUp round: the pairs bad for the `n` shards the cross-shard transcript `A`
announces. -/
noncomputable def badLogUp (h : Hist 6) (A : List Fp) : Finset (K3 × K3) :=
  univ.filter fun x => ¬ LogUpRoundGood (sharedN A) (fun j => bShape A (sharedOff A j))
    (fun j => (sharedO h A j).main) (fun j => (sharedO h A j).pre) x.1 x.2

open Classical in
/-- A shard's constraint-batching round. -/
noncomputable def badAlpha (h : Hist 6) (bs : List (List Fp)) : Finset K3 :=
  let D := batchData h bs
  univ.filter fun a => ¬ AlphaRoundGood D.S (D.O h).main (D.O h).pre (D.O h).perm D.tau D.aL D.bL a

open Classical in
/-- A shard's out-of-domain round (`α` read from the output of the `α` call). -/
noncomputable def badZeta (h : Hist 6) (bs : List (List Fp)) : Finset K3 :=
  let D := batchData h bs
  univ.filter fun z => ¬ ZetaRoundGood D.S (D.O h).main (D.O h).pre (D.O h).perm D.tau
    (D.O h).quot D.aL D.bL (chalOf (outAt h bs (lenAlpha D.k))) z

/-- FRI's batching round. -/
noncomputable def badFriAlpha (h : Hist 6) (bs : List (List Fp)) : Finset K3 :=
  let D := batchData h bs
  (D.ops (D.C h)).alphaBadSet (ι3 7) (heightsOf D.OC)

/-- FRI's folding round `r`: the commit-phase layer read from root `r` under every shape. -/
noncomputable def badBeta (h : Hist 6) (bs : List (List Fp)) (r : ℕ) : Finset K3 :=
  let D := batchData h bs
  betaBadSet (fun n la => readG (fun j => friAt h (friRootAt bs.flatten r) la (n - la) j) n la)
    (fun hh => (D.ops (D.C h)).batched (ι3 7) (friAlpha h bs) hh) (maxHeight D.OC)

/-! ## The roles of a call -/

/-- `A` is a complete cross-shard transcript: the tag, a shard count, and exactly that many
bindings of four or five instances. -/
def IsShared (A : List Fp) : Prop :=
  rd A 0 = (shardTag : Fp) ∧ A.length = bindEnd A (sharedN A) 6 ∧
    ∀ o ∈ bindOffs A (sharedN A) 6, bK A o = 4 ∨ bK A o = 5

/-- `A` is a batch transcript (its binding has four or five instances). -/
def IsBatch (A : List Fp) : Prop := bK A 0 = 4 ∨ bK A 0 = 5

open Classical in
/-- **The round chains** of the call with blocks `bs`. -/
noncomputable def roundChains (h : Hist 6) (bs : List (List Fp)) : Finset (List St12) :=
  let A := bs.flatten
  if IsShared A then chal2Set (badLogUp h A)
  else if IsBatch A then
    if A.length = lenAlpha (bK A 0) then chal1Set (badAlpha h bs)
    else if A.length = lenZeta (bK A 0) then chal1Set (badZeta h bs)
    else if A.length = lenFri (bK A 0) then chal1Set (badFriAlpha h bs)
    else if lenFri (bK A 0) < A.length ∧ (A.length - lenFri (bK A 0)) % 6 = 0 then
      chal1Set (badBeta h bs ((A.length - lenFri (bK A 0)) / 6 - 1))
    else ∅
  else ∅

open Classical in
/-- **The query chains** of the call with blocks `bs`. -/
noncomputable def queryChains (h : Hist 6) (bs : List (List Fp)) : Finset (List St12) :=
  let A := bs.flatten
  if IsBatch A ∧ lenFri (bK A 0) + 4 ≤ A.length ∧ (A.length - lenFri (bK A 0) - 4) % 7 = 0 then
    querySet (pcsAt h bs).run.L ((pcsAt h bs).passIdx omegaK3)
  else ∅

/-- **The bad chains of the sharded v4 verifier.** -/
noncomputable def chainBadV4 : ChainBad St12 := fun h q =>
  match q with
  | .fwd x =>
    match absorbedBlocks h x with
    | some bs => roundChains h bs ∪ queryChains h bs
    | none => ∅
  | .inv _ => ∅

end Verifier.V4.Ipm
