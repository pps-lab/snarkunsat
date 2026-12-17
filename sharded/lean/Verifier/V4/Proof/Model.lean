import Verifier.Proof.IdealPcs
import Verifier.V4.Proof.FieldDefs
import Verifier.V4.Exec.Verify

/-!
# The proof-side vocabulary of the sharded v4 verifier

The v4 analogue of `Verifier/Proof/IdealPcs.lean`, for one shard of a sharded certificate
(`Verifier/V4/Exec/Verify.lean`) and for the sharded run as a whole.  Definitions only.

* `Oracles` — the polynomials a shard's prover commits to, over `Fp`, indexed by **instance
  position** `i < sh.numInst` in the shard's batch (`sh.spec.airs`: input, derived, hint,
  conflict, range in shard `0`; derived, hint, conflict, range in every other shard).  The
  permutation trace and the quotient chunks live in the cubic challenge field `K3`, so
  each of their extension columns is committed as **three** base coordinates: `perm i (3c+k)`
  is coordinate `k` of permutation column `c`, `quot i c k` coordinate `k` of quotient
  chunk `c` (`k < 3`, `c0` first, as `EF3.ofExtCoeffs` recomposes them).
* `LowDegree n db O` — every committed polynomial of instances `i < n` has degree at most
  the trace height `2^{db i}` (what FRI establishes; one more than an honest prover's).
* `Opens sh ζ O` — every value the shard's proof claims at `ζ` and `ω·ζ` is the value, in
  `K3`, of the corresponding committed polynomial lifted along `ι3 : Fp → K3`.
* `PreHonest cnf sh O` — the preprocessed polynomials, whose commitment the verifier
  recomputes itself, interpolate the public skeletons on the trace subgroup: the v4
  `InputAir` table of the formula (shard `0` only) and every shard's range column
  `0, …, 2^rangeBits − 1` (`rangeBits = 20`).
* `ShardedRun`, `ShardedRun.Checks` — a decoded sharded certificate with its challenges, and
  every check of `verifyShardedProg` except the PCS (FRI) checks.

Of these, `Oracles`, `LowDegree`, `Opens` and `PreHonest` are what the per-shard PCS bridge
proves for each shard; `Checks` is what the executable establishes.
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

/-! ## One shard -/

/-- The number of AIR instances of a shard (`5` in shard `0`, `4` elsewhere). -/
def Shard.numInst (sh : Shard) : ℕ := sh.spec.airs.length

/-- The AIR of instance `i` of a shard. -/
def Shard.air (sh : Shard) (i : ℕ) : Air := sh.spec.airs.getD i default

/-- The log-height of instance `i` of a shard. -/
def Shard.db (sh : Shard) (i : ℕ) : ℕ := sh.proof.degreeBits[i]!

/-- The opened values of instance `i` of a shard. -/
def Shard.inst (sh : Shard) (i : ℕ) : InstanceOpenings := sh.proof.instances[i]!

/-- The public values of instance `i` of a shard, read in `Fp` (`build_pvs`). -/
def Shard.pubF (sh : Shard) (i : ℕ) : List Fp := (sh.spec.publicValues.getD i []).map FE.toF

/-! ## Committed polynomials -/

/-- The polynomials a shard's prover commits to: `main i c`, `pre i c` for column `c` of
instance `i`; `perm i (3c + k)` for base coordinate `k < 3` of permutation (LogUp) column
`c`; `quot i c k` for coordinate `k < 3` of quotient chunk `c`. -/
structure Oracles where
  main : ℕ → ℕ → Fp[X]
  pre : ℕ → ℕ → Fp[X]
  perm : ℕ → ℕ → Fp[X]
  quot : ℕ → ℕ → ℕ → Fp[X]

/-- A base polynomial seen over the challenge field `K3`. -/
noncomputable def liftK3 (p : Fp[X]) : K3[X] := p.map ι3

/-- Every committed polynomial of instances `i < n` has degree at most its trace height
`2^{db i}`.  FRI tests the DEEP quotient `(v − f)/(z − X)` at degree `< 2^{db i}`, so the
column `f` has degree `≤ 2^{db i}`.  Column indices beyond an AIR's widths are never read;
bounding them too is without loss of generality. -/
structure LowDegree (n : ℕ) (db : ℕ → ℕ) (O : Oracles) : Prop where
  main : ∀ i < n, ∀ c, (O.main i c).natDegree ≤ 2 ^ db i
  pre : ∀ i < n, ∀ c, (O.pre i c).natDegree ≤ 2 ^ db i
  perm : ∀ i < n, ∀ k, (O.perm i k).natDegree ≤ 2 ^ db i
  quot : ∀ i < n, ∀ c k, (O.quot i c k).natDegree ≤ 2 ^ db i

/-- Every claimed evaluation of the shard's proof is the value in `K3` of the committed
polynomial at the opening point: `ζ` for local values, `ω·ζ` for next-row values
(`nextPoint`, with `ω = twoAdicGen (db i)`).  Here `ζ` is the word the shard's transcript
samples and `ζ.toK3` the challenge it denotes. -/
structure Opens (sh : Shard) (zeta : EF3) (O : Oracles) : Prop where
  main : ∀ i < sh.numInst, ∀ c < (sh.air i).mainWidth,
    ((sh.inst i).base.traceLocal.getD c EF3.zero).toK3 =
      (liftK3 (O.main i c)).eval zeta.toK3 ∧
    (((sh.inst i).base.traceNext.getD #[]).getD c EF3.zero).toK3 =
      (liftK3 (O.main i c)).eval (ι3 (ωF (sh.db i)) * zeta.toK3)
  pre : ∀ i < sh.numInst, ∀ c < (sh.air i).preWidth,
    (((sh.inst i).base.preprocessedLocal.getD #[]).getD c EF3.zero).toK3 =
      (liftK3 (O.pre i c)).eval zeta.toK3 ∧
    (((sh.inst i).base.preprocessedNext.getD #[]).getD c EF3.zero).toK3 =
      (liftK3 (O.pre i c)).eval (ι3 (ωF (sh.db i)) * zeta.toK3)
  perm : ∀ i < sh.numInst, ∀ k < permWidth (sh.air i),
    ((sh.inst i).permutationLocal.getD k EF3.zero).toK3 =
      (liftK3 (O.perm i k)).eval zeta.toK3 ∧
    ((sh.inst i).permutationNext.getD k EF3.zero).toK3 =
      (liftK3 (O.perm i k)).eval (ι3 (ωF (sh.db i)) * zeta.toK3)
  quot : ∀ i < sh.numInst, ∀ c < numChunks (sh.air i), ∀ k < 3,
    (((sh.inst i).base.quotientChunks.getD c #[]).getD k EF3.zero).toK3 =
      (liftK3 (O.quot i c k)).eval zeta.toK3

/-! ## The preprocessed skeletons -/

/-- The v4 input skeleton (`InputAir::preprocessed_trace`, `inputPreprocessed`) over `Fp`:
one row `(id, pos, lit, is_last)` per literal, ids from `inputIdStart = 1`; the rows beyond
are zero. -/
def inputRowsV4F (cnf : Cnf) : List (List Fp) :=
  (List.range cnf.clauses.size).flatMap fun i =>
    let c := cnf.clauses.getD i #[]
    (List.range c.size).map fun j =>
      [((1 + i : ℕ) : Fp), ((j + 1 : ℕ) : Fp), litF (c.getD j 0),
       if j + 1 = c.size then 1 else 0]

/-- Cell `(j, c)` of the v4 input skeleton, `0` beyond the literals. -/
def inputTableV4F (cnf : Cnf) (j c : ℕ) : Fp := ((inputRowsV4F cnf).getD j []).getD c 0

/-- The preprocessed polynomials of a shard interpolate the public skeletons on the trace
subgroup: in the shard carrying `T_input` (instance `0`), its four columns are the input
skeleton of the formula; in every shard, the range instance (the last one) has the column
`0, 1, …, 2^rangeBits − 1` (`rangeBits = 20`, `RANGE_BITS`). -/
structure PreHonest (cnf : Cnf) (sh : Shard) (O : Oracles) : Prop where
  input : sh.spec.withInput = true → ∀ j < 2 ^ sh.db 0, ∀ c < 4,
    (O.pre 0 c).eval (ωF (sh.db 0) ^ j) = inputTableV4F cnf j c
  rng : ∀ j : ℕ, j < 2 ^ rangeBits →
    (O.pre (sh.numInst - 1) 0).eval (ωF (sh.db (sh.numInst - 1)) ^ j) = (j : Fp)

/-! ## A sharded run -/

/-- A decoded sharded certificate as `verifyShardedProg` sees it: the formula, the shards
(each with the `ShardSpec` that `shardSpecs` derived — `id_start`, `id_end`, `is_final`,
`with_input` — its batch proof and the recomputed preprocessed root), the shared LogUp pair
`(α_L, β_L)` of the cross-shard transcript, and the challenges of each shard's own
transcript (`ch k` for shard `k`: the shared pair, then its `α` and `ζ`). -/
structure ShardedRun where
  cnf : Cnf
  shards : List Shard
  shared : EF3 × EF3
  ch : ℕ → Challenges

/-- Shard `k` of a run. -/
def ShardedRun.shard (r : ShardedRun) (k : ℕ) : Shard := r.shards.getD k default

/-- **Every check of the sharded verifier except the PCS (FRI) checks**, as
`verifyShardedProg` performs them: the formula is well formed; the shard layout is the one
`shardSpecs` derives from the shards' `id_end`s; every shard passes `shapeOK` and
`commitsOK`; the cross-shard multiplicity bound and the LogUp size cap hold; each shard's
transcript carries the shared pair; every instance of every shard passes the out-of-domain check at its shard's
`ζ`; and the shards' LogUp terminal sums add up to zero. -/
structure ShardedRun.Checks (r : ShardedRun) : Prop where
  cnfOK : cnfOK r.cnf = true
  specs : shardSpecs (firstDerivedId r.cnf) (r.shards.map (·.spec.idEnd)) =
    some (r.shards.map (·.spec))
  shape : ∀ sh ∈ r.shards, shapeOK r.cnf sh.spec sh.proof = true
  commits : ∀ sh ∈ r.shards, commitsOK sh.proof = true
  crossBound : crossBoundOK (r.shards.map fun sh => (sh.spec, sh.proof)) = true
  logupSize : logupSizeOK (r.shards.map fun sh => (sh.spec, sh.proof)) = true
  chShared : ∀ k < r.shards.length, (r.ch k).alphaL = r.shared.1 ∧ (r.ch k).betaL = r.shared.2
  ood : ∀ k < r.shards.length, ∀ i < (r.shard k).numInst, oodOK (r.shard k) (r.ch k) i = true
  terminals : (EF3.sum (r.shards.map fun sh => terminalSum sh.proof)).isZero = true

end Verifier.V4
