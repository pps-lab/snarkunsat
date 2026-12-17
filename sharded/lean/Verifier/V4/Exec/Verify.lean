import Verifier.Exec.Verify
import Verifier.V4.Exec.Air
import Verifier.V4.Exec.Fri

/-!
# The v4 verifier (sharded certificates)

`starkunsat --verify <formula.cnf> <certificate>` of `lrup-backend-p3` (spec
v4.1: cubic trinomial challenge field, 2^20-row range table) with the LogUp size cap
(`LOGUP_ROWS_BITS = 55`, `ShardedVerifyError::LogupSizeExceeded`), for a
sharded certificate (`LRUPSHD1`; anything else is rejected by `decodeSharded`), i.e.
`sharded.rs::verify_sharded_parts` over the `p3-batch-stark` fork:

1. `shard_specs` — every shard's `id_start` (contiguous from the first derived id
   `n + 1`), `is_final` (last shard only) and T_input placement (shard 0 only) are
   derived by the verifier from the shards' `id_end`s (`shardSpecs`);
2. per shard, `from_airs_and_degrees` and `shard_binding` = `check_shape` (`shapeOK`) and
   the binding its transcript observes (`observeBinding`); every commitment is a single
   Merkle root (`commitsOK`, stricter than Rust, which accepts any cap length);
3. the cross-shard multiplicity bound `Σ_shards Σ_i w_i·2^{db_i} < p` (`crossBoundOK`) and
   the LogUp size cap `Σ_shards Σ_i occsPerRow_i·2^{db_i} ≤ 2^55` (`logupSizeOK`);
4. the **cross-shard transcript** — a fresh challenger observes the domain tag `"SHRD"`,
   the shard count, then every shard's binding in order — squeezes the shared LogUp pair
   `(α_L, β_L)` (`sharedChallenges`);
5. per shard, `verify_batch_shared` (`verifyBatchProg … (some (α_L, β_L))`): a fresh
   transcript observes the shard's binding, then the shared pair, the permutation
   commitment and terminals, samples the constraint-folding `α`, observes the quotient
   commitment, samples `ζ`, runs the PCS (FRI) check, and checks the constraints at `ζ`;
   it returns the shard's terminal sum;
6. the terminal sums of all shards add to zero.

A one-shard sharded certificate is a whole refutation; monolithic (`lib.rs::verify_parts`)
certificates are not accepted.  (`verifyBatchProg … none`, where the batch transcript
samples `(α_L, β_L)` itself, is the monolithic batch check; the sharded verifier never
uses it.)

Every Rust `assert!`/panic on the verifier path (bad shard layout, wrong instance count,
preprocessed height mismatch, `id_end` out of range) is a rejection here.

The permutation-calling stages are programs (`Prog`); `verifySharded perm` runs the
sharded verifier against any `perm : S12 → m S12` in any monad `m`.  The binary runs it split
in two (`V4/Exec/FormulaCommitment.lean`): a one-time `setup` computes the formula's
preprocessed roots, and `verifyWithCommitment` is this verifier with the roots read from the
setup's formula commitment; `verifySharded` is the reference the soundness proof analyses
(`V4/Proof/FormulaCommitment.lean`: setup then `verifyWithCommitment` returns what
`verifySharded` returns).  The DIMACS parser and the
formula helpers are shared (`Verifier/Exec/Verify.lean`).
-/

namespace Verifier.V4

open _root_.Verifier.V4.Challenger

/-! ## Public parameters -/

/-- `MAX_ID = 2^29`. -/
def maxId : Nat := 2 ^ 29

/-- The first input clause id (`parse_dimacs`: `input_id_start = id_start − n = 1`). -/
def inputIdStart : Nat := 1

/-- The first derived id: `n + 1`, computed from the public clause list. -/
def firstDerivedId (cnf : Cnf) : Nat := inputIdStart + cnf.clauses.size

/-- Where one shard sits (`ShardSpec`); never serialized. -/
structure ShardSpec where
  idStart : Nat
  idEnd : Nat
  isFinal : Bool
  withInput : Bool
  deriving Inhabited, Repr

/-- `shard_specs`: contiguous ranges from `idStart`, the last shard final, T_input in shard 0
only.  `none` where Rust panics: no shard, an `id_end ≥ 2^29`, or an `id_end` below its
shard's `id_start`. -/
def shardSpecs (idStart : Nat) (idEnds : List Nat) : Option (List ShardSpec) :=
  if idEnds.isEmpty then none else go idStart 0 idEnds
where
  go (start i : Nat) : List Nat → Option (List ShardSpec)
    | [] => some []
    | e :: es =>
      if e ≥ maxId || e < start then none
      else (⟨start, e, es.isEmpty, i == 0⟩ :: ·) <$> go (e + 1) (i + 1) es

/-- The shard's AIRs. -/
def ShardSpec.airs (s : ShardSpec) : List Air := shardAirs s.withInput

/-- `build_pvs` restricted to the shard's AIRs: derived `(id_start, id_end, is_final)`,
hint and conflict `(id_start, id_end)`, input and range none. -/
def ShardSpec.publicValues (s : ShardSpec) : List (List FE) :=
  let st := FE.ofNat s.idStart
  let en := FE.ofNat s.idEnd
  let all := [[], [st, en, if s.isFinal then FE.one else FE.zero], [st, en], [st, en], []]
  if s.withInput then all else all.drop 1

/-! ## The transparent preprocessed commitment -/

/-- `InputAir::preprocessed_trace` (v4): one row `(id, pos, lit, is_last)` per literal,
then zero rows up to `next_power_of_two(#literals)`. -/
def inputPreprocessed (cnf : Cnf) : Array (Array FE) := Id.run do
  let mut rows : Array (Array FE) := #[]
  for i in [0:cnf.clauses.size] do
    let c := cnf.clauses[i]!
    for j in [0:c.size] do
      rows := rows.push #[FE.ofNat (inputIdStart + i), FE.ofNat (j + 1), litGL c[j]!,
        if j + 1 == c.size then FE.one else FE.zero]
  let h := nextPow2 (totalLits cnf)
  for _ in [rows.size:h] do
    rows := rows.push #[FE.zero, FE.zero, FE.zero, FE.zero]
  return rows

/-- The log-height of the input table: `log2(next_power_of_two(#literals))`. -/
def inputDb (cnf : Cnf) : Nat := log2 (nextPow2 (totalLits cnf))

/-- `RANGE_BITS` (`lrup-air/src/range.rs`): T_range holds `0 … 2^20 − 1`. -/
def rangeBits : Nat := 20

/-- `RangeAir::preprocessed_trace`: the column `0, 1, …, 2^20 − 1`. -/
def rngPreprocessed : Array (Array FE) := (Array.range (2 ^ rangeBits)).map fun i => #[FE.ofNat i]

/-- Shard 0's (and the monolithic) preprocessed commitment: input (log height
`inputDb`) and range (log height `rangeBits = 20`), in instance order. -/
def preRootWithInput (cnf : Cnf) : Prog Digest :=
  merkleRoot [ldeMatrix (inputPreprocessed cnf) 4 (inputDb cnf), ldeMatrix rngPreprocessed 1 rangeBits]

/-- The other shards' preprocessed commitment: range alone. -/
def preRootRngOnly : Prog Digest := merkleRoot [ldeMatrix rngPreprocessed 1 rangeBits]

/-! ## Shape (`check_shape`, plus the Rust panics before it) -/

def numChunks (a : Air) : Nat := 2 ^ a.logChunks

/-- Base-flattened width of the permutation openings: `(#lookups + 1) · 3`. -/
def permWidth (a : Air) : Nat := 3 * (a.lookups.length + 1)

def optLen (o : Option (Array EF3)) : Nat := o.map (·.size) |>.getD 0

/-- `Σ_i w_i · 2^{db_i}` over one batch (`check_multiplicity_height_bound`'s sum). -/
def weightedHeight (airs : List Air) (db : Array Nat) : Nat :=
  (List.range airs.length).foldl (fun acc i =>
    acc + (airs.getD i default).countWeight * 2 ^ db.getD i 0) 0

/-- Every structural check `verify_sharded_parts` makes of one shard before any hashing:
the instance count (Rust: `assert_eq!`), the preprocessed heights
(`from_airs_and_degrees`: `assert_eq!`), and `check_shape`.  The permutation commitment's
presence (`CommitmentMismatch`) and the permutation opening widths
(`PermutationWidthMismatch`), checked later in Rust, are included too. -/
def shapeOKDb (db0 : Nat) (s : ShardSpec) (pf : BatchProof) : Bool :=
  let airs := s.airs
  let k := airs.length
  pf.degreeBits.size == k && pf.instances.size == k && pf.lookupTerminals.size == k &&
  pf.randomCommit.isNone && pf.permutationCommit.isSome &&
  pf.degreeBits.all (· ≤ 32) &&
  (List.range k).all (fun i => pf.degreeBits[i]! + (airs.getD i default).logChunks ≤ 32) &&
  -- the preprocessed traces must have the claimed heights
  (!s.withInput || pf.degreeBits[0]! == db0) &&
  pf.degreeBits[k - 1]! == rangeBits &&
  -- `check_multiplicity_height_bound` (per batch)
  weightedHeight airs pf.degreeBits < P &&
  (List.range k).all fun i =>
    let a := airs.getD i default
    let o := pf.instances[i]!
    o.base.random.isNone &&
    o.base.traceLocal.size == a.mainWidth &&
    o.base.traceNext.isSome && optLen o.base.traceNext == a.mainWidth &&
    o.base.quotientChunks.size == numChunks a &&
    o.base.quotientChunks.all (·.size == 3) &&
    (if a.preWidth == 0 then optLen o.base.preprocessedLocal == 0 &&
        optLen o.base.preprocessedNext == 0
     else optLen o.base.preprocessedLocal == a.preWidth &&
        optLen o.base.preprocessedNext == a.preWidth) &&
    (pf.lookupTerminals[i]!).isSome &&
    o.permutationLocal.size == permWidth a && o.permutationNext.size == permWidth a

/-- `shapeOKDb` for the formula `cnf`: the input table's log height is `inputDb cnf`. -/
def shapeOK (cnf : Cnf) (s : ShardSpec) (pf : BatchProof) : Bool := shapeOKDb (inputDb cnf) s pf

/-- Every commitment of a batch holds exactly one root (Merkle cap height 0), so the transcripts
absorb exactly one digest per commitment and the absorbed length determines each message.
(`merkleVerify` reads only `commit[0]?`, and `observeCommit` absorbs every digest with no length
prefix: without this check a prover could append digests to a commitment, and the transcript
would no longer determine where each prover message ends.)  Rust accepts any cap length; this
check is stricter.  The preprocessed root is recomputed by the verifier (`preRootWithInput`,
`preRootRngOnly`), never read from the certificate; `randomCommit` (ZK only) is never absorbed
or read on this path, and `shapeOK` already requires it to be `none`. -/
def commitsOK (pf : BatchProof) : Bool :=
  pf.mainCommit.size == 1 && pf.quotientCommit.size == 1 &&
  (pf.permutationCommit.getD #[]).size == 1 &&
  pf.openingProof.commitPhaseCommits.all (·.size == 1)

/-! ## The transcripts -/

/-- `SHARD_TRANSCRIPT_TAG = 0x5348_5244` ("SHRD"). -/
def shardTag : Nat := 0x53485244

/-- `ShardBinding::observe`: the instance count; per instance `(log_ext_degree, log_degree,
width, num_quotient_chunks)`; the main commitment; every instance's public values; every
instance's preprocessed width (`0` when absent); the preprocessed commitment. -/
def observeBinding (s : ShardSpec) (pf : BatchProof) (preRoot : Digest) : T Unit := do
  let airs := s.airs
  observeUsize airs.length
  for i in [0:airs.length] do
    let a := airs.getD i default
    let db := pf.degreeBits[i]!
    observeUsize db
    observeUsize db
    observeUsize a.mainWidth
    observeUsize (numChunks a)
  observeCommit pf.mainCommit
  for v in s.publicValues do
    observeList v
  for a in airs do
    observeUsize a.preWidth
  observeDigest preRoot

/-- One shard of a sharded certificate as the verifier sees it. -/
structure Shard where
  spec : ShardSpec
  proof : BatchProof
  preRoot : Digest
  deriving Inhabited

/-- `sample_shared_lookup_challenges`: a fresh challenger observes the tag, the shard count,
and every shard's binding in order, then samples `α_L`, `β_L`. -/
def sharedTranscript (shards : List Shard) : T (EF3 × EF3) := do
  observeUsize shardTag
  observeUsize shards.length
  for sh in shards do
    observeBinding sh.spec sh.proof sh.preRoot
  let a ← sampleEF
  let b ← sampleEF
  pure (a, b)

/-- The shared pair, from a fresh challenger. -/
def sharedChallenges (shards : List Shard) : Prog (EF3 × EF3) :=
  (sharedTranscript shards).run' Challenger.init

/-- The challenges a batch's own transcript yields before the PCS check. -/
structure Challenges where
  alphaL : EF3
  betaL : EF3
  alpha : EF3
  zeta : EF3
  deriving Inhabited

/-- A batch transcript up to `ζ` (`verify_batch_inner`): the binding; then, for a shard
(`shared = some (α_L, β_L)`), `observe_shared_perm_challenges` observes the pair, or, for a
monolithic batch (`none`), `sample_perm_challenges` samples it; then the permutation
commitment and the present terminals, `α`, the quotient commitment, `ζ`. -/
def batchTranscript (sh : Shard) (shared : Option (EF3 × EF3)) : T Challenges := do
  observeBinding sh.spec sh.proof sh.preRoot
  let (alphaL, betaL) ← match shared with
    | some (a, b) => do observeEF a; observeEF b; pure (a, b)
    | none => do
      let a ← sampleEF
      let b ← sampleEF
      pure (a, b)
  observeCommit (sh.proof.permutationCommit.getD #[])
  for t in sh.proof.lookupTerminals do
    match t with
    | some x => observeEF x
    | none => pure ()
  let alpha ← sampleEF
  observeCommit sh.proof.quotientCommit
  let zeta ← sampleEF
  pure ⟨alphaL, betaL, alpha, zeta⟩

/-! ## Opening claims -/

/-- `x ↦ x · ω_{db}`, the next row. -/
def nextPoint (db : Nat) (z : EF3) : EF3 := EF3.smul (twoAdicGen db) z

/-- The claims handed to the PCS, in the verifier's round order: main (every instance at
`ζ`, `ζω`), quotient chunks (flattened per instance, at `ζ`), preprocessed (instances with
preprocessed columns, in instance order, at `ζ`, `ζω`), permutation (every instance at
`ζ`, `ζω`). -/
def openingClaims (sh : Shard) (zeta : EF3) : List RoundClaim :=
  let pf := sh.proof
  let airs := sh.spec.airs
  let k := airs.length
  let db (i : Nat) := pf.degreeBits[i]!
  let inst (i : Nat) := pf.instances[i]!
  let main := (List.range k).map fun i =>
    ⟨db i, [(zeta, (inst i).base.traceLocal),
            (nextPoint (db i) zeta, (inst i).base.traceNext.getD #[])]⟩
  let quot := (List.range k).flatMap fun i =>
    (inst i).base.quotientChunks.toList.map fun ch => (⟨db i, [(zeta, ch)]⟩ : MatClaim)
  let preIdx := (List.range k).filter fun i => (airs.getD i default).preWidth != 0
  let pre := preIdx.map fun i =>
    ⟨db i, [(zeta, (inst i).base.preprocessedLocal.getD #[]),
            (nextPoint (db i) zeta, (inst i).base.preprocessedNext.getD #[])]⟩
  let perm := (List.range k).map fun i =>
    ⟨db i, [(zeta, (inst i).permutationLocal), (nextPoint (db i) zeta, (inst i).permutationNext)]⟩
  [⟨pf.mainCommit, main⟩, ⟨pf.quotientCommit, quot⟩, ⟨#[sh.preRoot], pre⟩,
   ⟨pf.permutationCommit.getD #[], perm⟩]

/-! ## The constraint check at `ζ` -/

/-- Base-flattened permutation openings back to extension columns (chunks of 3). -/
def recompose (flat : Array EF3) : Array EF3 :=
  (Array.range (flat.size / 3)).map fun k => EF3.ofExtCoeffs (flat.extract (3 * k) (3 * k + 3))

/-- `Z_D(x) = (x / shift)^{|D|} − 1` for the coset `shift·⟨ω_logSize⟩`. -/
def vanishingAt (shift : FE) (logSize : Nat) (x : EF3) : EF3 :=
  EF3.powTwo logSize (EF3.smul shift.inv x) - EF3.one

/-- `recompose_quotient_from_chunks`: the chunk domains are the cosets
`7·ω_{db+lc}^c · ⟨ω_db⟩`, and `quotient(ζ) = Σ_c zp_c(ζ) · q_c(ζ)` with
`zp_c(ζ) = Π_{j≠c} Z_{D_j}(ζ) / Z_{D_j}(first point of D_c)`. -/
def quotientAt (db lc : Nat) (chunks : Array (Array EF3)) (zeta : EF3) : EF3 :=
  let n := 2 ^ lc
  let shift (c : Nat) : FE := GEN * (twoAdicGen (db + lc)).pow c.toUInt64
  EF3.sum ((List.range n).map fun c =>
    let zp := ((List.range n).filter (· ≠ c)).foldl (fun acc j =>
      acc * vanishingAt (shift j) db zeta * (vanishingAt (shift j) db (EF3.ofBase (shift c))).inv)
      EF3.one
    zp * EF3.ofExtCoeffs (chunks.getD c #[]))

/-- `β_L^{max_message_width}` with `max_message_width = 4`. -/
def gammaOf (betaL : EF3) : EF3 := EF3.powTwo 2 betaL

/-- The variable assignment at `ζ` for instance `i` of a batch. -/
def assignmentAt (sh : Shard) (ch : Challenges) (i : Nat) : Var → EF3 :=
  let o := sh.proof.instances[i]!
  let db := sh.proof.degreeBits[i]!
  let z := ch.zeta
  let zh := EF3.powTwo db z - EF3.one
  let gInv := EF3.ofBase (twoAdicGen db).inv
  let pl := recompose o.permutationLocal
  let pn := recompose o.permutationNext
  let pvs := sh.spec.publicValues.getD i []
  let gamma := gammaOf ch.betaL
  fun
  | .main false c => o.base.traceLocal.getD c EF3.zero
  | .main true c => (o.base.traceNext.getD #[]).getD c EF3.zero
  | .pre false c => (o.base.preprocessedLocal.getD #[]).getD c EF3.zero
  | .pre true c => (o.base.preprocessedNext.getD #[]).getD c EF3.zero
  | .perm false c => pl.getD c EF3.zero
  | .perm true c => pn.getD c EF3.zero
  | .pub k => EF3.ofBase (pvs.getD k FE.zero)
  | .isFirst => zh / (z - EF3.one)
  | .isLast => zh / (z - gInv)
  | .isTrans => z - gInv
  | .beta => ch.betaL
  | .busPrefix b => ch.alphaL + EF3.ofBase (FE.ofNat (b + 1)) * gamma
  | .terminal => (sh.proof.lookupTerminals[i]!).getD EF3.zero
  | .mask => EF3.zero
  | .gamma => EF3.zero

/-- Horner fold of the constraints with `α`: `Σ_k α^{K−1−k} C_k`. -/
def foldConstraints (alpha : EF3) (vals : List EF3) : EF3 :=
  vals.foldl (fun acc v => acc * alpha + v) EF3.zero

/-- `verify_constraints_with_lookups` for instance `i`. -/
def oodOK (sh : Shard) (ch : Challenges) (i : Nat) : Bool :=
  let a := sh.spec.airs.getD i default
  let db := sh.proof.degreeBits[i]!
  let zh := EF3.powTwo db ch.zeta - EF3.one
  !zh.isZero &&
  let ρ := assignmentAt sh ch i
  let acc := foldConstraints ch.alpha (a.constraints.map (Expr.eval ρ))
  acc * zh.inv ==
    quotientAt db a.logChunks (sh.proof.instances[i]!).base.quotientChunks ch.zeta

/-- The batch's terminal sum (`Σ` of the present terminals). -/
def terminalSum (pf : BatchProof) : EF3 :=
  EF3.sum (pf.lookupTerminals.toList.map fun t => t.getD EF3.zero)

/-- `verify_batch_inner` after `check_shape`: replay the batch transcript, run the PCS (FRI)
check on the claimed openings, and check the constraints of every instance at `ζ`.
Returns the batch's terminal sum (`verify_batch_shared`) if all of this passes. -/
def verifyBatchProg (sh : Shard) (shared : Option (EF3 × EF3)) : Prog (Option EF3) := do
  let (ch, c) ← (batchTranscript sh shared).run Challenger.init
  let ok ← (pcsVerify (openingClaims sh ch.zeta) sh.proof.openingProof).run' c
  if ok && (List.range sh.spec.airs.length).all (oodOK sh ch) then
    pure (some (terminalSum sh.proof))
  else pure none

/-! ## The sharded verifier -/

/-- The cross-shard multiplicity bound `Σ_shards Σ_i w_i·h_i < p`
(`check_shared_multiplicity_height_bound`). -/
def crossBoundOK (shards : List (ShardSpec × BatchProof)) : Bool :=
  (shards.foldl (fun acc (s, pf) => acc + weightedHeight s.airs pf.degreeBits) 0) < P

/-- `Σ_i occsPerRow_i · 2^{db_i}` over one batch: the number of LogUp lookup occurrences
(interaction terms) of the shard, counted from the declared heights. -/
def lookupRows (airs : List Air) (db : Array Nat) : Nat :=
  (List.range airs.length).foldl (fun acc i =>
    acc + (airs.getD i default).occsPerRow * 2 ^ db.getD i 0) 0

/-- `log2` of the cap on the lookup occurrences of all shards together. -/
def logupRowsBits : Nat := 55

/-- **The LogUp size cap** `Σ_shards Σ_i occsPerRow_i · 2^{db_i} ≤ 2^55`.  The shared
`(α_L, β_L)` pair serves every shard's lookups, so the Schwartz–Zippel count of bad pairs
grows with the total number of lookup occurrences `N` (`6·N·|K|`, `Proof/Counting.lean`);
over `|K| = p³ ≈ 2^192` the per-round guard `2^-134` of the soundness proof needs
`6·N·2^134 < p³`, which `N ≤ 2^55` gives (`6·2^189 < p³`).  (That is about `2^52`–`2^53`
T_hint rows; a shard's tables are at most `2^31` rows each, so this allows at least `2^20`
shards at full height, `2^20 · 11 · 2^31 ≈ 2^54.5`.)  The Rust verifier
makes the same check (`sharded.rs`, `check_logup_size`, rejecting `N > 2^LOGUP_ROWS_BITS`
with `ShardedVerifyError::LogupSizeExceeded`). -/
def logupSizeOK (shards : List (ShardSpec × BatchProof)) : Bool :=
  (shards.foldl (fun acc (s, pf) => acc + lookupRows s.airs pf.degreeBits) 0) ≤ 2 ^ logupRowsBits

/-- The sharded verifier as a program. -/
def verifyShardedProg (cnfText : String) (certBytes : ByteArray) : Prog Bool := do
  let some cnf := parseDimacs cnfText | pure false
  if !cnfOK cnf then return false
  let some certs := decodeSharded certBytes | pure false
  let some specs := shardSpecs (firstDerivedId cnf) (certs.toList.map (·.idEnd)) | pure false
  let pairs := specs.zip (certs.toList.map (·.proof))
  if !pairs.all (fun (s, pf) => shapeOK cnf s pf) then return false
  if !pairs.all (fun (_, pf) => commitsOK pf) then return false
  if !crossBoundOK pairs then return false
  if !logupSizeOK pairs then return false
  -- the transparent preprocessed commitments (each computed once)
  let rootIn ← preRootWithInput cnf
  let rootRng ← if pairs.length > 1 then preRootRngOnly else pure default
  let shards : List Shard := pairs.map fun (s, pf) =>
    ⟨s, pf, if s.withInput then rootIn else rootRng⟩
  let shared ← sharedChallenges shards
  let mut total := EF3.zero
  for sh in shards do
    let some t ← verifyBatchProg sh (some shared) | return false
    total := total + t
  return total.isZero

/-! ## Against a given permutation -/

/-- **The sharded verifier**, every permutation call (Poseidon2, width 12) answered by
`perm`, in the monad `m`, recomputing the preprocessed roots.  The binary runs `setup` and
`verifyWithCommitment` instead (`V4/Exec/FormulaCommitment.lean`). -/
@[specialize] def verifySharded {m : Type → Type} [Monad m] (perm : S12 → m S12)
    (cnfText : String) (certBytes : ByteArray) : m Bool :=
  (verifyShardedProg cnfText certBytes).runWith perm

end Verifier.V4
