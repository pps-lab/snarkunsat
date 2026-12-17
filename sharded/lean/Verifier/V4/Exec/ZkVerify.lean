import Verifier.V4.Exec.ZkAir
import Verifier.V4.Exec.ZkFri

/-!
# The sharded ZK verifier: private formula, private shard boundaries

`verify_zk_sharded` of `zk-optimized-lrup` (`lrup-backend-p3/src/{zk_sharded,zk_ids}.rs`;
certificates `LRUPZKS4`), over the hiding configuration
(`zk_config.rs`) and the vendored `p3-batch-stark` fork (`verifier/mod.rs`, `shard.rs`,
`transcript.rs`, `terminal_mask.rs`, `common.rs`).  The statement is `com_F`
(`V4/Exec/ZkCommit.lean`); the verifier never sees the formula and computes no commitment.
The structure is that of `verifyWithCommitment` (`V4/Exec/FormulaCommitment.lean`); what
differs:

1. the certificate is `LRUPZKS4` (`V4/Exec/ZkCert.lean`), whose embedded `com_F` must equal
   the given one (`check_formula_statement`); no shard carries an `id_end`; the AIRs are the
   ZK ones (`V4/Exec/ZkAir.lean`: shard 0 `ZkInput`, the line tables anchored by ANCHOR and
   `ZkRange`; other shards the line tables anchored by their base and `ZkRange`; unpacked
   lookups, 3 mask columns, 4 quotient chunks);
2. **the layout comes from the declared table heights** (`zk_shard_specs`, `zk_ids.rs`;
   `zkShardSpecs`).  With `H = 2^(db − 1)` the true height of a table, shard 0's `id_start`
   (public-value slot 0 of its line tables) is 0, unread: its line tables are anchored to
   T_input by the ANCHOR bus.  Shard `s ≥ 1` starts at its *base*
   `H_input + Σ_{t < s} max(H_derived, H_hint, H_conflict)` of shard `t`.  A line table's
   `id` / `line` starts at the shard's first id and steps by at most one per row, and its last
   row is padding, so everything a shard's tables hold lies in the shard's own range; the
   ranges are disjoint and increasing.  They must end at or below `2^40` (`zkIdSpaceBits`;
   `ShardedVerifyError::IdSpaceExceeded`), which keeps the id-gap range check
   (`line − 1 − h` in two 20-bit limbs) an integer comparison.  The public values are
   T_derived `(id_start, is_final)`, T_hint and T_conflict `(id_start)`;
3. `degree_bits` are **extended** degrees: the trace has `2^(db−1)` rows, every committed
   matrix is over the domain of size `2^db`, the selectors, `ζ·g` and `Z_H` are over the base
   domain `2^(db−1)`; the binding observes `(db, db − 1, width, 4)` per instance; `db ≥ 1`;
   T_input at `log_height + 1` (from `com_F`), T_range at 21 (`check_zk_degree_bits`);
4. **the preprocessed round** exists in shard 0 only: one matrix, T_input's skeleton (width
   7), root `com_F`, committed by the prover like a main trace (`GlobalPreprocessed::hiding`),
   opened at `ζ`, `ζ·g`; its random-codeword openings carry 4 values per point like every
   other round.  The binding observes the preprocessed widths (`[7, 0, 0, 0, 0]` in shard 0,
   `[0, 0, 0, 0]` elsewhere) and then the root only when there is one;
5. the cross-shard multiplicity bound and the LogUp size cap use the true heights
   `2^(db − 1)`, as does each batch's own multiplicity bound;
6. three shared lookup challenges: the cross-shard transcript squeezes `α_L, β_L, γ`, every
   shard's transcript observes the three; `γ` is the terminal-mask challenge;
7. after the quotient commitment the shard transcript observes the randomization commitment,
   then samples `ζ`;
8. the PCS claims are, in order: random (every instance at `ζ`, its first 3 columns), main
   (`ζ`, `ζ·g`), quotient chunks (4 per instance, at `ζ`, over the randomized chunk domains
   of size `2^db`), preprocessed (shard 0 only), permutation (`ζ`, `ζ·g`);
   `HidingFriPcs::verify` appends each point's random-codeword openings to its claimed
   values (`mergeHidden`), then runs the FRI check over salted Merkle openings
   (`zkPcsVerify`);
9. the quotient at `ζ` is recomposed over the unrandomized chunk domains
   `7·ω_{db+1}^c·⟨ω_{db−1}⟩`, `c < 4` (`quotientAt (db − 1) 2`).

What is public in a certificate: the shard count, every table's padded height and `com_F`
(with T_input's log height).  Where the refutation is cut, its line count and the clause
count are not.

**Hidden-opening shape:** every random-codeword opening vector has exactly
`NUM_RANDOM_CODEWORDS = 4` values, and every instance's public `random` opening exactly 3
(`hiddenShapeOK`, `zkShapeOK`; Rust's `check_hidden_openings`).  `zkCommitsOK` requires one
root for every commitment, the randomization commitment and every FRI commit-phase
commitment included (`com_F` is a single root by its type).

The soundness theorem of this path is `Verifier.V4.soundness_sharded_zk_adaptive`
(`Verifier/V4/Spec/ZkMain.lean`).
-/

namespace Verifier.V4

open _root_.Verifier.V4.Challenger

/-- `NUM_RANDOM_CODEWORDS` (`zk_config.rs`). -/
def numRandomCodewords : Nat := 4

/-- `2^(log_chunks + is_zk)` quotient chunks per instance. -/
def zkNumChunks : Nat := 4

/-- `ZK_ID_SPACE_BITS` (`zk_ids.rs`): the shards' id ranges end at or below `2^40`. -/
def zkIdSpaceBits : Nat := 40

/-- Where one shard of a ZK certificate sits (`ZkShardSpec`, `zk_ids.rs`); never serialized.
`idStart` is the shard's base: 0 in shard 0 (private, unread). -/
structure ZkShardSpec where
  idStart : Nat
  isFinal : Bool
  withInput : Bool
  deriving Inhabited, Repr

/-- The tallest of a shard's three line tables, from its extended degree bits (batch order
`[input,] derived, hint, conflict, range`): `max 2^(db − 1)` (`line_table_heights`). -/
def zkStep (withInput : Bool) (db : Array Nat) : Nat :=
  let o := if withInput then 1 else 0
  max (2 ^ (db.getD o 0 - 1)) (max (2 ^ (db.getD (o + 1) 0 - 1)) (2 ^ (db.getD (o + 2) 0 - 1)))

/-- `zk_shard_specs`: the bases from T_input's height and every shard's degree bits; the last
shard final, T_input in shard 0 only.  `none` when there is no shard or the ranges end above
`2^zkIdSpaceBits`. -/
def zkShardSpecs (inputHeight : Nat) (dbs : List (Array Nat)) : Option (List ZkShardSpec) :=
  if dbs.isEmpty then none
  else
    let (specs, top) := go inputHeight 0 dbs
    if top > 2 ^ zkIdSpaceBits then none else some specs
where
  /-- The specs from shard `i` on, whose range starts at `top`, and the end of the last range. -/
  go (top i : Nat) : List (Array Nat) → List ZkShardSpec × Nat
    | [] => ([], top)
    | db :: rest =>
      let (specs, last) := go (top + zkStep (i == 0) db) (i + 1) rest
      (⟨if i == 0 then 0 else top, rest.isEmpty, i == 0⟩ :: specs, last)

/-- The ZK AIRs of a shard (`zk_priv_airs`). -/
def ZkShardSpec.zkAirs (s : ZkShardSpec) : List Air := zkShardAirs s.withInput

/-- `zk_priv_pvs`: T_derived `(id_start, is_final)`, T_hint and T_conflict `(id_start)`,
T_input and T_range none. -/
def ZkShardSpec.publicValues (s : ZkShardSpec) : List (List FE) :=
  let st := FE.ofNat s.idStart
  let all := [[], [st, if s.isFinal then FE.one else FE.zero], [st], [st], []]
  if s.withInput then all else all.drop 1

/-- `Σ_i w_i · 2^{db_i − 1}` (true heights) over one ZK batch. -/
def zkWeightedHeight (airs : List Air) (db : Array Nat) : Nat :=
  (List.range airs.length).foldl (fun acc i =>
    acc + (airs.getD i default).countWeight * 2 ^ (db.getD i 0 - 1)) 0

/-- `Σ_i occsPerRow_i · 2^{db_i − 1}` over one ZK batch. -/
def zkLookupRows (airs : List Air) (db : Array Nat) : Nat :=
  (List.range airs.length).foldl (fun acc i =>
    acc + (airs.getD i default).occsPerRow * 2 ^ (db.getD i 0 - 1)) 0

/-- The nesting the random-codeword openings must have, round by round: per matrix, the
number of opening points (`expected_hidden_shape`, `hiding_shape.rs`); every point's vector
has `NUM_RANDOM_CODEWORDS = 4` values.  The preprocessed round (the hiding T_input round) is
present iff some AIR has preprocessed columns, i.e. in shard 0. -/
def hiddenShape (airs : List Air) : List (List Nat) :=
  let k := airs.length
  let nPre := (airs.filter (·.preWidth != 0)).length
  [List.replicate k 1,                  -- random
   List.replicate k 2,                  -- main
   List.replicate (zkNumChunks * k) 1] ++ -- quotient chunks
  (if nPre == 0 then [] else [List.replicate nPre 2]) ++ -- preprocessed
  [List.replicate k 2]                  -- permutation

/-- The random-codeword openings have exactly the shape `hiddenShape airs`. -/
def hiddenShapeOK (airs : List Air) (h : HiddenOpenings) : Bool :=
  let shape := hiddenShape airs
  h.size == shape.length &&
  (h.toList.zip shape).all fun (rnd, pts) =>
    rnd.size == pts.length &&
    (rnd.toList.zip pts).all fun (mat, n) =>
      mat.size == n && mat.all (·.size == numRandomCodewords)

/-- Every structural check of one ZK shard before any hashing: `check_zk_degree_bits`
(`1 ≤ db`, preprocessed heights), `check_shape` (instance counts, randomization present,
per-batch multiplicity bound at the true heights, opened widths, 4 chunks of 3, one terminal
per instance), the permutation commitment and widths, `db + 1 ≤ 32` (the quotient domain
`2^(db+1)` fits the two-adic subgroup; Rust panics beyond), and the random-codeword
opening shape (`hiddenShapeOK`, stricter than Rust). -/
def zkShapeOK (inputDb : Nat) (s : ZkShardSpec) (pf : ZkBatchProof) : Bool :=
  let airs := s.zkAirs
  let k := airs.length
  pf.degreeBits.size == k && pf.instances.size == k && pf.lookupTerminals.size == k &&
  pf.randomCommit.isSome && pf.permutationCommit.isSome &&
  pf.degreeBits.all (fun d => 1 ≤ d && d + 1 ≤ 32) &&
  (!s.withInput || pf.degreeBits[0]! == inputDb) &&
  pf.degreeBits[k - 1]! == zkRangeDb &&
  zkWeightedHeight airs pf.degreeBits < P &&
  hiddenShapeOK airs pf.hiddenOpenings &&
  (List.range k).all fun i =>
    let a := airs.getD i default
    let o := pf.instances[i]!
    o.base.random.isSome && optLen o.base.random == 3 &&
    o.base.traceLocal.size == a.mainWidth &&
    o.base.traceNext.isSome && optLen o.base.traceNext == a.mainWidth &&
    o.base.quotientChunks.size == zkNumChunks &&
    o.base.quotientChunks.all (·.size == 3) &&
    (if a.preWidth == 0 then optLen o.base.preprocessedLocal == 0 &&
        optLen o.base.preprocessedNext == 0
     else optLen o.base.preprocessedLocal == a.preWidth &&
        optLen o.base.preprocessedNext == a.preWidth) &&
    (pf.lookupTerminals[i]!).isSome &&
    o.permutationLocal.size == permWidth a && o.permutationNext.size == permWidth a

/-- `check_cap_sizes` (ZK): main, permutation, quotient, randomization, and every FRI
commit-phase commitment hold exactly one root. -/
def zkCommitsOK (pf : ZkBatchProof) : Bool :=
  pf.mainCommit.size == 1 && pf.quotientCommit.size == 1 &&
  (pf.permutationCommit.getD #[]).size == 1 && (pf.randomCommit.getD #[]).size == 1 &&
  pf.openingProof.commitPhaseCommits.all (·.size == 1)

/-! ## The transcripts -/

/-- `ShardBinding::observe` for a ZK shard: the instance count; per instance
`(log_ext_degree, log_degree, width, num_quotient_chunks) = (db, db − 1, mainWidth, 4)`; the
main commitment; the public values; the preprocessed widths; the preprocessed root if there
is one (`com_F`, shard 0 only). -/
def zkObserveBinding (s : ZkShardSpec) (pf : ZkBatchProof) (preRoot : Option Digest) :
    T Unit := do
  let airs := s.zkAirs
  observeUsize airs.length
  for i in [0:airs.length] do
    let a := airs.getD i default
    let db := pf.degreeBits[i]!
    observeUsize db
    observeUsize (db - 1)
    observeUsize a.mainWidth
    observeUsize zkNumChunks
  observeCommit pf.mainCommit
  for v in s.publicValues do
    observeList v
  for a in airs do
    observeUsize a.preWidth
  match preRoot with
  | some r => observeDigest r
  | none => pure ()

/-- One ZK shard as the verifier sees it: shard 0 carries `com_F` as its preprocessed root,
the others have none. -/
structure ZkShard where
  spec : ZkShardSpec
  proof : ZkBatchProof
  preRoot : Option Digest
  deriving Inhabited

/-- The shared lookup challenges `(α_L, β_L, γ)`. -/
structure ZkShared where
  alphaL : EF3
  betaL : EF3
  gamma : EF3
  deriving Inhabited

/-- `sample_shared_lookup_challenges` under the hiding PCS: tag, shard count, every binding,
then `α_L`, `β_L`, `γ`. -/
def zkSharedTranscript (shards : List ZkShard) : T ZkShared := do
  observeUsize shardTag
  observeUsize shards.length
  for sh in shards do
    zkObserveBinding sh.spec sh.proof sh.preRoot
  let a ← sampleEF
  let b ← sampleEF
  let g ← sampleEF
  pure ⟨a, b, g⟩

/-- The shared challenges, from a fresh challenger. -/
def zkSharedChallenges (shards : List ZkShard) : Prog ZkShared :=
  (zkSharedTranscript shards).run' Challenger.init

/-- A ZK shard's challenges before the PCS check. -/
structure ZkChallenges where
  shared : ZkShared
  alpha : EF3
  zeta : EF3
  deriving Inhabited

/-- A ZK shard transcript up to `ζ`: the binding; `α_L, β_L, γ`
(`observe_shared_perm_challenges`); the permutation commitment and the terminals; `α`; the
quotient commitment; the randomization commitment; `ζ`. -/
def zkBatchTranscript (sh : ZkShard) (shared : ZkShared) : T ZkChallenges := do
  zkObserveBinding sh.spec sh.proof sh.preRoot
  observeEF shared.alphaL
  observeEF shared.betaL
  observeEF shared.gamma
  observeCommit (sh.proof.permutationCommit.getD #[])
  for t in sh.proof.lookupTerminals do
    match t with
    | some x => observeEF x
    | none => pure ()
  let alpha ← sampleEF
  observeCommit sh.proof.quotientCommit
  observeCommit (sh.proof.randomCommit.getD #[])
  let zeta ← sampleEF
  pure ⟨shared, alpha, zeta⟩

/-! ## Opening claims -/

/-- The claims handed to `HidingFriPcs::verify`, in `verify_batch_inner`'s round order, every
matrix over its extended domain (`logSize = db`), next points over the base domain; the
preprocessed round only when the shard has a preprocessed root. -/
def zkOpeningClaims (sh : ZkShard) (zeta : EF3) : List RoundClaim :=
  let pf := sh.proof
  let airs := sh.spec.zkAirs
  let k := airs.length
  let db (i : Nat) := pf.degreeBits[i]!
  let inst (i : Nat) := pf.instances[i]!
  let nxt (i : Nat) := nextPoint (db i - 1) zeta
  let random := (List.range k).map fun i =>
    (⟨db i, [(zeta, (inst i).base.random.getD #[])]⟩ : MatClaim)
  let main := (List.range k).map fun i =>
    ⟨db i, [(zeta, (inst i).base.traceLocal), (nxt i, (inst i).base.traceNext.getD #[])]⟩
  let quot := (List.range k).flatMap fun i =>
    (inst i).base.quotientChunks.toList.map fun ch => (⟨db i, [(zeta, ch)]⟩ : MatClaim)
  let preIdx := (List.range k).filter fun i => (airs.getD i default).preWidth != 0
  let pre := preIdx.map fun i =>
    ⟨db i, [(zeta, (inst i).base.preprocessedLocal.getD #[]),
            (nxt i, (inst i).base.preprocessedNext.getD #[])]⟩
  let perm := (List.range k).map fun i =>
    ⟨db i, [(zeta, (inst i).permutationLocal), (nxt i, (inst i).permutationNext)]⟩
  [⟨pf.randomCommit.getD #[], random⟩, ⟨pf.mainCommit, main⟩, ⟨pf.quotientCommit, quot⟩] ++
  (match sh.preRoot with | some r => [⟨#[r], pre⟩] | none => []) ++
  [⟨pf.permutationCommit.getD #[], perm⟩]

/-- `HidingFriPcs::verify`'s merge: every point's claimed values followed by its
random-codeword openings, nested by round, matrix and point (`none` on a count mismatch,
which `hiddenShapeOK` already excludes). -/
def mergeHidden (rounds : List RoundClaim) (h : HiddenOpenings) : Option (List RoundClaim) :=
  if h.size != rounds.length then none else
  (rounds.zip h.toList).mapM fun (rnd, hr) =>
    if hr.size != rnd.mats.length then none else
    (fun mats => { rnd with mats }) <$> (rnd.mats.zip hr.toList).mapM fun (mat, hm) =>
      if hm.size != mat.points.length then none else
      some { mat with points := (mat.points.zip hm.toList).map fun ((z, v), r) => (z, v ++ r) }

/-! ## The constraint check at `ζ` -/

/-- The variable assignment at `ζ` for instance `i` of a ZK shard: as `assignmentAt`, with
the selectors over the base domain `2^(db − 1)`, and the two ZK variables: `Var.mask` the
offset recomposed from the opened current row's last 3 main columns, `Var.gamma` the shared
terminal-mask challenge. -/
def zkAssignmentAt (sh : ZkShard) (ch : ZkChallenges) (i : Nat) : Var → EF3 :=
  let o := sh.proof.instances[i]!
  let db := sh.proof.degreeBits[i]! - 1
  let z := ch.zeta
  let zh := EF3.powTwo db z - EF3.one
  let gInv := EF3.ofBase (twoAdicGen db).inv
  let pl := recompose o.permutationLocal
  let pn := recompose o.permutationNext
  let pvs := sh.spec.publicValues.getD i []
  let gamma := gammaOf ch.shared.betaL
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
  | .beta => ch.shared.betaL
  | .busPrefix b => ch.shared.alphaL + EF3.ofBase (FE.ofNat (b + 1)) * gamma
  | .terminal => (sh.proof.lookupTerminals[i]!).getD EF3.zero
  | .mask => maskOffset o.base.traceLocal
  | .gamma => ch.shared.gamma

/-- `verify_constraints_with_lookups` for instance `i` of a ZK shard: the folded constraints
(base, fraction pins, masked accumulator) divided by `Z_H(ζ)` over the base domain equal the
quotient recomposed from its 4 chunks. -/
def zkOodOK (sh : ZkShard) (ch : ZkChallenges) (i : Nat) : Bool :=
  let a := sh.spec.zkAirs.getD i default
  let o := sh.proof.instances[i]!
  let db := sh.proof.degreeBits[i]! - 1
  let zh := EF3.powTwo db ch.zeta - EF3.one
  !zh.isZero &&
  let ρ := zkAssignmentAt sh ch i
  let acc := foldConstraints ch.alpha ((zkConstraints a).map (Expr.eval ρ))
  acc * zh.inv == quotientAt db 2 o.base.quotientChunks ch.zeta

/-- The ZK batch's terminal sum. -/
def zkTerminalSum (pf : ZkBatchProof) : EF3 :=
  EF3.sum (pf.lookupTerminals.toList.map fun t => t.getD EF3.zero)

/-- `verify_batch_inner` (ZK) after the shape checks: replay the transcript, run
`HidingFriPcs::verify`, check every instance's constraints at `ζ`; the shard's terminal sum
if all of this passes. -/
def zkVerifyBatchProg (sh : ZkShard) (shared : ZkShared) : Prog (Option EF3) := do
  let (ch, c) ← (zkBatchTranscript sh shared).run Challenger.init
  let some rounds := mergeHidden (zkOpeningClaims sh ch.zeta) sh.proof.hiddenOpenings
    | pure none
  let ok ← (zkPcsVerify rounds sh.proof.openingProof).run' c
  if ok && (List.range sh.spec.zkAirs.length).all (zkOodOK sh ch) then
    pure (some (zkTerminalSum sh.proof))
  else pure none

/-! ## The sharded ZK verifier -/

/-- The cross-shard multiplicity bound at the true heights `2^(db − 1)`. -/
def zkCrossBoundOK (shards : List (ZkShardSpec × ZkBatchProof)) : Bool :=
  (shards.foldl (fun acc (s, pf) => acc + zkWeightedHeight s.zkAirs pf.degreeBits) 0) < P

/-- The LogUp size cap at the true heights `2^(db − 1)`. -/
def zkLogupSizeOK (shards : List (ZkShardSpec × ZkBatchProof)) : Bool :=
  (shards.foldl (fun acc (s, pf) => acc + zkLookupRows s.zkAirs pf.degreeBits) 0) ≤
    2 ^ logupRowsBits

/-- `check_formula_statement`: the certificate's embedded `com_F` is the given one. -/
def ZkFormulaCommitment.same (a b : ZkFormulaCommitment) : Bool :=
  a.logHeight == b.logHeight && a.root.words == b.root.words

/-- The sharded ZK verifier as a program: the statement `com_F` (the `.fcom` file's bytes;
its root and T_input's log height are all the verifier knows of the formula) and the
certificate's bytes.  The layout is computed from the declared degree bits before they are
shape-checked; a malformed list only yields specs that `zkShapeOK` then rejects. -/
def zkVerifyProg (fcomBytes certBytes : ByteArray) : Prog Bool := do
  let some fcom := decodeFormulaCommitment fcomBytes | pure false
  let some cert := decodeZkSharded certBytes | pure false
  if !fcom.same cert.formula then return false
  let proofs := cert.shards.toList.map (·.proof)
  let some specs := zkShardSpecs (2 ^ fcom.logHeight) (proofs.map (·.degreeBits))
    | pure false
  let pairs := specs.zip proofs
  if !pairs.all (fun (_, pf) => zkCommitsOK pf) then return false
  if !pairs.all (fun (s, pf) => zkShapeOK fcom.inputDb s pf) then return false
  if !zkCrossBoundOK pairs then return false
  if !zkLogupSizeOK pairs then return false
  let shards : List ZkShard := pairs.map fun (s, pf) =>
    ⟨s, pf, if s.withInput then some fcom.root else none⟩
  let shared ← zkSharedChallenges shards
  let mut total := EF3.zero
  for sh in shards do
    let some t ← zkVerifyBatchProg sh shared | return false
    total := total + t
  return total.isZero

/-- **The sharded ZK verifier**: `.fcom` bytes and certificate bytes, every permutation call
answered by `perm`, in the monad `m`.  The binary runs
`zkVerify (m := Id) Poseidon2W12.permute` (`--zk`).  Soundness:
`Verifier/V4/Spec/ZkMain.lean`. -/
@[specialize] def zkVerify {m : Type → Type} [Monad m] (perm : S12 → m S12)
    (fcom cert : ByteArray) : m Bool :=
  (zkVerifyProg fcom cert).runWith perm

end Verifier.V4
