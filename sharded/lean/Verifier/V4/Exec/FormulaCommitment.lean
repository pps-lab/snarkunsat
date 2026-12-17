import Verifier.V4.Exec.Verify

/-!
# One-time setup: the formula commitment

`verifySharded` recomputes, on every run, two commitments that depend on the formula alone:
shard 0's preprocessed root (`preRootWithInput`: the low-degree extension of one row per
literal, and of the range column, then their Merkle tree) and every other shard's
(`preRootRngOnly`: range alone).  `setup` computes them once per formula and outputs a
`FormulaCommitment`: the two roots, and the two numbers the verifier needs of the formula
(`firstDerivedId`, `inputDb`).  `verifyWithCommitment com` is the sharded verifier reading
these from `com`; it never sees the formula.  (Plonky3 calls the same data, the commitment to
the preprocessed traces and their sizes, the `PreprocessedVerifierKey`.  Nothing in it is
secret, and no trusted party is involved: it is a public, deterministic function of the
formula.)

`starkunsat-verify-v4 --setup <formula.cnf> <formula.commit>` writes `encodeCommitment` of
`setup (m := Id) Poseidon2W12.permute`'s output; `starkunsat-verify-v4 <formula.commit>
<certificate>` runs `verifyWithCommitment (m := Id) Poseidon2W12.permute` on
`decodeCommitment` of that file.  The soundness theorem (`Verifier.V4.soundness_sharded`) is
about `setup` followed by `verifyWithCommitment`: a commitment file is covered only if it is
`setup`'s output for the formula, so it must be trusted exactly as far as the formula it
stands for (compute it yourself, or recompute it to check one you were given).
-/

namespace Verifier.V4

/-- What the sharded verifier needs of the formula: its preprocessed roots and two sizes. -/
structure FormulaCommitment where
  /-- `firstDerivedId cnf`: the first derived clause id, `#clauses + 1`. -/
  firstDerivedId : Nat
  /-- `inputDb cnf`: the log height of the input table. -/
  inputDb : Nat
  /-- `preRootWithInput cnf`: shard 0's preprocessed root (input and range). -/
  rootIn : Digest
  /-- `preRootRngOnly`: every other shard's preprocessed root (range alone). -/
  rootRng : Digest
  deriving Inhabited

/-- The setup as a program: parse the formula, check it, commit to its preprocessed
traces.  `none` exactly where `verifyShardedProg` rejects every certificate on the formula
alone. -/
def setupProg (cnfText : String) : Prog (Option FormulaCommitment) := do
  let some cnf := parseDimacs cnfText | pure none
  if !cnfOK cnf then return none
  let rootIn ← preRootWithInput cnf
  let rootRng ← preRootRngOnly
  pure (some ⟨firstDerivedId cnf, inputDb cnf, rootIn, rootRng⟩)

/-- The sharded verifier against a formula commitment, as a program: `verifyShardedProg`
after the formula checks, with the preprocessed roots read from the commitment.  No
commitment is a rejection. -/
def verifyWithCommitmentProg (com : Option FormulaCommitment) (certBytes : ByteArray) :
    Prog Bool := do
  let some com := com | pure false
  let some certs := decodeSharded certBytes | pure false
  let some specs := shardSpecs com.firstDerivedId (certs.toList.map (·.idEnd)) | pure false
  let pairs := specs.zip (certs.toList.map (·.proof))
  if !pairs.all (fun (s, pf) => shapeOKDb com.inputDb s pf) then return false
  if !pairs.all (fun (_, pf) => commitsOK pf) then return false
  if !crossBoundOK pairs then return false
  if !logupSizeOK pairs then return false
  let shards : List Shard := pairs.map fun (s, pf) =>
    ⟨s, pf, if s.withInput then com.rootIn else com.rootRng⟩
  let shared ← sharedChallenges shards
  let mut total := EF3.zero
  for sh in shards do
    let some t ← verifyBatchProg sh (some shared) | return false
    total := total + t
  return total.isZero

/-! ## Against a given permutation -/

/-- **The setup**, every permutation call answered by `perm`, in the monad `m`.  The binary
runs `setup (m := Id) Poseidon2W12.permute`. -/
@[specialize] def setup {m : Type → Type} [Monad m] (perm : S12 → m S12)
    (cnfText : String) : m (Option FormulaCommitment) :=
  (setupProg cnfText).runWith perm

/-- **The sharded verifier against a formula commitment**, every permutation call answered
by `perm`, in the monad `m`.  The binary runs
`verifyWithCommitment (m := Id) Poseidon2W12.permute`. -/
@[specialize] def verifyWithCommitment {m : Type → Type} [Monad m] (perm : S12 → m S12)
    (com : Option FormulaCommitment) (certBytes : ByteArray) : m Bool :=
  (verifyWithCommitmentProg com certBytes).runWith perm

/-! ## The commitment file

The magic `LRUPCOM1`, then `firstDerivedId` and `inputDb` as `u64`, then the twelve words of
`rootIn` and `rootRng`, each a little-endian `u64` written as is (a word need not be
canonical, so none is reduced). -/

/-- The commitment file's magic, the ASCII bytes of `LRUPCOM1`. -/
def commitmentMagic : List UInt8 := [0x4C, 0x52, 0x55, 0x50, 0x43, 0x4F, 0x4D, 0x31]

/-- A little-endian `u64`. -/
def le64 (n : Nat) : List UInt8 := (List.range 8).map fun k => (n / 256 ^ k % 256).toUInt8

/-- A digest's six words. -/
def Digest.words (d : Digest) : List Nat := d.toList.map (·.v.toNat)

/-- The commitment file of `com`. -/
def encodeCommitment (com : FormulaCommitment) : ByteArray :=
  ⟨(commitmentMagic ++ ([com.firstDerivedId, com.inputDb] ++ com.rootIn.words ++
    com.rootRng.words).flatMap le64).toArray⟩

namespace ParserCommitment

open Verifier.Parser

/-- A 64-bit word as is. -/
def word : Verifier.Parser FE := do
  let v ← u64
  pure ⟨v.toUInt64⟩

def digest : Verifier.Parser Digest := do
  let a ← word
  let b ← word
  let c ← word
  let d ← word
  let e ← word
  let f ← word
  pure ⟨a, b, c, d, e, f⟩

def commitment : Verifier.Parser FormulaCommitment := do
  let firstDerivedId ← u64
  let inputDb ← u64
  let rootIn ← digest
  let rootRng ← digest
  pure { firstDerivedId, inputDb, rootIn, rootRng }

end ParserCommitment

/-- Decode a commitment file: the magic, then the commitment; trailing bytes are a
rejection. -/
def decodeCommitment (b : ByteArray) : Option FormulaCommitment :=
  if b.data.toList.take 8 != commitmentMagic then none
  else match ParserCommitment.commitment b 8 with
    | some (k, j) => if j == b.size then some k else none
    | none => none

end Verifier.V4
