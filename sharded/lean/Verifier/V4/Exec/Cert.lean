import Verifier.Exec.Cert
import Verifier.V4.Exec.Ext3
import Verifier.V4.Exec.Poseidon2

/-!
# The v4 certificates: data types and the bincode decoder

The sharded wire format (`lrup-backend-p3`, spec v4.1, `sharded.rs`):
`ShardedCertificate { shards: Vec<ShardCertificate> }` with
`ShardCertificate { batch_proof: BatchProof<MyConfig>, id_end: u32 }`, serialized as the
8-byte magic `LRUPSHD1` followed by `bincode 1` with its default configuration
(little-endian fixed-width integers, `u64` lengths before every `Vec`, a one-byte tag before
every `Option`, fixed-size arrays with no length).  The monolithic `Certificate` (`lib.rs`)
is not accepted.

`BatchProof` is the `p3-batch-stark` 0.6.3 struct, unchanged by the fork (`proof.rs`): field
order as in `Exec/Cert.lean`, but an extension element is now **3** base elements and a
digest **6**.  A base element `≥ p` is rejected (`Goldilocks::deserialize`).  The decoders
are total functions to `Option`; anything malformed, and any trailing bytes, is a rejection.
(Rust's `bincode::deserialize` allows trailing bytes; rejecting them only makes this decoder
stricter.)
The generic parser combinators (`Parser`, `u8`, `u32`, `u64`, `gl`, `vec`, `option`, …)
are shared (`Verifier/Exec/Cert.lean`).
-/

namespace Verifier.V4

open Verifier.Parser

/-- A Merkle cap; with `cap_height = 0` the honest prover sends exactly one root. -/
abbrev Commitment := Array Digest

structure OpenedValues where
  traceLocal : Array EF3
  traceNext : Option (Array EF3)
  preprocessedLocal : Option (Array EF3)
  preprocessedNext : Option (Array EF3)
  quotientChunks : Array (Array EF3)
  random : Option (Array EF3)
  deriving Inhabited

structure InstanceOpenings where
  base : OpenedValues
  permutationLocal : Array EF3
  permutationNext : Array EF3
  deriving Inhabited

structure BatchOpening where
  openedValues : Array (Array FE)
  openingProof : Array Digest
  deriving Inhabited

structure CommitPhaseStep where
  logArity : Nat
  siblingValues : Array EF3
  openingProof : Array Digest
  deriving Inhabited

structure QueryProof where
  inputProof : Array BatchOpening
  commitPhaseOpenings : Array CommitPhaseStep
  deriving Inhabited

structure FriProof where
  commitPhaseCommits : Array Commitment
  commitPowWitnesses : Array FE
  queryProofs : Array QueryProof
  finalPoly : Array EF3
  queryPowWitness : FE
  deriving Inhabited

structure BatchProof where
  mainCommit : Commitment
  permutationCommit : Option Commitment
  quotientCommit : Commitment
  randomCommit : Option Commitment
  instances : Array InstanceOpenings
  openingProof : FriProof
  lookupTerminals : Array (Option EF3)
  degreeBits : Array Nat
  deriving Inhabited

/-- One batch proof and its `id_end` claim (`ShardCertificate`). -/
structure ShardCert where
  proof : BatchProof
  idEnd : Nat
  deriving Inhabited

/-! ## The decoder -/

namespace Parser3

def ef : Verifier.Parser EF3 := do
  let a ← gl
  let b ← gl
  let c ← gl
  pure ⟨a, b, c⟩

def digest : Verifier.Parser Digest := do
  let a ← gl
  let b ← gl
  let c ← gl
  let d ← gl
  let e ← gl
  let f ← gl
  pure ⟨a, b, c, d, e, f⟩

def commitment : Verifier.Parser Commitment := vec digest

def openedValues : Verifier.Parser OpenedValues := do
  let traceLocal ← vec ef
  let traceNext ← option (vec ef)
  let preprocessedLocal ← option (vec ef)
  let preprocessedNext ← option (vec ef)
  let quotientChunks ← vec (vec ef)
  let random ← option (vec ef)
  pure { traceLocal, traceNext, preprocessedLocal, preprocessedNext, quotientChunks, random }

def instanceOpenings : Verifier.Parser InstanceOpenings := do
  let base ← openedValues
  let permutationLocal ← vec ef
  let permutationNext ← vec ef
  pure { base, permutationLocal, permutationNext }

def batchOpening : Verifier.Parser BatchOpening := do
  let openedValues ← vec (vec gl)
  let openingProof ← vec digest
  pure { openedValues, openingProof }

def commitPhaseStep : Verifier.Parser CommitPhaseStep := do
  let logArity ← u8
  let siblingValues ← vec ef
  let openingProof ← vec digest
  pure { logArity, siblingValues, openingProof }

def queryProof : Verifier.Parser QueryProof := do
  let inputProof ← vec batchOpening
  let commitPhaseOpenings ← vec commitPhaseStep
  pure { inputProof, commitPhaseOpenings }

def friProof : Verifier.Parser FriProof := do
  let commitPhaseCommits ← vec commitment
  let commitPowWitnesses ← vec gl
  let queryProofs ← vec queryProof
  let finalPoly ← vec ef
  let queryPowWitness ← gl
  pure { commitPhaseCommits, commitPowWitnesses, queryProofs, finalPoly, queryPowWitness }

def batchProof : Verifier.Parser BatchProof := do
  let mainCommit ← commitment
  let permutationCommit ← option commitment
  let quotientCommit ← commitment
  let randomCommit ← option commitment
  let instances ← vec instanceOpenings
  let openingProof ← friProof
  let lookupTerminals ← vec (option ef)
  let degreeBits ← vec u64
  pure { mainCommit, permutationCommit, quotientCommit, randomCommit, instances,
         openingProof, lookupTerminals, degreeBits }

def shardCert : Verifier.Parser ShardCert := do
  let proof ← batchProof
  let idEnd ← u32
  pure { proof, idEnd }

end Parser3

/-- `ShardedCertificate::MAGIC = b"LRUPSHD1"`. -/
def shardMagic : List UInt8 := "LRUPSHD1".toUTF8.toList

/-- `ShardedCertificate::is_sharded`: the bytes start with the magic. -/
def isSharded (b : ByteArray) : Bool := (b.extract 0 8).toList == shardMagic

/-- Decode a `ShardedCertificate`: the magic, then `Vec<ShardCertificate>`; trailing bytes
are a rejection. -/
def decodeSharded (b : ByteArray) : Option (Array ShardCert) :=
  if !isSharded b then none
  else match vec Parser3.shardCert b 8 with
    | some (c, j) => if j == b.size then some c else none
    | none => none

end Verifier.V4
