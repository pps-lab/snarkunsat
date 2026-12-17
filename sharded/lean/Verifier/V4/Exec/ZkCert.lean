import Verifier.V4.Exec.ZkCommit

/-!
# The sharded ZK certificates: data types and the bincode decoder

`ZkShardedCertificate` of `zk-optimized-lrup` (`sharded.rs`; private formula and private
shard boundaries), serialized as the 8-byte magic `LRUPZKS4` and
then `bincode 1` (default configuration, as `V4/Exec/Cert.lean`) of `{ formula:
FormulaCommitment, shards: Vec<ZkShardCertificate> }`: the statement `com_F` (`log_height:
u32`, then `root: [u64; 6]`, no length prefix; `V4/Exec/ZkCommit.lean`), then the shards, each
`{ batch_proof: BatchProof<ZkConfig> }` and nothing else: a shard's line range is private, and
the verifier derives every shard's id base from the declared table heights
(`V4/Exec/ZkVerify.lean`).  (`LRUPZKS1` was the public-formula format, without `com_F`;
`LRUPZKS2` the private formula with the 8-column skeleton and the literal range check; `LRUPZKS3` the private formula with public shard
boundaries, every shard followed by its `id_end: u32`.  None is accepted.)

`BatchProof<ZkConfig>` has the field order of the non-ZK one; the types differ where the
hiding PCS (`HidingFriPcs`, `p3-fri 0.6.3 hiding_pcs.rs`) and the hiding MMCS
(`MerkleTreeHidingMmcs<…, SALT_ELEMS = 4>`, `p3-merkle-tree 0.6.3 hiding_mmcs.rs`) put
their own types:

* `commitments.random` is present (the randomization polynomials), and so is every
  instance's `opened_values.random` (its first `DIMENSION = 3` columns at `ζ`);
* `opening_proof` is the pair `(OpenedValues<Challenge>, FriProof)`: first the openings of the
  random codewords `HidingFriPcs::open_with_preprocessing` stripped from the public opened
  values, nested by round, matrix and point (`Vec<Vec<Vec<Vec<Challenge>>>>`;
  `NUM_RANDOM_CODEWORDS = 4` per point, none in the preprocessed round), then the FRI proof;
* every `BatchOpening`'s proof, and every commit-phase step's (`ExtensionMmcs` over the
  hiding MMCS), is `(salts: Vec<Vec<Val>>, siblings: Vec<[Val; 6]>)`: one salt row per opened
  matrix row, then the Merkle path.

Everything else (extension elements as 3 `u64`, digests as 6, `Option` tags, `u64` lengths,
`u8` log-arities, `u64` degree bits, a base element `≥ p` rejected) is as in
`V4/Exec/Cert.lean`, whose combinators and `OpenedValues`/`InstanceOpenings` are reused.
Trailing bytes are a rejection.
-/

namespace Verifier.V4

open Verifier.Parser

/-- A hiding-MMCS batch opening: the opened rows, one salt row per opened row, the path. -/
structure ZkBatchOpening where
  openedValues : Array (Array FE)
  salts : Array (Array FE)
  openingProof : Array Digest
  deriving Inhabited

/-- A commit-phase step whose opening carries salts. -/
structure ZkCommitPhaseStep where
  logArity : Nat
  siblingValues : Array EF3
  salts : Array (Array FE)
  openingProof : Array Digest
  deriving Inhabited

structure ZkQueryProof where
  inputProof : Array ZkBatchOpening
  commitPhaseOpenings : Array ZkCommitPhaseStep
  deriving Inhabited

structure ZkFriProof where
  commitPhaseCommits : Array Commitment
  commitPowWitnesses : Array FE
  queryProofs : Array ZkQueryProof
  finalPoly : Array EF3
  queryPowWitness : FE
  deriving Inhabited

/-- The random-codeword openings, by round, matrix and point. -/
abbrev HiddenOpenings := Array (Array (Array (Array EF3)))

structure ZkBatchProof where
  mainCommit : Commitment
  permutationCommit : Option Commitment
  quotientCommit : Commitment
  randomCommit : Option Commitment
  instances : Array InstanceOpenings
  hiddenOpenings : HiddenOpenings
  openingProof : ZkFriProof
  lookupTerminals : Array (Option EF3)
  degreeBits : Array Nat
  deriving Inhabited

/-- One shard of a certificate: its ZK batch proof (no `id_end`: the line range is private). -/
structure ZkShardCert where
  proof : ZkBatchProof
  deriving Inhabited

namespace ParserZk

def batchOpening : Verifier.Parser ZkBatchOpening := do
  let openedValues ← vec (vec gl)
  let salts ← vec (vec gl)
  let openingProof ← vec Parser3.digest
  pure { openedValues, salts, openingProof }

def commitPhaseStep : Verifier.Parser ZkCommitPhaseStep := do
  let logArity ← u8
  let siblingValues ← vec Parser3.ef
  let salts ← vec (vec gl)
  let openingProof ← vec Parser3.digest
  pure { logArity, siblingValues, salts, openingProof }

def queryProof : Verifier.Parser ZkQueryProof := do
  let inputProof ← vec batchOpening
  let commitPhaseOpenings ← vec commitPhaseStep
  pure { inputProof, commitPhaseOpenings }

def friProof : Verifier.Parser ZkFriProof := do
  let commitPhaseCommits ← vec Parser3.commitment
  let commitPowWitnesses ← vec gl
  let queryProofs ← vec queryProof
  let finalPoly ← vec Parser3.ef
  let queryPowWitness ← gl
  pure { commitPhaseCommits, commitPowWitnesses, queryProofs, finalPoly, queryPowWitness }

def batchProof : Verifier.Parser ZkBatchProof := do
  let mainCommit ← Parser3.commitment
  let permutationCommit ← option Parser3.commitment
  let quotientCommit ← Parser3.commitment
  let randomCommit ← option Parser3.commitment
  let instances ← vec Parser3.instanceOpenings
  let hiddenOpenings ← vec (vec (vec (vec Parser3.ef)))
  let openingProof ← friProof
  let lookupTerminals ← vec (option Parser3.ef)
  let degreeBits ← vec u64
  pure { mainCommit, permutationCommit, quotientCommit, randomCommit, instances,
         hiddenOpenings, openingProof, lookupTerminals, degreeBits }

def shardCert : Verifier.Parser ZkShardCert := do
  let proof ← batchProof
  pure { proof }

end ParserZk

/-- `ZkShardedCertificate::MAGIC = b"LRUPZKS4"`. -/
def zkShardMagic : List UInt8 := "LRUPZKS4".toUTF8.toList

/-- The public-formula format's magic `LRUPZKS1` (refused, never decoded). -/
def zkShardMagicV1 : List UInt8 := "LRUPZKS1".toUTF8.toList

/-- The magic `LRUPZKS2` of the private-formula format with the literal range check (refused,
never decoded). -/
def zkShardMagicV2 : List UInt8 := "LRUPZKS2".toUTF8.toList

/-- The magic `LRUPZKS3` of the private-formula format with public shard boundaries (refused,
never decoded). -/
def zkShardMagicV3 : List UInt8 := "LRUPZKS3".toUTF8.toList

/-- `ZkShardedCertificate::is_sharded`: the bytes start with the ZK magic. -/
def isZkSharded (b : ByteArray) : Bool := (b.extract 0 8).toList == zkShardMagic

/-- The bytes start with the old public-formula ZK magic `LRUPZKS1`. -/
def isZkShardedV1 (b : ByteArray) : Bool := (b.extract 0 8).toList == zkShardMagicV1

/-- The bytes start with the old range-check ZK magic `LRUPZKS2`. -/
def isZkShardedV2 (b : ByteArray) : Bool := (b.extract 0 8).toList == zkShardMagicV2

/-- The bytes start with the old public-boundary ZK magic `LRUPZKS3`. -/
def isZkShardedV3 (b : ByteArray) : Bool := (b.extract 0 8).toList == zkShardMagicV3

/-- A decoded sharded ZK certificate: the embedded statement and the shards. -/
structure ZkShardedCert where
  formula : ZkFormulaCommitment
  shards : Array ZkShardCert
  deriving Inhabited

/-- Decode a `ZkShardedCertificate`: the magic, the embedded `com_F` (a non-canonical root
word is a rejection: it cannot equal a decoded `.fcom`), then `Vec<ZkShardCertificate>`, each
a batch proof and nothing else; trailing bytes are a rejection. -/
def decodeZkSharded (b : ByteArray) : Option ZkShardedCert :=
  if !isZkSharded b then none
  else
    let p : Verifier.Parser ZkShardedCert := do
      let formula ← ParserCommitment.fcomBody
      let shards ← vec ParserZk.shardCert
      pure { formula, shards }
    match p b 8 with
    | some (c, j) => if j == b.size then some c else none
    | none => none

end Verifier.V4
