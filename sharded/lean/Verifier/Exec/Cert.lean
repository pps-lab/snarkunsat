import Verifier.Exec.Ext
import Verifier.Exec.Poseidon2

/-!
# The certificate: data types and the bincode decoder

`lrup_backend_p3::Certificate { batch_proof: BatchProof<MyConfig>, id_end: u32 }`, serialized
by `bincode 1` with its default configuration: little-endian fixed-width integers, `u64`
lengths before every `Vec`, a one-byte tag before every `Option`, fixed-size arrays and
tuples with no length, `PhantomData` as nothing.  Field order follows the `serde`-derived
structs of `p3-batch-stark 0.6.3 proof.rs`, `p3-uni-stark proof.rs`, `p3-fri proof.rs` and
`p3-commit mmcs.rs`.  As in `Goldilocks::deserialize`, a base element `≥ p` is rejected.

The decoder is a total function to `Option`; anything malformed, and any trailing bytes,
is a rejection.
-/

namespace Verifier

/-- A Merkle cap; with `cap_height = 0` it holds exactly one root. -/
abbrev Commitment := Array Digest

structure OpenedValues where
  traceLocal : Array EF
  traceNext : Option (Array EF)
  preprocessedLocal : Option (Array EF)
  preprocessedNext : Option (Array EF)
  quotientChunks : Array (Array EF)
  random : Option (Array EF)
  deriving Inhabited

structure InstanceOpenings where
  base : OpenedValues
  permutationLocal : Array EF
  permutationNext : Array EF
  deriving Inhabited

structure BatchOpening where
  openedValues : Array (Array FE)
  openingProof : Array Digest
  deriving Inhabited

structure CommitPhaseStep where
  logArity : Nat
  siblingValues : Array EF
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
  finalPoly : Array EF
  queryPowWitness : FE
  deriving Inhabited

structure BatchProof where
  mainCommit : Commitment
  permutationCommit : Option Commitment
  quotientCommit : Commitment
  randomCommit : Option Commitment
  instances : Array InstanceOpenings
  openingProof : FriProof
  lookupTerminals : Array (Option EF)
  degreeBits : Array Nat
  deriving Inhabited

structure Certificate where
  proof : BatchProof
  idEnd : Nat
  deriving Inhabited

/-! ## The decoder -/

/-- A parser over a byte array: position in, value and new position out. -/
abbrev Parser (α : Type) := ByteArray → Nat → Option (α × Nat)

namespace Parser

@[inline] def pure' (a : α) : Parser α := fun _ i => some (a, i)

@[inline] def bind' (p : Parser α) (f : α → Parser β) : Parser β := fun b i =>
  match p b i with
  | none => none
  | some (a, j) => f a b j

instance : Monad Parser where
  pure := pure'
  bind := bind'

@[inline] def fail : Parser α := fun _ _ => none

/-- Little-endian unsigned integer of `n` bytes. -/
def uintLE (n : Nat) : Parser Nat := fun b i =>
  if i + n ≤ b.size then
    some ((List.range n).foldr (fun k acc => acc * 256 + (b.get! (i + k)).toNat) 0, i + n)
  else none

def u8 : Parser Nat := uintLE 1
def u32 : Parser Nat := uintLE 4
def u64 : Parser Nat := uintLE 8

/-- A Goldilocks element; non-canonical encodings are rejected. -/
def gl : Parser FE := do
  let v ← u64
  if v < P then pure ⟨v.toUInt64⟩ else fail

def ef : Parser EF := do
  let a ← gl
  let b ← gl
  pure ⟨a, b⟩

def digest : Parser Digest := do
  let a ← gl
  let b ← gl
  let c ← gl
  let d ← gl
  pure (a, b, c, d)

/-- `n` repetitions, with structural recursion on `n`. -/
def countAux (p : Parser α) : Nat → Array α → Parser (Array α)
  | 0, acc => pure acc
  | n + 1, acc => do
    let a ← p
    countAux p n (acc.push a)

def count (p : Parser α) (n : Nat) : Parser (Array α) := countAux p n #[]

/-- A `Vec<T>`: `u64` length, then the elements.  A length that cannot possibly fit in the
remaining bytes is rejected before any allocation. -/
def vec (p : Parser α) : Parser (Array α) := fun b i =>
  match u64 b i with
  | none => none
  | some (n, j) => if n ≤ b.size - j then count p n b j else none

def option (p : Parser α) : Parser (Option α) := do
  let t ← u8
  if t == 0 then pure none
  else if t == 1 then do let a ← p; pure (some a)
  else fail

def commitment : Parser Commitment := vec digest

def openedValues : Parser OpenedValues := do
  let traceLocal ← vec ef
  let traceNext ← option (vec ef)
  let preprocessedLocal ← option (vec ef)
  let preprocessedNext ← option (vec ef)
  let quotientChunks ← vec (vec ef)
  let random ← option (vec ef)
  pure { traceLocal, traceNext, preprocessedLocal, preprocessedNext, quotientChunks, random }

def instanceOpenings : Parser InstanceOpenings := do
  let base ← openedValues
  let permutationLocal ← vec ef
  let permutationNext ← vec ef
  pure { base, permutationLocal, permutationNext }

def batchOpening : Parser BatchOpening := do
  let openedValues ← vec (vec gl)
  let openingProof ← vec digest
  pure { openedValues, openingProof }

def commitPhaseStep : Parser CommitPhaseStep := do
  let logArity ← u8
  let siblingValues ← vec ef
  let openingProof ← vec digest
  pure { logArity, siblingValues, openingProof }

def queryProof : Parser QueryProof := do
  let inputProof ← vec batchOpening
  let commitPhaseOpenings ← vec commitPhaseStep
  pure { inputProof, commitPhaseOpenings }

def friProof : Parser FriProof := do
  let commitPhaseCommits ← vec commitment
  let commitPowWitnesses ← vec gl
  let queryProofs ← vec queryProof
  let finalPoly ← vec ef
  let queryPowWitness ← gl
  pure { commitPhaseCommits, commitPowWitnesses, queryProofs, finalPoly, queryPowWitness }

def batchProof : Parser BatchProof := do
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

def certificate : Parser Certificate := do
  let proof ← batchProof
  let idEnd ← u32
  pure { proof, idEnd }

end Parser

/-- Decode a certificate; trailing bytes are a rejection. -/
def decodeCertificate (b : ByteArray) : Option Certificate :=
  match Parser.certificate b 0 with
  | some (c, j) => if j == b.size then some c else none
  | none => none

end Verifier
