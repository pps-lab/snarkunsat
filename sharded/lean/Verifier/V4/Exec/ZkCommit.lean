import Verifier.V4.Exec.FormulaCommitment

/-!
# The ZK statement `com_F` (`.fcom`)

In ZK mode the formula is private (`zk-optimized-lrup`).
The statement is `com_F`: the root of the prover's hiding commitment to T_input's skeleton
(the batch's only preprocessed matrix, committed like a main trace), with T_input's
committed log height.  The verifier takes the root from the statement and never recomputes
it: it holds no formula, so this file computes nothing, it only decodes.

File format (`FormulaCommitment::{to_bytes, from_bytes}`, `lrup-backend-p3/src/zk.rs`): exactly
60 bytes, the magic `LRUPFCM2`, `log_height` as a little-endian `u32` (log2 of T_input's
committed row count, *not* the extended degree), then the root's 6 Goldilocks elements, each a
canonical little-endian `u64`.  Rejected: another length or magic, a non-canonical element,
`log_height > 30` or `2^log_height < ZK_MIN_HEIGHT = 1024` (`check_bounds`).  The older
`LRUPFCM1` committed the 8-column skeleton with the literal range check (`sgn`,
`lit_mag`); such a root commits a matrix this verifier does not read, so the old magic is
refused like any other (`isFcomV1` lets the binary say so by name).

The certificate embeds the same statement (`ZkShardedCertificate::formula`, bincode: the `u32`,
then the 6 words, no length prefix; `V4/Exec/ZkCert.lean`); the verifier requires the two to
be equal (`check_formula_statement`).
-/

namespace Verifier.V4

/-- `SALT_ELEMS` (`zk_config.rs`): salt elements per committed Merkle leaf. -/
def saltElems : Nat := 4

/-- T_range's ZK `degree_bits` (extended degree), fixed by the verifier: `RANGE_BITS + 1 = 21`
(`check_zk_degree_bits`). -/
def zkRangeDb : Nat := rangeBits + 1

/-- `log2(ZK_MIN_HEIGHT)` (`zk_config.rs`, `ZK_MIN_HEIGHT = 1024`). -/
def zkMinLogHeight : Nat := 10

/-- `MAX_INPUT_LOG_HEIGHT` (`zk.rs`). -/
def zkMaxLogHeight : Nat := 30

/-- `com_F`: T_input's committed log height and the root of its hiding commitment. -/
structure ZkFormulaCommitment where
  logHeight : Nat
  root : Digest
  deriving Inhabited

/-- T_input's ZK `degree_bits` (extended degree) under `com_F`: `log_height + 1`. -/
def ZkFormulaCommitment.inputDb (f : ZkFormulaCommitment) : Nat := f.logHeight + 1

/-- The ASCII bytes of `LRUPFCM2`. -/
def fcomMagic : List UInt8 := "LRUPFCM2".toUTF8.toList

/-- The magic of the earlier `.fcom` format (8-column skeleton, literal range check), refused. -/
def fcomMagicV1 : List UInt8 := "LRUPFCM1".toUTF8.toList

/-- The bytes start with the old `.fcom` magic `LRUPFCM1` (refused, never decoded). -/
def isFcomV1 (b : ByteArray) : Bool := (b.extract 0 8).toList == fcomMagicV1

/-- `FormulaCommitment::LEN`. -/
def fcomLen : Nat := 8 + 4 + 8 * 6

/-- The statement's body: `log_height` (`u32`), then the 6 canonical root words. -/
def ParserCommitment.fcomBody : Verifier.Parser ZkFormulaCommitment := do
  let logHeight ← Verifier.Parser.u32
  let root ← Parser3.digest
  pure { logHeight, root }

/-- `FormulaCommitment::from_bytes`: the 60-byte `.fcom` file. -/
def decodeFormulaCommitment (b : ByteArray) : Option ZkFormulaCommitment :=
  if b.size != fcomLen || b.data.toList.take 8 != fcomMagic then none
  else match ParserCommitment.fcomBody b 8 with
    | some (f, _) =>
      if zkMinLogHeight ≤ f.logHeight && f.logHeight ≤ zkMaxLogHeight then some f else none
    | none => none

/-- `FormulaCommitment::to_bytes` (tests only). -/
def encodeFormulaCommitment (f : ZkFormulaCommitment) : ByteArray :=
  ⟨(fcomMagic ++ (List.range 4).map (fun k => (f.logHeight / 256 ^ k % 256).toUInt8) ++
    f.root.words.flatMap le64).toArray⟩

end Verifier.V4
