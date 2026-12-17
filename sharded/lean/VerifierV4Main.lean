import Verifier.V4.Exec.FormulaCommitment
import Verifier.V4.Exec.ZkVerify

/-!
# `starkunsat-verify-v4`

```
starkunsat-verify-v4 --setup <formula.cnf> <formula.commit>
starkunsat-verify-v4 <formula.commit> <certificate>
starkunsat-verify-v4 --commits <certificate>
starkunsat-verify-v4 --zk <certificate.fcom> <zk-certificate>
```

`--setup` runs `setup (m := Id) Poseidon2W12.permute` once per formula — parse and check it,
commit to its preprocessed traces — and writes the formula commitment (`encodeCommitment`,
`V4/Exec/FormulaCommitment.lean`).  Verification runs
`verifyWithCommitment (m := Id) Poseidon2W12.permute` on `decodeCommitment` of the commitment
file and the certificate, and reports the verdict; exit code `0` iff the certificate is
accepted.  `setup` followed by `verifyWithCommitment`, with the calls answered by a random
permutation, is what the soundness theorem (`Verifier.V4.soundness_sharded`) is about, so a
commitment file is covered when it is `--setup`'s output for the formula.  Only sharded certificates
(magic `LRUPSHD1`) are accepted; a one-shard certificate is a whole refutation.  `--commits`
is a diagnostic, below.

`--zk` is the zero-knowledge sharded verifier with a private formula and private shard
boundaries (`V4/Exec/ZkVerify.lean`, certificates `LRUPZKS4`): its statement is the formula
commitment `com_F` written by the prover (`zk-starkunsat --prove --zk -o C` writes `C.fcom`;
magic `LRUPFCM2`, 60 bytes, `V4/Exec/ZkCommit.lean`); no CNF is read and no commitment
computed.  Its soundness theorem is `Verifier.V4.soundness_sharded_zk_adaptive`
(`Verifier/V4/Spec/ZkMain.lean`).  Refused before verifying (exit code `2`): a non-ZK sharded
certificate (`LRUPSHD1`) or an old-format ZK certificate (`LRUPZKS1`, public formula;
`LRUPZKS2`, the 8-column skeleton with the literal range check; `LRUPZKS3`, public shard
boundaries) under `--zk`; a ZK certificate without `--zk`; anything but a `.fcom` (a CNF, a
`LRUPCOM1` commitment, an old-format `LRUPFCM1` commitment) as the statement under `--zk`,
and a `.fcom` without `--zk`.
-/

open Verifier.V4

/-- `--commits`: decode a sharded certificate and report `commitsOK` per shard (every
commitment a single root); the verifier rejects whenever one is `false`.  Exit code `0` iff
all hold. -/
def commits (b : ByteArray) : IO UInt32 := do
  match decodeSharded b with
  | none => IO.println "DECODE ERROR"; pure 2
  | some cs =>
    for c in cs, k in [0:cs.size] do
      let pf := c.proof
      IO.println s!"shard {k}: commitsOK {commitsOK pf}: main {pf.mainCommit.size}, permutation {(pf.permutationCommit.getD #[]).size}, quotient {pf.quotientCommit.size}, commit phase {pf.openingProof.commitPhaseCommits.toList.map (·.size)}"
    pure (if cs.all (commitsOK ·.proof) then 0 else 1)

/-- The setup, as an `IO` action, so that it is evaluated where it is timed. -/
@[noinline] def evalSetup (cnfText : String) : IO (Option FormulaCommitment) :=
  pure (setup (m := Id) Poseidon2W12.permute cnfText)

/-- The verdict, as an `IO` action, so that it is evaluated where it is timed. -/
@[noinline] def evalVerify (comBytes certBytes : ByteArray) : IO Bool :=
  pure (verifyWithCommitment (m := Id) Poseidon2W12.permute (decodeCommitment comBytes) certBytes)

/-- The ZK verdict, as an `IO` action, so that it is evaluated where it is timed. -/
@[noinline] def evalZkVerify (fcomBytes certBytes : ByteArray) : IO Bool :=
  pure (zkVerify (m := Id) Poseidon2W12.permute fcomBytes certBytes)

def usage : IO UInt32 := do
  IO.eprintln "usage: starkunsat-verify-v4 --setup <formula.cnf> <formula.commit>
       starkunsat-verify-v4 <formula.commit> <certificate>
       starkunsat-verify-v4 --commits <certificate>
       starkunsat-verify-v4 --zk <certificate.fcom> <zk-certificate>"
  pure 2

def main : List String → IO UInt32
  | ["--setup", cnfPath, comPath] => do
    let cnfText ← IO.FS.readFile cnfPath
    let t0 ← IO.monoMsNow
    let com ← evalSetup cnfText
    let t1 ← IO.monoMsNow
    match com with
    | none =>
      IO.eprintln s!"SETUP FAILED ({t1 - t0} ms): {cnfPath} does not parse as DIMACS or fails cnfOK"
      pure 2
    | some k =>
      -- `commitmentFile_roundtrip`: the file then decodes to `k`
      if !(k.firstDerivedId < 2 ^ 64 && k.inputDb < 2 ^ 64) then
        IO.eprintln "SETUP FAILED: the formula is too large for the commitment file"
        return 2
      IO.FS.writeBinFile comPath (encodeCommitment k)
      IO.println s!"SETUP done in {t1 - t0} ms: wrote {comPath}"
      pure 0
  | ["--commits", certPath] => do commits (← IO.FS.readBinFile certPath)
  | ["--zk", fcomPath, certPath] => do
    let fcomBytes ← IO.FS.readBinFile fcomPath
    if (decodeFormulaCommitment fcomBytes).isNone then
      if isFcomV1 fcomBytes then
        IO.eprintln s!"{fcomPath} is an old-format formula commitment (LRUPFCM1: 8-column T_input skeleton with the literal range check), not accepted by this verifier (LRUPFCM2); prove again"
      else if (decodeCommitment fcomBytes).isSome then
        IO.eprintln s!"{fcomPath} is a non-ZK formula commitment (LRUPCOM1); under --zk the formula is private: give the certificate's formula commitment (<certificate>.fcom, written by zk-starkunsat --prove --zk)"
      else
        IO.eprintln s!"{fcomPath} is not a formula commitment (.fcom: magic LRUPFCM2, 60 bytes, log height in [10, 30], canonical root); under --zk the formula is private: give <certificate>.fcom, not a CNF"
      return 2
    let certBytes ← IO.FS.readBinFile certPath
    if isSharded certBytes then
      IO.eprintln s!"{certPath} is a non-ZK sharded certificate (LRUPSHD1), not a zero-knowledge one; refusing under --zk"
      return 2
    if isZkShardedV1 certBytes || isZkShardedV2 certBytes || isZkShardedV3 certBytes then
      IO.eprintln s!"{certPath} is an old-format sharded ZK certificate (LRUPZKS1, public formula; LRUPZKS2, literal range check; or LRUPZKS3, public shard boundaries), not accepted by this verifier (LRUPZKS4); prove again"
      return 2
    let t0 ← IO.monoMsNow
    let ok ← evalZkVerify fcomBytes certBytes
    let t1 ← IO.monoMsNow
    if ok then
      IO.println s!"VERIFIED (ZK) in {t1 - t0} ms"
      pure 0
    else
      IO.println s!"VERIFICATION FAILED ({t1 - t0} ms)"
      pure 1
  | [comPath, certPath] => do
    let comBytes ← IO.FS.readBinFile comPath
    if (decodeFormulaCommitment comBytes).isSome || isFcomV1 comBytes then
      IO.eprintln s!"{comPath} is a ZK formula commitment (LRUPFCM2, or the old LRUPFCM1); verify with --zk"
      return 2
    if (decodeCommitment comBytes).isNone then
      IO.eprintln s!"{comPath} is not a formula commitment (make one with --setup)"
      return 2
    let certBytes ← IO.FS.readBinFile certPath
    if isZkSharded certBytes || isZkShardedV1 certBytes || isZkShardedV2 certBytes || isZkShardedV3 certBytes then
      IO.eprintln s!"{certPath} is a zero-knowledge sharded certificate (LRUPZKS4, or an old LRUPZKS1/LRUPZKS2/LRUPZKS3); verify it with --zk against its formula commitment (.fcom)"
      return 2
    let t0 ← IO.monoMsNow
    let ok ← evalVerify comBytes certBytes
    let t1 ← IO.monoMsNow
    if ok then
      IO.println s!"VERIFIED in {t1 - t0} ms"
      pure 0
    else
      IO.println s!"VERIFICATION FAILED ({t1 - t0} ms)"
      pure 1
  | _ => usage
