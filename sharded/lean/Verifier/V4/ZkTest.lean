import Verifier.V4.Exec.ZkVerify

/-!
# `#guard`s for the ZK (private-formula) verifier's statement and table shapes

Built explicitly (`lake build Verifier.V4.ZkTest`), not a default target, like `V4/Test.lean`.

* `decodeFormulaCommitment` (`FormulaCommitment::from_bytes`, `zk.rs`): a well-formed 60-byte
  `.fcom` round-trips; the wrong length, magic, a `log_height` outside `[10, 30]`, or a
  non-canonical root word is rejected;
* the batch shapes of `zk_airs` (`zk.rs`): main widths with the mask
  columns, preprocessed widths, occurrences per row (the LogUp size cap's weights).
-/

namespace Verifier.V4.ZkTest

open Verifier Verifier.V4

def root : Digest := ⟨⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨P.toUInt64 - 1⟩⟩
def fcom (lh : Nat) : ByteArray := encodeFormulaCommitment ⟨lh, root⟩

#guard (fcom 10).size == 60
#guard (decodeFormulaCommitment (fcom 10)).map (fun f => (f.logHeight, f.root.words)) ==
  some (10, [1, 2, 3, 4, 5, P - 1])
#guard (decodeFormulaCommitment (fcom 30)).isSome
#guard (decodeFormulaCommitment (fcom 9)).isNone
#guard (decodeFormulaCommitment (fcom 31)).isNone
#guard (decodeFormulaCommitment ((fcom 10).push 0)).isNone
#guard (decodeFormulaCommitment ((fcom 10).set! 7 0x30)).isNone   -- `LRUPFCM0`
-- the old 8-column-skeleton format `LRUPFCM1` is refused, and recognized by name
#guard (decodeFormulaCommitment ((fcom 10).set! 7 0x31)).isNone
#guard isFcomV1 ((fcom 10).set! 7 0x31) && !isFcomV1 (fcom 10)
-- the last root word `p − 1` raised to `p` (its low byte + 1)
#guard (decodeFormulaCommitment ((fcom 10).set! 52 ((fcom 10).get! 52 + 1))).isNone

#guard (zkShardAirs true).map (·.mainWidth) == [4, 11, 15, 12, 5]
#guard (zkShardAirs false).map (·.mainWidth) == [10, 14, 11, 5]
#guard (zkShardAirs true).map (·.preWidth) == [7, 0, 0, 0, 0]
#guard (zkShardAirs false).map (·.preWidth) == [0, 0, 0, 0]
#guard (zkShardAirs true).map (·.occsPerRow) == [2, 3, 6, 5, 1]
#guard (zkShardAirs true).map (·.countWeight) == [0, 1, 5, 5, 0]
#guard (zkShardAirs false).map (·.occsPerRow) == [2, 5, 4, 1]
#guard (zkShardAirs false).map (·.countWeight) == [0, 4, 4, 0]
#guard (zkShardAirs true).map (·.numPublic) == [0, 2, 1, 1, 0]
#guard (zkShardAirs true).map (·.base.length) == [21, 13, 26, 14, 2]
#guard (zkShardAirs false).map (·.base.length) == [12, 25, 13, 2]

-- private shard boundaries: every MEM tuple has 4 elements, so the
-- widest tuple is still 4 (COPY)
#guard (zkShardAirs true ++ zkShardAirs false).all fun a =>
  a.lookups.all fun l => l.tuples.all fun t =>
    t.length ≤ 4 && (l.bus != zkMemBus || t.length == 4)

/-- Degree bits of a shard whose line tables have log heights `d, h, c` (extended: `+ 1`). -/
def dbs (withInput : Bool) (d h c : Nat) : Array Nat :=
  (if withInput then #[11] else #[]) ++ #[d + 1, h + 1, c + 1, 21]

-- public values: T_derived `(id_start, is_final)`, T_hint and T_conflict `(id_start)`
#guard (ZkShardSpec.publicValues ⟨2048, true, false⟩).map (·.map (·.v.toNat)) ==
  [[2048, 1], [2048], [2048], []]
#guard (ZkShardSpec.publicValues ⟨0, false, true⟩).map (·.map (·.v.toNat)) ==
  [[], [0, 0], [0], [0], []]

-- bases (`zk_shard_specs`): T_input's height, then the tallest line table of every earlier shard
#guard (zkShardSpecs 1024 [dbs true 10 10 10, dbs false 10 10 10]).map
    (·.map fun s => (s.idStart, s.isFinal, s.withInput)) ==
  some [(0, false, true), (2048, true, false)]
#guard (zkShardSpecs 1024 [dbs true 10 12 11, dbs false 11 10 10, dbs false 10 10 10]).map
    (·.map (·.idStart)) == some [0, 1024 + 4096, 1024 + 4096 + 2048]
#guard (zkShardSpecs 1024 [dbs true 10 10 10]).map (·.map fun s => (s.idStart, s.isFinal)) ==
  some [(0, true)]
#guard (zkShardSpecs 1024 []).isNone
-- the id-space cap: 2^30 + 1023·2^30 = 2^40 is accepted, one more shard is not
#guard (zkShardSpecs (2 ^ 30) (dbs true 30 30 30 :: List.replicate 1022 (dbs false 30 30 30))).isSome
#guard (zkShardSpecs (2 ^ 30) (dbs true 30 30 30 :: List.replicate 1023 (dbs false 30 30 30))).isNone

-- magics: `LRUPZKS4` is the format, `LRUPZKS3` is recognized only to be refused
#guard isZkSharded "LRUPZKS4".toUTF8 && !isZkSharded "LRUPZKS3".toUTF8
#guard isZkShardedV3 "LRUPZKS3".toUTF8 && (decodeZkSharded "LRUPZKS3".toUTF8).isNone

end Verifier.V4.ZkTest
