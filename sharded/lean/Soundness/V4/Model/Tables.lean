import Soundness.Model.Prelude

/-!
# The v4 tables, one shard ("segment") of them, and a sharded trace

Spec v4.1 §2 (`lrup/crates/lrup-air/spec/spec-v4.1.md`) and the AIR code
(`lrup/crates/lrup-air/src/{input,derived,hint,conflict,range}.rs`), which is normative
where the two differ.  The field `F`, the modulus `goldilocks`, clauses and formulas are
shared (`Soundness.Model`).

## Columns

* No table stores a clause length; COPY carries the end-of-clause flag `is_last`/`last`
  (spec v4.1 §4).
* `T_input` has no `is_real` column: its preprocessed columns are `(id, pos, lit, is_last)`
  and its pad rows sit at the unreachable position `0` (§2).
* `T_hint`'s chain step is the expression `Δ := line[i+1] - line[i]`, and its id-gap limbs
  are interaction expressions (`hi` lives in `s_u` on the unit row) (§1, §4).
* `T_conflict` carries the limb `hi` as a column.

Columns are total functions `ℕ → F` with a separate `height`: rows at or beyond `height`
are junk that no definition below reads.

## Shards

A sharded certificate is a list of batch proofs ("shards", `lrup-backend-p3/src/sharded.rs`),
each carrying its own `T_derived`/`T_hint`/`T_conflict` slices and its own `T_range`;
`T_input` (the formula) is proved in shard `0` only.  The certificate contributes, besides
the proofs, only each shard's `id_end` (a `u32`); everything else about the layout is
derived by the verifier with `shard_specs`, transcribed here as `shardStart`.
-/

namespace Soundness.V4.Model

open Soundness.Model (F)

/-! ## The five tables -/

/-- `T_input` (`input.rs`): the preprocessed columns `(id, pos, lit, is_last)` and the
main column `use` (its COPY-provider multiplicity, a free witness).  No `is_real`. -/
structure InputTable where
  height : ℕ
  (id pos lit isLast : ℕ → F)
  use : ℕ → F

/-- `T_derived` (`derived.rs`, column order `id, pos, lit, is_last, use, mult, is_real`). -/
structure DerivedTable where
  height : ℕ
  (id pos lit isLast use mult isReal : ℕ → F)

/-- `T_hint` (`hint.rs`, column order
`line, h, hidx, pos, lit, is_unit, s_u, seen, last, mult, is_real`). -/
structure HintTable where
  height : ℕ
  (line h hidx pos lit isUnit sU seen last mult isReal : ℕ → F)

/-- `T_conflict` (`conflict.rs`, column order `line, h, pos, lit, s_u, last, hi, is_real`). -/
structure ConflictTable where
  height : ℕ
  (line h pos lit sU last hi isReal : ℕ → F)

/-- `T_range` (`range.rs`): the preprocessed `value` column and the main multiplicity
column `m16`. -/
structure RngTable where
  height : ℕ
  (value m16 : ℕ → F)

/-! ## One shard -/

/-- One shard of a sharded proof: its slices of the three witness tables, its own
`T_range`, `T_input` if and only if it is shard `0`, and its public values.

The publics are those of `build_pvs` (`lrup-backend-p3/src/lib.rs`): `T_derived` takes
`(id_start, id_end, is_final)`, `T_hint` and `T_conflict` take `(id_start, id_end)`, and
`T_input`/`T_range` take none.  They are stored as the field elements the AIRs read;
`ValidShardedTrace` pins them to the values `shard_specs` derives. -/
structure Segment where
  input : Option InputTable
  derived : DerivedTable
  hint : HintTable
  conflict : ConflictTable
  rng : RngTable
  (idStart idEnd isFinal : F)

/-- The object the sharded theorem quantifies over: `numSegs` shards, in id order, and the
`id_end` each shard's certificate claims (`ShardCertificate.id_end`, a `u32`, read here as
a natural number). -/
structure ShardedTrace where
  numSegs : ℕ
  seg : ℕ → Segment
  idEnds : ℕ → ℕ

/-! ## The layout the verifier derives (`shard_specs`) -/

/-- `shard_specs`, the `id_start` of shard `k`: the first derived id `n` for shard `0`, and
one past the previous shard's `id_end` otherwise.  (`is_final` is "`k` is the last shard",
`with_input` is "`k = 0`"; both are stated where they are used, in `ValidShardedTrace`.) -/
def shardStart (n : ℕ) (idEnds : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then n else idEnds (k - 1) + 1

end Soundness.V4.Model
