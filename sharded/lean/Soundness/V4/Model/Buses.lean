import Soundness.V4.Model.Tables
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The three buses, summed over every shard, balancing in `F`

The interactions of the AIR code (`COPY_BUS`, `MEM_BUS`, `RANGE_BUS` in
`lrup/crates/lrup-air/src/*.rs`), one definition per side and per shard.  Every interaction
reads the current row only (spec §7), so a tuple and its multiplicity are functions of one
row.

## Balance is stated in `F`, across all shards

LogUp, with the shards' terminals required to sum to zero (`verify_sharded_parts`), yields
(outside this model, up to the LogUp error) that for every bus and every tuple the provided
multiplicities summed over **all rows of all shards** equal the consumed ones **as elements
of `F`** — this is what `BusBalanced` states.  Unlike `Soundness.Model.Balanced` it is
not an equality of natural numbers: the provider multiplicities `use`, `mult`, `m16` are
free field elements, and no lift of them is checked by anybody.

What the verifier does check is the multiplicity bound (`check_shared_multiplicity_height_
bound`, over all shards together), stated as `queryWeight` below and as the field
`ValidShardedTrace.multBound`: every consumer multiplicity is a `Count::bounded(_, 1)` of a
constrained boolean, so the consumed count of any tuple is a natural number `< p`, and
`F`-balance then says the provided sum is that natural number.

Domain separation between buses is the framework's (one bus offset `β^W` above every
payload slot, buses numbered by name across shards, uniform width per bus), so the three
buses are three independent balances.
-/

namespace Soundness.V4.Model

open Soundness.Model (F)

/-- The total multiplicity, **in `F`**, with which rows `0, …, N-1` carry the tuple `t`. -/
def fcount {T : Type} [DecidableEq T] (N : ℕ) (tup : ℕ → T) (mul : ℕ → F) (t : T) : F :=
  ∑ i ∈ Finset.range N, if tup i = t then mul i else 0

/-- A bus balances across `S` shards: for every tuple, the provided multiplicities summed
over all shards equal the consumed ones, in `F`. -/
def BusBalanced {T : Type} (S : ℕ) (provide consume : ℕ → T → F) : Prop :=
  ∀ t, ∑ k ∈ Finset.range S, provide k t = ∑ k ∈ Finset.range S, consume k t

/-! ## COPY: `(id, pos, lit, is_last)` / `(h, pos, lit, last)` -/

/-- `T_input`'s COPY provide: `table_entry((id, pos, lit, is_last), use)`. -/
def InputTable.copyProvide (T : InputTable) (t : F × F × F × F) : F :=
  fcount T.height (fun i => (T.id i, T.pos i, T.lit i, T.isLast i)) T.use t

/-- COPY providers of one shard: its `T_input` (shard `0` only) and its `T_derived`
(`table_entry((id, pos, lit, is_last), use)`). -/
def Segment.copyProvide (s : Segment) (t : F × F × F × F) : F :=
  (match s.input with
    | some T => T.copyProvide t
    | none => 0) +
  fcount s.derived.height
    (fun i => (s.derived.id i, s.derived.pos i, s.derived.lit i, s.derived.isLast i))
    s.derived.use t

/-- COPY consumers of one shard: `T_hint` and `T_conflict`,
`lookup_key((h, pos, lit, last), bounded(is_real, 1))`. -/
def Segment.copyConsume (s : Segment) (t : F × F × F × F) : F :=
  fcount s.hint.height
    (fun i => (s.hint.h i, s.hint.pos i, s.hint.lit i, s.hint.last i)) s.hint.isReal t +
  fcount s.conflict.height
    (fun i => (s.conflict.h i, s.conflict.pos i, s.conflict.lit i, s.conflict.last i))
    s.conflict.isReal t

/-! ## MEM: `(line, unit index, literal)` -/

/-- MEM providers of one shard: `T_derived`'s `table_entry((id, 0, lit), mult)` and
`T_hint`'s `table_entry((line, hidx, -lit), mult)` (sent from every row). -/
def Segment.memProvide (s : Segment) (t : F × F × F) : F :=
  fcount s.derived.height (fun i => (s.derived.id i, 0, s.derived.lit i)) s.derived.mult t +
  fcount s.hint.height (fun i => (s.hint.line i, s.hint.hidx i, -s.hint.lit i)) s.hint.mult t

/-- MEM consumers of one shard: `T_hint`'s `lookup_key((line, s_u, lit),
bounded(1 - is_unit, 1))` and `T_conflict`'s `lookup_key((line, s_u, lit),
bounded(is_real, 1))`. -/
def Segment.memConsume (s : Segment) (t : F × F × F) : F :=
  fcount s.hint.height (fun i => (s.hint.line i, s.hint.sU i, s.hint.lit i))
    (fun i => 1 - s.hint.isUnit i) t +
  fcount s.conflict.height (fun i => (s.conflict.line i, s.conflict.sU i, s.conflict.lit i))
    s.conflict.isReal t

/-! ## RANGE: one value -/

/-- RANGE provider of one shard: its own `T_range`, `table_entry((value), m16)`. -/
def Segment.rngProvide (s : Segment) (t : F) : F :=
  fcount s.rng.height s.rng.value s.rng.m16 t

/-- RANGE consumers of one shard, all `lookup_key` with `bounded(_, 1)` counts:

* `T_hint` R_ord: `hidx - 1 - s_u` with count `is_real`;
* `T_hint` R_gap: `line - 1 - h - 2^20 · (hidx - 1 - s_u)` with count
  `is_unit · is_real`;
* `T_conflict`: `hi` with count `last`;
* `T_conflict`: `line - 1 - h - 2^20 · hi` with count `last`. -/
def Segment.rngConsume (s : Segment) (t : F) : F :=
  fcount s.hint.height (fun i => s.hint.hidx i - 1 - s.hint.sU i) s.hint.isReal t +
  fcount s.hint.height
    (fun i => s.hint.line i - 1 - s.hint.h i - 1048576 * (s.hint.hidx i - 1 - s.hint.sU i))
    (fun i => s.hint.isUnit i * s.hint.isReal i) t +
  fcount s.conflict.height s.conflict.hi s.conflict.last t +
  fcount s.conflict.height
    (fun i => s.conflict.line i - 1 - s.conflict.h i - 1048576 * s.conflict.hi i)
    s.conflict.last t

/-! ## The multiplicity bound -/

/-- One shard's term `Σ_air total_count_weight(air) · height(air)` of the LogUp
multiplicity bound (`p3_lookup::check_multiplicity_height_bound`).  A `table_entry` is
`Count::provided` (weight `0`) and each `lookup_key` above is `Count::bounded(_, 1)`
(weight `1`), so the per-AIR weights are: `T_input` 0, `T_derived` 0, `T_hint` 4 (COPY,
MEM, R_ord, R_gap), `T_conflict` 4 (COPY, MEM, two RANGE), `T_range` 0. -/
def Segment.queryWeight (s : Segment) : ℕ := 4 * s.hint.height + 4 * s.conflict.height

end Soundness.V4.Model
