import Soundness.Model.ProblemSetting
import Soundness.V4.Model.Valid

/-!
# The v4 constraint system with private shard boundaries

The sharded ZK variant of `zk-optimized-lrup` (certificates
`LRUPZKS4`) as a model in the style of `Soundness.V4.Model`: tables over `F`, the local
constraints of each AIR, the buses, and what the verifier derives about the layout.  The
tables, `T_input`'s and `T_range`'s pins, the COPY and RANGE buses and the multiplicity
weight are those of `Soundness.V4.Model`, reused.  What differs:

* **No shard carries an `id_end`.**  The verifier derives every shard's first id from the
  declared table heights: `starts k` below.  A `Segment`'s `idEnd` field is not read.
* **No end binding** in the local constraints: D7, the second conjunct of H9 and C8 are gone
  (`DerivedOKp`, `HintOKp`, `ConflictOKp`).  Instead every line table ends in a padding row
  (`last_isReal`, the reserved pad row of the ZK build, which makes the last-row variants of
  D6, H9, C7 redundant).
* **T_derived's `mult` is free on padding rows** (D5's second zeroing is gone).
* **The MEM bus has four elements**, the fourth the row's `is_real`
  (`Segment.memProvideP`, `Segment.memConsumeP`): T_derived provides
  `(id + is_final·(1 − is_real), 0, lit, is_real)`, T_hint provides
  `(line, hidx, −lit, is_real)` and looks up `(line, s_u, lit, is_real)`, and T_conflict
  looks up `(line, s_u, lit, is_real)` with multiplicity `1` on **every** row, padding
  included.

## Why it is sound

*Ranges.*  A line table's `id` / `line` column starts at `starts k` (row 0), steps by `0` or
`1` per row (D1; H8; C1) and the table's last row is padding, so every value it holds, on real
and padding rows alike, lies in `[starts k, starts k + step k)` with `step k` the tallest of
the shard's three line tables.  By `starts_step` these ranges are disjoint and increasing,
and by `starts_zero` they lie above every input id.  So a COPY tuple names its provider shard
by its id, and a MEM tuple (keyed by `line`) can only be answered inside the shard that
issues it.

*The end binding.*  Let `e_d`, `e_c` be the last real `id` of `T_derived` and the last real
`line` of `T_conflict` of a shard.  Every padding row of `T_conflict` has `line = e_c + 1`
(C7 puts `last = 1` on the last real row, C1 steps `line` once, C6 puts `last = 0` on
padding), and there is at least one.  The first padding row of `T_derived` has
`id = e_d + 1` (D6, D1) and `id` never decreases afterwards.  A `T_conflict` padding row
looks up `(e_c + 1, ·, ·, 0)`; a tuple whose fourth element is `0` is provided only by a
padding row of `T_derived` (`T_hint`'s padding has `mult = 0` by H6; real rows carry `1`), of
the same shard, with first element `id` (at least `e_d + 1`), or `id + 1` in the final shard
(at least `e_d + 2`).  So `e_c ≥ e_d`, and `e_c ≥ e_d + 1` in the final shard.  `T_conflict`'s
`line` starts where `T_derived`'s `id` does and has no gaps, so every derived clause of the
shard has a conflict copy; a `T_conflict` line beyond `e_d` owns no clause literal, so its
copy passes only as a derivation of ⊥ from earlier clauses, and the final shard has one.

*T_hint has no end.*  A hint copy at unit index `i` only relies on base rows of index `< i`
of the same line (R_ord), so hint blocks on lines that own no clause, or a line without any
hint block, give nothing false: the unit-index induction must not use that a line's hint
block exists.

*The id gap.*  `line − 1 − h` is checked in two 20-bit limbs, so a cited id is below its
line as integers as long as every id is below `2^40` (`idSpace`) and `2^40 + 2^40 < p`.

Ids are `0`-based here, as in `Soundness.V4.Model` (`EncodesFormula`): input clauses are
`0 … n−1` and the first derived id is `n`.  The code numbers from `1`; every constraint and
bus tuple is invariant under a uniform shift of the id-valued columns and publics.
-/

namespace Soundness.V4.Private

open Soundness.Model (F goldilocks Formula)
open Soundness.V4.Model

/-! ## Local constraints -/

/-- `PrivDerivedAir::eval` (`derived.rs`, `Ends::Private`) with the public `id_start`:
`DerivedOK` without the zeroing of `mult` on padding rows (D5) and without the end binding
D7; the last row is padding. -/
structure DerivedOKp (T : DerivedTable) (idStart : F) : Prop where
  bool_isLast : ∀ i, i < T.height → T.isLast i * (T.isLast i - 1) = 0
  bool_isReal : ∀ i, i < T.height → T.isReal i * (T.isReal i - 1) = 0
  first_isReal : T.isReal 0 - 1 = 0
  first_id : T.id 0 - idStart = 0
  first_pos : T.pos 0 - 1 = 0
  /-- (D1) the id ramp. -/
  d1 : ∀ i, i + 1 < T.height → T.id (i + 1) - T.id i - T.isLast i = 0
  /-- (D2) the `pos` ramp. -/
  d2step : ∀ i, i + 1 < T.height → (T.isLast i - 1) * (T.pos i - T.pos (i + 1) + 1) = 0
  d2reset : ∀ i, i + 1 < T.height → T.isLast i * (T.pos (i + 1) - 1) = 0
  /-- (D5) the real region is a prefix, and padding provides nothing on COPY. -/
  d5mono : ∀ i, i + 1 < T.height → (1 - T.isReal i) * T.isReal (i + 1) = 0
  d5use : ∀ i, i < T.height → (1 - T.isReal i) * T.use i = 0
  /-- (D6) the last real row ends a clause. -/
  d6 : ∀ i, i + 1 < T.height → (T.isReal i - T.isReal (i + 1)) * (1 - T.isLast i) = 0
  /-- `when_last_row: is_real = 0`: the table ends in a padding row. -/
  last_isReal : T.isReal (T.height - 1) = 0

/-- `PrivHintAir::eval` (`hint.rs`, `Ends::Private`) with the public `id_start`: `HintOK`
without the end binding (the second conjunct of H9); the last row is padding.  H4 and H8
are in the degree-3 forms of `HintOK` (the code emits equivalent degree-2 forms,
`lrup-air/src/hint.rs`). -/
structure HintOKp (T : HintTable) (idStart : F) : Prop where
  bool_isUnit : ∀ i, i < T.height → T.isUnit i * (T.isUnit i - 1) = 0
  bool_seen : ∀ i, i < T.height → T.seen i * (T.seen i - 1) = 0
  bool_last : ∀ i, i < T.height → T.last i * (T.last i - 1) = 0
  bool_isReal : ∀ i, i < T.height → T.isReal i * (T.isReal i - 1) = 0
  first_pos : T.pos 0 - 1 = 0
  first_seen : T.seen 0 - T.isUnit 0 = 0
  first_isReal : T.isReal 0 - 1 = 0
  first_hidx : T.hidx 0 - 1 = 0
  first_line : T.line 0 - idStart = 0
  h1h : ∀ i, i + 1 < T.height → (1 - T.last i) * (T.h (i + 1) - T.h i) = 0
  h1hidx : ∀ i, i + 1 < T.height → (1 - T.last i) * (T.hidx (i + 1) - T.hidx i) = 0
  h2step : ∀ i, i + 1 < T.height → (1 - T.last i) * (T.pos (i + 1) - T.pos i - 1) = 0
  h2reset : ∀ i, i + 1 < T.height → T.last i * (T.pos (i + 1) - 1) = 0
  h4 : ∀ i, i + 1 < T.height →
    T.isReal (i + 1) * (T.seen (i + 1) - (1 - T.last i) * T.seen i - T.isUnit (i + 1)) = 0
  h4last : ∀ i, i < T.height → T.last i * (T.seen i - 1) = 0
  h6mono : ∀ i, i + 1 < T.height → (1 - T.isReal i) * T.isReal (i + 1) = 0
  h6unit : ∀ i, i < T.height → (1 - T.isReal i) * (1 - T.isUnit i) = 0
  h6last : ∀ i, i < T.height → (1 - T.isReal i) * T.last i = 0
  h6mult : ∀ i, i < T.height → (1 - T.isReal i) * T.mult i = 0
  h7 : ∀ i, i < T.height → (1 - T.isUnit i) * T.mult i = 0
  h8line : ∀ i, i + 1 < T.height → (1 - T.last i) * (T.line (i + 1) - T.line i) = 0
  h8step : ∀ i, i + 1 < T.height →
    T.last i * (1 - (T.line (i + 1) - T.line i)) * (T.hidx (i + 1) - T.hidx i - 1) = 0
  h8reset : ∀ i, i + 1 < T.height → (T.line (i + 1) - T.line i) * (T.hidx (i + 1) - 1) = 0
  /-- (H9), first conjunct: the real region stops at a line end (`Δ = 1`). -/
  h9 : ∀ i, i + 1 < T.height →
    (T.isReal i - T.isReal (i + 1)) * (1 - (T.line (i + 1) - T.line i)) = 0
  /-- `when_last_row: is_real = 0`. -/
  last_isReal : T.isReal (T.height - 1) = 0

/-- `PrivConflictAir::eval` (`conflict.rs`, `Ends::Private`) with the public `id_start`:
`ConflictOK` without the end binding C8; the last row is padding. -/
structure ConflictOKp (T : ConflictTable) (idStart : F) : Prop where
  bool_last : ∀ i, i < T.height → T.last i * (T.last i - 1) = 0
  bool_isReal : ∀ i, i < T.height → T.isReal i * (T.isReal i - 1) = 0
  first_isReal : T.isReal 0 - 1 = 0
  first_line : T.line 0 - idStart = 0
  first_pos : T.pos 0 - 1 = 0
  c1 : ∀ i, i + 1 < T.height → T.line (i + 1) - T.line i - T.last i = 0
  c2 : ∀ i, i + 1 < T.height → (1 - T.last i) * (T.h (i + 1) - T.h i) = 0
  c3step : ∀ i, i + 1 < T.height → (1 - T.last i) * (T.pos (i + 1) - T.pos i - 1) = 0
  c3reset : ∀ i, i + 1 < T.height → T.last i * (T.pos (i + 1) - 1) = 0
  c6mono : ∀ i, i + 1 < T.height → (1 - T.isReal i) * T.isReal (i + 1) = 0
  c6last : ∀ i, i < T.height → (1 - T.isReal i) * T.last i = 0
  c7 : ∀ i, i + 1 < T.height → (T.isReal i - T.isReal (i + 1)) * (1 - T.last i) = 0
  /-- `when_last_row: is_real = 0`. -/
  last_isReal : T.isReal (T.height - 1) = 0

/-! ## The MEM bus: `(line, unit index, literal, is_real)` -/

/-- MEM providers of one shard: `T_derived`'s
`table_entry((id + is_final·(1 − is_real), 0, lit, is_real), mult)` (from every row; `mult`
is free on padding rows) and `T_hint`'s `table_entry((line, hidx, −lit, is_real), mult)`. -/
def memProvideP (s : Segment) (t : F × F × F × F) : F :=
  fcount s.derived.height
    (fun i => (s.derived.id i + s.isFinal * (1 - s.derived.isReal i), 0, s.derived.lit i,
      s.derived.isReal i)) s.derived.mult t +
  fcount s.hint.height
    (fun i => (s.hint.line i, s.hint.hidx i, -s.hint.lit i, s.hint.isReal i)) s.hint.mult t

/-- MEM consumers of one shard: `T_hint`'s
`lookup_key((line, s_u, lit, is_real), bounded(1 − is_unit, 1))` and `T_conflict`'s
`lookup_key((line, s_u, lit, is_real), bounded(1, 1))`, the latter on every row. -/
def memConsumeP (s : Segment) (t : F × F × F × F) : F :=
  fcount s.hint.height
    (fun i => (s.hint.line i, s.hint.sU i, s.hint.lit i, s.hint.isReal i))
    (fun i => 1 - s.hint.isUnit i) t +
  fcount s.conflict.height
    (fun i => (s.conflict.line i, s.conflict.sU i, s.conflict.lit i, s.conflict.isReal i))
    (fun _ => 1) t

/-! ## Valid traces -/

/-- The object the theorem quantifies over: `numSegs` shards, in id order, and the first id
`starts k` the verifier derives for shard `k` (`zk_shard_specs`, `zk_ids.rs`). -/
structure PrivTrace where
  numSegs : ℕ
  seg : ℕ → Segment
  starts : ℕ → ℕ

/-- The tallest of a shard's three line tables: how far its id range reaches. -/
def step (s : Segment) : ℕ := max s.derived.height (max s.hint.height s.conflict.height)

/-- What an accepting sharded ZK verifier (`verify_zk_sharded`, private shard boundaries)
establishes about the shards' traces, modulo the cryptographic steps: `Φ` has `n` clauses,
variables are bounded by `m`. -/
structure ValidPrivTrace (m n : ℕ) (Φ : Formula) (tr : PrivTrace) : Prop where
  clauseCount : Φ.length = n
  -- 1. The layout (`zk_shard_specs`) and the publics (`zk_priv_pvs`)
  numSegs_pos : 0 < tr.numSegs
  /-- Shard `0` starts at the first derived id (bound to the formula by the ANCHOR bus). -/
  starts_zero : tr.starts 0 = n
  /-- Every later shard starts at or after the end of the previous shard's id range. -/
  starts_step : ∀ k, k + 1 < tr.numSegs → tr.starts k + step (tr.seg k) ≤ tr.starts (k + 1)
  /-- `ZK_ID_SPACE_BITS`: the ranges end at or below `2^40`. -/
  idSpace : tr.starts (tr.numSegs - 1) + step (tr.seg (tr.numSegs - 1)) ≤ 2 ^ 40
  pub_idStart : ∀ k, k < tr.numSegs → (tr.seg k).idStart = (tr.starts k : F)
  /-- `is_final` is `1` on the last shard and `0` on every other. -/
  pub_isFinal : ∀ k, k < tr.numSegs → (tr.seg k).isFinal = if k + 1 = tr.numSegs then 1 else 0
  /-- `T_input` is an instance of shard `0` and of no other. -/
  inputPlacement : ∀ k, k < tr.numSegs → ((tr.seg k).input.isSome ↔ k = 0)
  -- 2. Public-input and shape facts
  varBound : 2 * m < goldilocks
  formulaBound : ∀ C ∈ Φ, C.length < goldilocks
  heightBound : ∀ k, k < tr.numSegs →
    (1 ≤ (tr.seg k).derived.height ∧ (tr.seg k).derived.height ≤ 2 ^ 32) ∧
    (1 ≤ (tr.seg k).hint.height ∧ (tr.seg k).hint.height ≤ 2 ^ 32) ∧
    (1 ≤ (tr.seg k).conflict.height ∧ (tr.seg k).conflict.height ≤ 2 ^ 32)
  -- 3. The preprocessed tables
  encodes : ∀ k, k < tr.numSegs → ∀ T, (tr.seg k).input = some T → EncodesFormula T Φ
  rngRange : ∀ k, k < tr.numSegs → RngIsRange (tr.seg k).rng
  -- 4. Every shard satisfies its local constraints
  derivedOK : ∀ k, k < tr.numSegs → DerivedOKp (tr.seg k).derived (tr.seg k).idStart
  hintOK : ∀ k, k < tr.numSegs → HintOKp (tr.seg k).hint (tr.seg k).idStart
  conflictOK : ∀ k, k < tr.numSegs → ConflictOKp (tr.seg k).conflict (tr.seg k).idStart
  -- 5. Global bus balance, and the cross-shard multiplicity bound
  multBound : ∑ k ∈ Finset.range tr.numSegs, (tr.seg k).queryWeight < goldilocks
  copyBalanced : BusBalanced tr.numSegs (fun k => (tr.seg k).copyProvide)
    (fun k => (tr.seg k).copyConsume)
  memBalanced : BusBalanced tr.numSegs (fun k => memProvideP (tr.seg k))
    (fun k => memConsumeP (tr.seg k))
  rngBalanced : BusBalanced tr.numSegs (fun k => (tr.seg k).rngProvide)
    (fun k => (tr.seg k).rngConsume)

end Soundness.V4.Private
