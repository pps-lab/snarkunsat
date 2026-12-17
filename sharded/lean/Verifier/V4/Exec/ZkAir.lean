import Verifier.V4.Exec.Air
import Verifier.V4.Exec.Ext3

/-!
# The ZK AIRs (private formula, private shard boundaries), as data, and the masked LogUp accumulator

The constraint system of `zk-optimized-lrup`'s sharded ZK mode (certificates `LRUPZKS4`), in the deep embedding of `Exec/Air.lean` (reused
unchanged).  A batch is `zk_priv_airs` (`lrup-backend-p3/src/zk.rs`):

* the batch holding T_input (shard 0): `ZkInput`, the three line tables anchored by the
  ANCHOR bus, `ZkRange`;
* every other shard: the three line tables anchored by their public base, `ZkRange`.

Sources: `lrup-air/src/{input_zk,anchor,derived,hint,conflict,range}.rs` (the line tables:
`Ends::Private`, `PrivDerivedAir`, `PrivHintAir`, `PrivConflictAir`).

* **T_input** (`ZkInputAir`): the committed skeleton `id, pos, lit, is_last, is_real, inv,
  is_final` is the batch's only preprocessed matrix (width 7); main `use`.
  Constraints I1'–I8' in emission order (I8' is `lit · inv − is_real` on every row: a real
  row's literal is nonzero, and there is no bound on the variable index); interactions COPY
  provide `(id, pos, lit, is_last)` × `use`, ANCHOR provide `id + 1` × `3·is_final`.  T_input
  has no RANGE lookup.
* **the line tables**: the ZK degree-2 forms (H4 and the second conjunct of H8 in
  degree 2, `last·(seen − 1)` before H4, one `when_last_row: is_real = 0` per table), and
  **no public end binding**: D7, the second conjunct of H9 and C8 are not emitted, and there
  is no `id_end`.  The public values are T_derived `(id_start, is_final)`, T_hint and
  T_conflict `(id_start)`; `id_start` is the shard's *base*, a function of the declared table
  heights (`V4/Exec/ZkVerify.lean`, `zkShardSpecs`), 0 and unread in shard 0.
  - anchored (`Anchor::Bus`, shard 0): one more main column `is_first` (the last before the
    mask); the row-0 constraint `id = id_start` (`line = id_start`) is replaced, *in place*,
    by `first_row: is_first = 1`, `transition: is_first' = 0`; an ANCHOR lookup of the row's
    `id` (`line`) × `is_first` is the last interaction.
  - T_derived: `mult` is not zeroed on padding rows; its MEM entry is
    `(id + is_final·(1 − is_real), 0, lit, is_real)` × `mult`.
  - T_conflict: its MEM lookup is `(line, s_u, lit, is_real)` with multiplicity `1` on every
    row, padding included.
  - T_hint: both MEM tuples carry `is_real` as a fourth element.
* **T_range** (`ZkRangeAir`): main `val, mult`, `first_row: val = 0`, `transition:
  val' − val − 1 = 0`, RANGE provide `val` × `mult`; no preprocessed column.

**The end binding**: a padding row of T_conflict holds `line` = its last real line plus
one (C1, C6, C7) and `is_real = 0`, and only a padding row of T_derived provides a MEM tuple
ending in 0 (T_hint's padding has `mult = 0`, H6); a padding row of T_derived holds an `id` at
least its last real id plus one (D1, D6).  A balanced bus therefore puts T_conflict's last
line at or after T_derived's last id, and one line after it in the final shard (the terminal).

**Lookups, unpacked**: under `log_chunks = 1` the ZK packing budget
`2^log_chunks + 1 − is_zk = 2` (`p3-batch-stark common.rs`) merges nothing; the order is the
emission order (already grouped by bus in first-appearance order).  **Buses** (`BusLayout`,
sorted names over all shards): `anchor = 0`, `copy = 1`, `mem = 2`, `range = 3` in every shard
(the layout is built from shard 0's lookups too); `max_message_width = 4` (COPY and MEM).

**Main widths** include the `TERMINAL_MASK_WIDTH = 3` offset columns of `MaskedAir`: shard 0
`(4, 11, 15, 12, 5)`, other shards `(10, 14, 11, 5)`.  `log_chunks = 1` for every AIR (all
degree 2), so `2^(log_chunks + is_zk) = 4` quotient chunks per instance.  The LogUp
constraints are the fraction pins of `Exec/Air.lean`, then the masked accumulator of
`BatchLogUp::eval_accumulator` (`terminal_mask.rs`, `zkAccumulatorConstraints`).

`countWeight` is the sum of the lookups' count weights (`lookup_key(…, Count::bounded(m, 1))`
weighs 1, `table_entry` 0); occurrences per row are `Air.occsPerRow` (one per tuple): shard 0
`(2, 3, 6, 5, 1)`, other shards `(2, 5, 4, 1)`.

(The rejected format `LRUPZKS3` had public shard boundaries: an `id_end` public
value and the end bindings D7 / H9 / C8, MEM tuples of 3 elements.)
-/

namespace Verifier.V4

open Verifier Verifier.Expr

/-- `TERMINAL_MASK_WIDTH` (`zk_config.rs`): offset columns at the end of every ZK main trace. -/
def maskWidth : Nat := 3

/-! ## Buses (sorted by name over all shards) -/

def zkAnchorBus : Nat := 0
def zkCopyBus : Nat := 1
def zkMemBus : Nat := 2
def zkRngBus : Nat := 3

/-- A preprocessed column on the next row. -/
@[inline] def pn (c : Nat) : Expr := .var (.pre true c)

namespace ZkInputAir
-- preprocessed: id 0, pos 1, lit 2, is_last 3, is_real 4, inv 5, is_final 6;
-- main: use 0, mask 1–3.  No public values.
/-- `1 − is_real`. -/
def pad : Expr := 1 - p 4
def base : List Expr :=
  [ boolC (p 3), boolC (p 4), boolC (p 6),                       -- (I1')
    isFirst * (p 0 - 1), isFirst * (p 1 - 1), isFirst * (p 4 - 1), -- (I2')
    isTrans * (pn 4 * (pn 0 - p 0 - p 3)),                       -- (I3')
    isTrans * ((1 - p 3) * (pn 1 - p 1 - pn 4)),                 -- (I4')
    isTrans * (p 3 * (pn 1 - pn 4)),
    isTrans * (pad * pn 4),                                      -- (I5')
    pad * p 0, pad * p 1, pad * p 2, pad * p 3, pad * p 5, pad * m 0,
    isTrans * ((p 4 - pn 4) * (1 - p 3)),                        -- (I6')
    isLastRow * p 4,
    isTrans * (p 6 - (p 4 - pn 4)),                              -- (I7')
    pad * p 6,
    p 2 * p 5 - p 4 ]                                            -- (I8')
/-- COPY provide `(id, pos, lit, is_last)` × `use`; ANCHOR provide `id + 1` × `3·is_final`.
(No RANGE lookup: I8' is a local nonzero check.) -/
def lookups : List Lookup :=
  [ ⟨zkCopyBus, [[p 0, p 1, p 2, p 3]], [-(m 0)]⟩,
    ⟨zkAnchorBus, [[p 0 + 1]], [-(3 * p 6)]⟩ ]
def air : Air := ⟨"input", 1 + maskWidth, 7, 0, 1, base, lookups, 0⟩
end ZkInputAir

namespace ZkDerivedAir
-- main: id 0, pos 1, lit 2, is_last 3, use 4, mult 5, is_real 6, [is_first 7], mask
-- public: id_start 0, is_final 1
/-- The row-0 anchor: `id = id_start`, or (anchored) `is_first = 1`, `is_first' = 0`. -/
def anchor (anchored : Bool) : List Expr :=
  if anchored then [isFirst * (m 7 - 1), isTrans * m' 7] else [isFirst * (m 0 - pv 0)]
def base (anchored : Bool) : List Expr :=
  [ boolC (m 3), boolC (m 6),
    isFirst * (m 6 - 1) ] ++ anchor anchored ++
  [ isFirst * (m 1 - 1),
    isTrans * (m' 0 - m 0 - m 3),                              -- (D1)
    isTrans * ((m 3 - 1) * (m 1 - m' 1 + 1)),                  -- (D2)
    isTrans * (m 3 * (m' 1 - 1)),
    isTrans * ((1 - m 6) * m' 6),                              -- (D5), `mult` not zeroed
    (1 - m 6) * m 4,
    isTrans * ((m 6 - m' 6) * (1 - m 3)),                      -- (D6); no (D7)
    isLastRow * m 6 ]                                          -- is_real[N−1] = 0
/-- COPY provide `(id, pos, lit, is_last)` × `use`; MEM provide
`(id + is_final·(1 − is_real), 0, lit, is_real)` × `mult`; (anchored) ANCHOR `id` ×
`is_first`. -/
def lookups (anchored : Bool) : List Lookup :=
  [ ⟨zkCopyBus, [[m 0, m 1, m 2, m 3]], [-(m 4)]⟩,
    ⟨zkMemBus, [[m 0 + pv 1 * (1 - m 6), 0, m 2, m 6]], [-(m 5)]⟩ ] ++
  (if anchored then [⟨zkAnchorBus, [[m 0]], [m 7]⟩] else [])
def air (anchored : Bool) : Air :=
  ⟨"derived", 7 + (if anchored then 1 else 0) + maskWidth, 0, 2, 1, base anchored,
   lookups anchored, if anchored then 1 else 0⟩
end ZkDerivedAir

namespace ZkHintAir
-- line 0, h 1, hidx 2, pos 3, lit 4, is_unit 5, s_u 6, seen 7, last 8, mult 9, is_real 10,
-- [is_first 11], mask; public: id_start 0
def anchor (anchored : Bool) : List Expr :=
  if anchored then [isFirst * (m 11 - 1), isTrans * m' 11] else [isFirst * (m 0 - pv 0)]
open HintAir in
def base (anchored : Bool) : List Expr :=
  [ boolC (m 5), boolC (m 7), boolC (m 8), boolC (m 10),
    isFirst * (m 3 - 1), isFirst * (m 7 - m 5), isFirst * (m 10 - 1), isFirst * (m 2 - 1) ] ++
  anchor anchored ++
  [ isTrans * ((1 - m 8) * (m' 1 - m 1)),                      -- (H1)
    isTrans * ((1 - m 8) * (m' 2 - m 2)),
    isTrans * ((1 - m 8) * (m' 3 - m 3 - 1)),                  -- (H2)
    isTrans * (m 8 * (m' 3 - 1)),
    m 8 * (m 7 - 1),                                           -- (H4), second conjunct
    isTrans * (m' 10 * (m' 7 - m 7 + m 8 - m' 5)),             -- (H4), degree 2
    isTrans * ((1 - m 10) * m' 10),                            -- (H6)
    (1 - m 10) * (1 - m 5),
    (1 - m 10) * m 8,
    (1 - m 10) * m 9,
    (1 - m 5) * m 9,                                           -- (H7)
    isTrans * ((1 - m 8) * delta),                             -- (H8)
    isTrans * ((m 8 - delta) * (m' 2 - m 2 - 1)),              -- (H8), degree 2
    isTrans * (delta * (m' 2 - 1)),
    isTrans * ((m 10 - m' 10) * (1 - delta)),                  -- (H9), first conjunct only
    isLastRow * m 10 ]                                         -- is_real[N−1] = 0
/-- COPY `(h, pos, lit, last)` × `is_real`; MEM lookup `(line, s_u, lit, is_real)` ×
`(1 − is_unit)`; MEM provide `(line, hidx, −lit, is_real)` × `mult`; RANGE `R_ord` ×
`is_real`; RANGE `R_gap = line − 1 − h − 2^20·R_ord` × `is_unit·is_real`; (anchored) ANCHOR
`line` × `is_first`. -/
def lookups (anchored : Bool) : List Lookup :=
  [ ⟨zkCopyBus, [[m 1, m 3, m 4, m 8]], [m 10]⟩,
    ⟨zkMemBus, [[m 0, m 6, m 4, m 10]], [1 - m 5]⟩,
    ⟨zkMemBus, [[m 0, m 2, 0 - m 4, m 10]], [-(m 9)]⟩,
    ⟨zkRngBus, [[HintAir.rOrd]], [m 10]⟩,
    ⟨zkRngBus, [[m 0 - 1 - m 1 - 1048576 * HintAir.rOrd]], [m 5 * m 10]⟩ ] ++
  (if anchored then [⟨zkAnchorBus, [[m 0]], [m 11]⟩] else [])
def air (anchored : Bool) : Air :=
  ⟨"hint", 11 + (if anchored then 1 else 0) + maskWidth, 0, 1, 1, base anchored,
   lookups anchored, if anchored then 5 else 4⟩
end ZkHintAir

namespace ZkConflictAir
-- line 0, h 1, pos 2, lit 3, s_u 4, last 5, hi 6, is_real 7, [is_first 8], mask;
-- public: id_start 0
def anchor (anchored : Bool) : List Expr :=
  if anchored then [isFirst * (m 8 - 1), isTrans * m' 8] else [isFirst * (m 0 - pv 0)]
def base (anchored : Bool) : List Expr :=
  [ boolC (m 5), boolC (m 7),
    isFirst * (m 7 - 1) ] ++ anchor anchored ++
  [ isFirst * (m 2 - 1),
    isTrans * (m' 0 - m 0 - m 5),                              -- (C1)
    isTrans * ((1 - m 5) * (m' 1 - m 1)),                      -- (C2)
    isTrans * ((1 - m 5) * (m' 2 - m 2 - 1)),                  -- (C3)
    isTrans * (m 5 * (m' 2 - 1)),
    isTrans * ((1 - m 7) * m' 7),                              -- (C6)
    (1 - m 7) * m 5,
    isTrans * ((m 7 - m' 7) * (1 - m 5)),                      -- (C7); no (C8)
    isLastRow * m 7 ]                                          -- is_real[N−1] = 0
/-- COPY `(h, pos, lit, last)` × `is_real`; MEM `(line, s_u, lit, is_real)` × `1` (every row);
RANGE `hi` × `last`; RANGE `lo = line − 1 − h − 2^20·hi` × `last`; (anchored) ANCHOR `line` ×
`is_first`. -/
def lookups (anchored : Bool) : List Lookup :=
  [ ⟨zkCopyBus, [[m 1, m 2, m 3, m 5]], [m 7]⟩,
    ⟨zkMemBus, [[m 0, m 4, m 3, m 7]], [1]⟩,
    ⟨zkRngBus, [[m 6]], [m 5]⟩,
    ⟨zkRngBus, [[m 0 - 1 - m 1 - 1048576 * m 6]], [m 5]⟩ ] ++
  (if anchored then [⟨zkAnchorBus, [[m 0]], [m 8]⟩] else [])
def air (anchored : Bool) : Air :=
  ⟨"conflict", 8 + (if anchored then 1 else 0) + maskWidth, 0, 1, 1, base anchored,
   lookups anchored, if anchored then 5 else 4⟩
end ZkConflictAir

namespace ZkRangeAir
-- main: val 0, mult 1, mask 2–4.  No preprocessed column, no public values.
def base : List Expr := [isFirst * m 0, isTrans * (m' 0 - m 0 - 1)]
/-- RANGE provide `val` × `mult`. -/
def lookups : List Lookup := [ ⟨zkRngBus, [[m 0]], [-(m 1)]⟩ ]
def air : Air := ⟨"range", 2 + maskWidth, 0, 0, 1, base, lookups, 0⟩
end ZkRangeAir

/-- A ZK shard's batch (`zk_priv_airs`): with T_input (shard 0) `ZkInput` and the line tables
anchored by ANCHOR, otherwise the line tables anchored by their public base; `ZkRange` last
in both. -/
def zkShardAirs (withInput : Bool) : List Air :=
  (if withInput then [ZkInputAir.air] else []) ++
  [ZkDerivedAir.air withInput, ZkHintAir.air withInput, ZkConflictAir.air withInput,
   ZkRangeAir.air]

/-- The terminal-mask offset `d = Σ_j x^j · main[w − 3 + j]` from the opened current row. -/
def maskOffset (traceLocal : Array EF3) : EF3 :=
  let w := traceLocal.size
  EF3.ofExtCoeffs #[traceLocal.getD (w - 3) EF3.zero, traceLocal.getD (w - 2) EF3.zero,
    traceLocal.getD (w - 1) EF3.zero]

/-- The masked accumulator (`BatchLogUp::eval_accumulator`, masked; fork
`terminal_mask.rs`), in emission order: `acc₀ = d` (`Var.mask`), `acc' = acc + Σ f`,
`terminal = acc + Σ f + (γ − 1)·acc'` at the end (`Var.gamma`). -/
def zkAccumulatorConstraints (ls : List Lookup) : List Expr :=
  let acc := Expr.var (.perm false 0)
  let acc' := Expr.var (.perm true 0)
  let rowSum := Expr.sum ((List.range ls.length).map fun c => .var (.perm false (c + 1)))
  [isFirst * (acc - .var .mask), isTrans * (acc' - acc - rowSum),
   isLastRow * (.var .terminal - acc - rowSum - (.var .gamma - 1) * acc')]

/-- All LogUp constraints of a ZK AIR, in `eval_all` order: the fraction pins, then the
masked accumulator. -/
def zkLogupConstraints (ls : List Lookup) : List Expr :=
  if ls.isEmpty then []
  else ((List.range ls.length).map fun c => fractionPin c (ls.getD c default)) ++
    zkAccumulatorConstraints ls

/-- Everything the ZK verifier folds: base constraints, then the masked LogUp constraints. -/
def zkConstraints (a : Air) : List Expr := a.base ++ zkLogupConstraints a.lookups

end Verifier.V4
