import Verifier.Exec.Air

/-!
# The five v4 AIRs, as data

The constraint system `lrup-air` emits (spec v4.1 §2–§4; the range table has
`2^20` rows, `RANGE_BITS = 20`), transcribed in the
deep embedding of `Exec/Air.lean` (`Var`, `Expr`, `Lookup`, `Air`, `fractionPin`,
`logupConstraints`, which are reused unchanged): each AIR is its base constraints **in
emission order** (the verifier folds them by Horner, so the order is part of the protocol),
followed by the LogUp constraints `p3-lookup 0.6.3 LogUpGadget::eval_all` appends — one
fraction pin per packed lookup column, then the accumulator's first-row, transition and
last-row constraints.

Sources: `lrup/crates/lrup-air/src/{input,derived,hint,conflict,range}.rs`;
`p3-air builder.rs` (`assert_bools([a, b, …])` emits `a·(a−1), b·(b−1), …` in order;
`assert_one(x)` is `x − 1`; `assert_eq(x, y)` is `x − y`; `when_first_row` /
`when_transition` / `when_last_row` multiply by the selector); `p3-lookup bus.rs`
(`lookup_key(t, Count::bounded(m, w))` contributes `(t, m)` with count weight `w`;
`table_entry(t, m)` contributes `(t, −m)` with weight `0`); `p3-lookup types.rs
pack_same_bus` (per AIR, buses in first-appearance order, same-bus interactions merged
greedily while the fraction pin stays within `2^log_chunks + 1`, here degree 3);
`p3-batch-stark common.rs` (that budget).

**Buses** (`BusLayout`, fork `shard.rs`): numbered by **sorted name** over all shards —
`"copy" = 0`, `"mem" = 1`, `"range" = 2` — with the offset power fixed by the widest
payload over all of them, `max_message_width = 4` (COPY), so bus `b`'s prefix is
`α_L + (b+1)·β_L^4` in every shard whatever subset of AIRs it carries.  These coincide with
the shared constants `copyBus`, `memBus`, `rngBus`, `maxMessageWidth` (`Verifier/Exec/Air.lean`).  There
are no local buses.

Column maps (`mod cols` of each AIR) are recorded at each AIR.  `log_chunks` is
`log2_ceil(max(deg, 2) − 1)` of the AIR's full system (base and LogUp constraints; the
selectors `is_first_row`/`is_last_row` count degree 1, `is_transition` degree 0): `0` for
input and range (degree 2), `1` for derived, hint and conflict (degree 3).
-/

namespace Verifier.V4

open Verifier Verifier.Expr

namespace InputAir
-- preprocessed: id 0, pos 1, lit 2, is_last 3; main: use 0.  No public values.
/-- (I1), (I2) are not used: `T_input` has no local constraints. -/
def base : List Expr := []
/-- COPY table entry `(id, pos, lit, is_last)` with multiplicity `use` (provided). -/
def lookups : List Lookup :=
  [ ⟨copyBus, [[p 0, p 1, p 2, p 3]], [-(m 0)]⟩ ]
def air : Air := ⟨"input", 1, 4, 0, 0, base, lookups, 0⟩
end InputAir

namespace DerivedAir
-- main: id 0, pos 1, lit 2, is_last 3, use 4, mult 5, is_real 6
-- public: id_start 0, id_end 1, is_final 2
/-- `id_bound = id_end − is_final`. -/
def idBound : Expr := pv 1 - pv 2
def base : List Expr :=
  [ boolC (m 3), boolC (m 6),
    isFirst * (m 6 - 1), isFirst * (m 0 - pv 0), isFirst * (m 1 - 1),
    isTrans * (m' 0 - m 0 - m 3),                              -- (D1)
    isTrans * ((m 3 - 1) * (m 1 - m' 1 + 1)),                  -- (D2)
    isTrans * (m 3 * (m' 1 - 1)),
    isTrans * ((1 - m 6) * m' 6),                              -- (D5)
    (1 - m 6) * m 4,
    (1 - m 6) * m 5,
    isTrans * ((m 6 - m' 6) * (1 - m 3)),                      -- (D6)
    isLastRow * (m 6 * (1 - m 3)),
    isTrans * ((m 6 - m' 6) * (m 0 - idBound)),                -- (D7)
    isLastRow * (m 6 * (m 0 - idBound)) ]
/-- COPY table entry `(id, pos, lit, is_last)` × `use`; MEM table entry `(id, 0, lit)` ×
`mult` (both provided, weight 0). -/
def lookups : List Lookup :=
  [ ⟨copyBus, [[m 0, m 1, m 2, m 3]], [-(m 4)]⟩,
    ⟨memBus, [[m 0, 0, m 2]], [-(m 5)]⟩ ]
def air : Air := ⟨"derived", 7, 0, 3, 1, base, lookups, 0⟩
end DerivedAir

namespace HintAir
-- line 0, h 1, hidx 2, pos 3, lit 4, is_unit 5, s_u 6, seen 7, last 8, mult 9, is_real 10
-- public: id_start 0, id_end 1
/-- `Δ = line[i+1] − line[i]`. -/
def delta : Expr := m' 0 - m 0
/-- `R_ord = hidx − 1 − s_u`. -/
def rOrd : Expr := m 2 - 1 - m 6
def base : List Expr :=
  [ boolC (m 5), boolC (m 7), boolC (m 8), boolC (m 10),
    isFirst * (m 3 - 1), isFirst * (m 7 - m 5), isFirst * (m 10 - 1), isFirst * (m 2 - 1),
    isFirst * (m 0 - pv 0),
    isTrans * ((1 - m 8) * (m' 1 - m 1)),                      -- (H1)
    isTrans * ((1 - m 8) * (m' 2 - m 2)),
    isTrans * ((1 - m 8) * (m' 3 - m 3 - 1)),                  -- (H2)
    isTrans * (m 8 * (m' 3 - 1)),
    isTrans * (m' 10 * (m' 7 - (1 - m 8) * m 7 - m' 5)),       -- (H4)
    m 8 * (m 7 - 1),
    isTrans * ((1 - m 10) * m' 10),                            -- (H6)
    (1 - m 10) * (1 - m 5),
    (1 - m 10) * m 8,
    (1 - m 10) * m 9,
    (1 - m 5) * m 9,                                           -- (H7)
    isTrans * ((1 - m 8) * delta),                             -- (H8)
    isTrans * (m 8 * (1 - delta) * (m' 2 - m 2 - 1)),
    isTrans * (delta * (m' 2 - 1)),
    isTrans * ((m 10 - m' 10) * (1 - delta)),                  -- (H9)
    isTrans * ((m 10 - m' 10) * (m 0 - pv 1)),
    isLastRow * (m 10 * (1 - m 8)),
    isLastRow * (m 10 * (m 0 - pv 1)) ]
/-- Packed: COPY lookup `(h, pos, lit, last)` × `is_real`; MEM lookup `(line, s_u, lit)` ×
`(1 − is_unit)` with MEM table entry `(line, hidx, −lit)` × `mult`; RANGE lookups `R_ord` ×
`is_real` and `R_gap = line − 1 − h − 2^20·R_ord` × `is_unit·is_real`. -/
def lookups : List Lookup :=
  [ ⟨copyBus, [[m 1, m 3, m 4, m 8]], [m 10]⟩,
    ⟨memBus, [[m 0, m 6, m 4], [m 0, m 2, 0 - m 4]], [1 - m 5, -(m 9)]⟩,
    ⟨rngBus, [[rOrd], [m 0 - 1 - m 1 - 1048576 * rOrd]], [m 10, m 5 * m 10]⟩ ]
def air : Air := ⟨"hint", 11, 0, 2, 1, base, lookups, 4⟩
end HintAir

namespace ConflictAir
-- line 0, h 1, pos 2, lit 3, s_u 4, last 5, hi 6, is_real 7; public: id_start 0, id_end 1
def base : List Expr :=
  [ boolC (m 5), boolC (m 7),
    isFirst * (m 7 - 1), isFirst * (m 0 - pv 0), isFirst * (m 2 - 1),
    isTrans * (m' 0 - m 0 - m 5),                              -- (C1)
    isTrans * ((1 - m 5) * (m' 1 - m 1)),                      -- (C2)
    isTrans * ((1 - m 5) * (m' 2 - m 2 - 1)),                  -- (C3)
    isTrans * (m 5 * (m' 2 - 1)),
    isTrans * ((1 - m 7) * m' 7),                              -- (C6)
    (1 - m 7) * m 5,
    isTrans * ((m 7 - m' 7) * (1 - m 5)),                      -- (C7)
    isLastRow * (m 7 * (1 - m 5)),
    isTrans * ((m 7 - m' 7) * (m 0 - pv 1)),                   -- (C8)
    isLastRow * (m 7 * (m 0 - pv 1)) ]
/-- Packed: COPY lookup `(h, pos, lit, last)` × `is_real`; MEM lookup `(line, s_u, lit)` ×
`is_real`; RANGE lookups `hi` × `last` and `lo = line − 1 − h − 2^20·hi` × `last`. -/
def lookups : List Lookup :=
  [ ⟨copyBus, [[m 1, m 2, m 3, m 5]], [m 7]⟩,
    ⟨memBus, [[m 0, m 4, m 3]], [m 7]⟩,
    ⟨rngBus, [[m 6], [m 0 - 1 - m 1 - 1048576 * m 6]], [m 5, m 5]⟩ ]
def air : Air := ⟨"conflict", 8, 0, 2, 1, base, lookups, 4⟩
end ConflictAir

namespace RangeAir
-- preprocessed: val 0; main: mult 0
/-- RANGE table entry `(val)` × `mult` (provided); `0 … 2^20 − 1` (`RANGE_BITS = 20`). -/
def lookups : List Lookup := [ ⟨rngBus, [[p 0]], [-(m 0)]⟩ ]
def air : Air := ⟨"range", 1, 1, 0, 0, [], lookups, 0⟩
end RangeAir

/-- The full batch, in `build_airs` order: input, derived, hint, conflict, range. -/
def allAirs : List Air :=
  [InputAir.air, DerivedAir.air, HintAir.air, ConflictAir.air, RangeAir.air]

/-- A shard's batch (`shard_airs`): all five in shard 0, the last four otherwise. -/
def shardAirs (withInput : Bool) : List Air :=
  if withInput then allAirs else allAirs.drop 1

/-- The number of buses of the shared layout. -/
def numBuses : Nat := 3

end Verifier.V4
