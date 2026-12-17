import Soundness.V4.Model.Tables

/-!
# The v4 local constraints, table by table, as the AIR code states them

Every field below is one `assert_*` call of the `eval` method of the corresponding AIR
(`lrup/crates/lrup-air/src/*.rs`), in the code's order and in the code's polynomial form
(`assert_zero(e)` is `e = 0`; `assert_bool(x)` is `x * (x - 1) = 0`, `bool_check`;
`assert_one(x)` is `x - 1 = 0`; `assert_eq(x, y)` is `x - y = 0`).  The spec label is given
in each docstring.

The Plonky3 selectors are transcribed as follows, for a table of height `N`:

* ungated (`builder.assert_*`): every row `i < N`;
* `when_first_row`: row `0`;
* `when_last_row`: row `N - 1`;
* `when_transition`: every `i` with `i + 1 < N`, relating row `i` to row `i + 1`.  The
  window does wrap at the last row, but the transition selector vanishes there, so the pair
  `(N - 1, 0)` is never constrained.

The interactions (bus tuples and multiplicities) are not constraints; they are in
`Soundness.V4.Model.Buses`.

`T_input` and `T_range` have **no** local constraints (`input.rs`: "(I1), (I2) are not
used"; `range.rs` has none); their preprocessed columns are pinned by `EncodesFormula`
and `RngIsRange` instead.
-/

namespace Soundness.V4.Model

open Soundness.Model (F goldilocks Formula)

/-- `DerivedAir::eval` with publics `(id_start, id_end, is_final)`. -/
structure DerivedOK (T : DerivedTable) (idStart idEnd isFinal : F) : Prop where
  /-- Booleanity of `is_last` and `is_real`. -/
  bool_isLast : ∀ i, i < T.height → T.isLast i * (T.isLast i - 1) = 0
  bool_isReal : ∀ i, i < T.height → T.isReal i * (T.isReal i - 1) = 0
  /-- Row 0: `is_real = 1`, `id = id_start`, `pos = 1`. -/
  first_isReal : T.isReal 0 - 1 = 0
  first_id : T.id 0 - idStart = 0
  first_pos : T.pos 0 - 1 = 0
  /-- (D1) the id ramp. -/
  d1 : ∀ i, i + 1 < T.height → T.id (i + 1) - T.id i - T.isLast i = 0
  /-- (D2) the `pos` ramp, first conjunct as written in the code:
  `(is_last - 1) * (pos - next_pos + 1)`. -/
  d2step : ∀ i, i + 1 < T.height → (T.isLast i - 1) * (T.pos i - T.pos (i + 1) + 1) = 0
  /-- (D2) second conjunct: `pos` resets to `1` after a clause end. -/
  d2reset : ∀ i, i + 1 < T.height → T.isLast i * (T.pos (i + 1) - 1) = 0
  /-- (D5) the real region is a prefix. -/
  d5mono : ∀ i, i + 1 < T.height → (1 - T.isReal i) * T.isReal (i + 1) = 0
  /-- (D5) padding provides nothing on COPY. -/
  d5use : ∀ i, i < T.height → (1 - T.isReal i) * T.use i = 0
  /-- (D5) padding provides nothing on MEM. -/
  d5mult : ∀ i, i < T.height → (1 - T.isReal i) * T.mult i = 0
  /-- (D6) the last real row ends a clause; transition and last-row variants. -/
  d6 : ∀ i, i + 1 < T.height → (T.isReal i - T.isReal (i + 1)) * (1 - T.isLast i) = 0
  d6last : T.isReal (T.height - 1) * (1 - T.isLast (T.height - 1)) = 0
  /-- (D7) the real region stops at `id_end - is_final`; transition and last-row
  variants. -/
  d7 : ∀ i, i + 1 < T.height →
    (T.isReal i - T.isReal (i + 1)) * (T.id i - (idEnd - isFinal)) = 0
  d7last : T.isReal (T.height - 1) * (T.id (T.height - 1) - (idEnd - isFinal)) = 0

/-- `HintAir::eval` with publics `(id_start, id_end)`.  `Δ` is written out as
`T.line (i + 1) - T.line i`. -/
structure HintOK (T : HintTable) (idStart idEnd : F) : Prop where
  /-- Booleanity of `is_unit`, `seen`, `last`, `is_real`. -/
  bool_isUnit : ∀ i, i < T.height → T.isUnit i * (T.isUnit i - 1) = 0
  bool_seen : ∀ i, i < T.height → T.seen i * (T.seen i - 1) = 0
  bool_last : ∀ i, i < T.height → T.last i * (T.last i - 1) = 0
  bool_isReal : ∀ i, i < T.height → T.isReal i * (T.isReal i - 1) = 0
  /-- Row 0: `pos = 1`, `seen = is_unit`, `is_real = 1`, `hidx = 1`, `line = id_start`. -/
  first_pos : T.pos 0 - 1 = 0
  first_seen : T.seen 0 - T.isUnit 0 = 0
  first_isReal : T.isReal 0 - 1 = 0
  first_hidx : T.hidx 0 - 1 = 0
  first_line : T.line 0 - idStart = 0
  /-- (H1) `h` and `hidx` are constant within a copy. -/
  h1h : ∀ i, i + 1 < T.height → (1 - T.last i) * (T.h (i + 1) - T.h i) = 0
  h1hidx : ∀ i, i + 1 < T.height → (1 - T.last i) * (T.hidx (i + 1) - T.hidx i) = 0
  /-- (H2) the `pos` ramp. -/
  h2step : ∀ i, i + 1 < T.height → (1 - T.last i) * (T.pos (i + 1) - T.pos i - 1) = 0
  h2reset : ∀ i, i + 1 < T.height → T.last i * (T.pos (i + 1) - 1) = 0
  /-- (H4) `seen` counts unit rows along a copy, gated by the next row's `is_real` — the
  one gated constraint of the system. -/
  h4 : ∀ i, i + 1 < T.height →
    T.isReal (i + 1) * (T.seen (i + 1) - (1 - T.last i) * T.seen i - T.isUnit (i + 1)) = 0
  /-- (H4) every copy has seen a unit when it closes. -/
  h4last : ∀ i, i < T.height → T.last i * (T.seen i - 1) = 0
  /-- (H6) the real region is a prefix. -/
  h6mono : ∀ i, i + 1 < T.height → (1 - T.isReal i) * T.isReal (i + 1) = 0
  /-- (H6) padding rows have `is_unit = 1`, `last = 0` and `mult = 0`. -/
  h6unit : ∀ i, i < T.height → (1 - T.isReal i) * (1 - T.isUnit i) = 0
  h6last : ∀ i, i < T.height → (1 - T.isReal i) * T.last i = 0
  h6mult : ∀ i, i < T.height → (1 - T.isReal i) * T.mult i = 0
  /-- (H7) only a unit row provides on MEM. -/
  h7 : ∀ i, i < T.height → (1 - T.isUnit i) * T.mult i = 0
  /-- (H8) the line/`hidx` ramp over `Δ`: `line` is constant within a copy … -/
  h8line : ∀ i, i + 1 < T.height → (1 - T.last i) * (T.line (i + 1) - T.line i) = 0
  /-- … on a copy-final row `hidx` steps by one when `Δ = 0` … -/
  h8step : ∀ i, i + 1 < T.height →
    T.last i * (1 - (T.line (i + 1) - T.line i)) * (T.hidx (i + 1) - T.hidx i - 1) = 0
  /-- … and resets to `1` when `Δ ≠ 0`. -/
  h8reset : ∀ i, i + 1 < T.height → (T.line (i + 1) - T.line i) * (T.hidx (i + 1) - 1) = 0
  /-- (H9) the real region stops at a line end (`Δ = 1`) … -/
  h9 : ∀ i, i + 1 < T.height →
    (T.isReal i - T.isReal (i + 1)) * (1 - (T.line (i + 1) - T.line i)) = 0
  /-- … of line `id_end` … -/
  h9line : ∀ i, i + 1 < T.height → (T.isReal i - T.isReal (i + 1)) * (T.line i - idEnd) = 0
  /-- … and the last-row variants: a real last row closes a copy of line `id_end`. -/
  h9last : T.isReal (T.height - 1) * (1 - T.last (T.height - 1)) = 0
  h9lineLast : T.isReal (T.height - 1) * (T.line (T.height - 1) - idEnd) = 0

/-- `ConflictAir::eval` with publics `(id_start, id_end)`. -/
structure ConflictOK (T : ConflictTable) (idStart idEnd : F) : Prop where
  /-- Booleanity of `last` and `is_real`. -/
  bool_last : ∀ i, i < T.height → T.last i * (T.last i - 1) = 0
  bool_isReal : ∀ i, i < T.height → T.isReal i * (T.isReal i - 1) = 0
  /-- Row 0: `is_real = 1`, `line = id_start`, `pos = 1`. -/
  first_isReal : T.isReal 0 - 1 = 0
  first_line : T.line 0 - idStart = 0
  first_pos : T.pos 0 - 1 = 0
  /-- (C1) the line ramp: one conflict copy per line. -/
  c1 : ∀ i, i + 1 < T.height → T.line (i + 1) - T.line i - T.last i = 0
  /-- (C2) `h` is constant within a copy. -/
  c2 : ∀ i, i + 1 < T.height → (1 - T.last i) * (T.h (i + 1) - T.h i) = 0
  /-- (C3) the `pos` ramp. -/
  c3step : ∀ i, i + 1 < T.height → (1 - T.last i) * (T.pos (i + 1) - T.pos i - 1) = 0
  c3reset : ∀ i, i + 1 < T.height → T.last i * (T.pos (i + 1) - 1) = 0
  /-- (C6) the real region is a prefix, and padding has `last = 0`. -/
  c6mono : ∀ i, i + 1 < T.height → (1 - T.isReal i) * T.isReal (i + 1) = 0
  c6last : ∀ i, i < T.height → (1 - T.isReal i) * T.last i = 0
  /-- (C7) the last real row closes a copy; transition and last-row variants. -/
  c7 : ∀ i, i + 1 < T.height → (T.isReal i - T.isReal (i + 1)) * (1 - T.last i) = 0
  c7last : T.isReal (T.height - 1) * (1 - T.last (T.height - 1)) = 0
  /-- (C8) the real region stops at line `id_end`; transition and last-row variants. -/
  c8 : ∀ i, i + 1 < T.height → (T.isReal i - T.isReal (i + 1)) * (T.line i - idEnd) = 0
  c8last : T.isReal (T.height - 1) * (T.line (T.height - 1) - idEnd) = 0

/-! ## The preprocessed tables -/

/-- `T_input`'s preprocessed columns encode `Φ` (`InputAir::preprocessed_trace`): clause
`c` occupies the consecutive rows `off c, …, off c + |C_c| - 1`, carrying
`(id, pos, lit, is_last) = (c, q + 1, C_c[q], [q + 1 = |C_c|])`; the remaining rows are
padding at position `0`.

Two transcription choices, both in the safe (weaker-hypothesis) direction:

* ids are `0`-based (`id = c`).  The code numbers input clauses from
  `input_id_start = 1` (DIMACS numbering, `VerifierInput::id_start = n + 1`); every
  constraint and every bus tuple is invariant under a uniform shift of all id-valued
  columns and publics, so the verifier bridge shifts by `-1`.
* of a pad row only `pos = 0` is assumed, not the whole tuple `(0, 0, 0, 0)`: position `0`
  is what makes a pad row uncitable, and it survives the id shift (which moves a pad row's
  `id` to `-1`). -/
def EncodesFormula (T : InputTable) (Φ : Formula) : Prop :=
  ∃ off : ℕ → ℕ,
    off 0 = 0 ∧
    (∀ c, c < Φ.length → off (c + 1) = off c + (Φ.getD c []).length) ∧
    off Φ.length ≤ T.height ∧
    (∀ i, off Φ.length ≤ i → i < T.height → T.pos i = 0) ∧
    (∀ c, c < Φ.length → ∀ q, q < (Φ.getD c []).length →
      T.id (off c + q) = (c : F) ∧
      T.pos (off c + q) = ((q + 1 : ℕ) : F) ∧
      T.lit (off c + q) = (Φ.getD c []).getD q 0 ∧
      T.isLast (off c + q) = (if q + 1 = (Φ.getD c []).length then 1 else 0))

/-- `T_range`'s preprocessed column (`RangeAir::preprocessed_trace`): height `2^20`, value
`i` at row `i`. -/
def RngIsRange (T : RngTable) : Prop :=
  T.height = 2 ^ 20 ∧ ∀ i, i < 2 ^ 20 → T.value i = (i : F)

end Soundness.V4.Model
