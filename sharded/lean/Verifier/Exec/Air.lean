/-!
# The five AIRs, as data

The constraint system that `lrup-air` emits, transcribed as a deep embedding: an `Expr` is a
polynomial expression over named variables, and each AIR is the list of constraints it
asserts, **in emission order** (the verifier folds them by Horner in that order, so the
order is part of the protocol), followed by the LogUp constraints that
`p3-lookup LogUpGadget::eval_all` appends for the AIR's packed lookup columns.

Being data, the constraints are evaluated by one function, `Expr.eval`, over any type with
ring operations: the executable verifier evaluates them on the opened values at `ζ`, and the
proofs evaluate the very same terms on trace rows and on polynomials.  Nothing about the
constraints is restated anywhere else.

Sources: `lrup/crates/lrup-air/src/{input,derived,hint,conflict,range}.rs` (non-ZK
`starkunsat` backend), `p3-air builder.rs` (`assert_bool`: `x·(x−1)`; `assert_one`: `x − 1`;
`assert_eq`: `x − y`; `when(c)`: `c·x`), `p3-lookup logup.rs:175-302` (fraction pin,
accumulator), `p3-lookup types.rs:120-170` (same-bus packing) and
`p3-batch-stark transcript.rs` (one `(α, β)` pair, bus offsets `α + (b+1)·β^W`).
-/

namespace Verifier

/-- The variables a constraint may mention.  `next = true` is the row below. -/
inductive Var where
  /-- A main-trace column. -/
  | main (next : Bool) (col : Nat)
  /-- A preprocessed column. -/
  | pre (next : Bool) (col : Nat)
  /-- An (extension-valued) permutation column: `0` is the accumulator, `c + 1` the
  fraction of packed lookup `c`. -/
  | perm (next : Bool) (col : Nat)
  /-- A public value. -/
  | pub (i : Nat)
  | isFirst
  | isLast
  | isTrans
  /-- The LogUp combiner `β`. -/
  | beta
  /-- The offset `α_L + (b+1)·β^W` of bus `b`. -/
  | busPrefix (b : Nat)
  /-- This AIR's LogUp terminal. -/
  | terminal
  /-- ZK only (`V4/Exec/ZkAir.lean`): the terminal-mask offset `d`, the extension element
  whose basis coefficients are the last 3 main columns of the current row.  No non-ZK
  constraint mentions it; the non-ZK assignments give it `0`. -/
  | mask
  /-- ZK only: the terminal-mask challenge `γ`.  No non-ZK constraint mentions it; the
  non-ZK assignments give it `0`. -/
  | gamma
  deriving Inhabited, BEq, Repr, DecidableEq

inductive Expr where
  | var (v : Var)
  | const (c : Int)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  deriving Inhabited, Repr

namespace Expr

instance : Add Expr := ⟨add⟩
instance : Sub Expr := ⟨sub⟩
instance : Mul Expr := ⟨mul⟩
instance : Neg Expr := ⟨neg⟩
instance : OfNat Expr n := ⟨const n⟩

/-- Evaluate under an assignment, in any type with the ring operations. -/
def eval {R : Type} [Add R] [Sub R] [Mul R] [Neg R] [IntCast R] (ρ : Var → R) : Expr → R
  | var v => ρ v
  | const c => (c : R)
  | add a b => eval ρ a + eval ρ b
  | sub a b => eval ρ a - eval ρ b
  | mul a b => eval ρ a * eval ρ b
  | neg a => -eval ρ a

/-- Product of a list. -/
def prod : List Expr → Expr
  | [] => 1
  | [a] => a
  | a :: as => a * prod as

/-- Sum of a list. -/
def sum : List Expr → Expr
  | [] => 0
  | [a] => a
  | a :: as => a + sum as

end Expr

open Expr

/-! ## Vocabulary -/

@[inline] def m (c : Nat) : Expr := .var (.main false c)
@[inline] def m' (c : Nat) : Expr := .var (.main true c)
@[inline] def p (c : Nat) : Expr := .var (.pre false c)
@[inline] def pv (i : Nat) : Expr := .var (.pub i)
def isFirst : Expr := .var .isFirst
def isLastRow : Expr := .var .isLast
def isTrans : Expr := .var .isTrans

/-- `assert_bool(x)`: `x · (x − 1)`. -/
def boolC (x : Expr) : Expr := x * (x - 1)

/-! ## Lookups -/

/-- One packed lookup column: every tuple goes to `bus`, the `i`-th with multiplicity
`mults[i]` (positive for a lookup, negated for a table entry). -/
structure Lookup where
  bus : Nat
  tuples : List (List Expr)
  mults : List Expr
  deriving Inhabited

/-- The global bus indices, in first-appearance order over (instance, lookup). -/
def copyBus : Nat := 0
def memBus : Nat := 1
def rngBus : Nat := 2

/-- `max_message_width`: the COPY tuples have 4 entries. -/
def maxMessageWidth : Nat := 4

/-- `combine_elements`: `fold (acc·β + e)`, i.e. `e₀β^{k−1} + … + e_{k−1}`. -/
def combine (es : List Expr) : Expr :=
  es.foldl (fun acc e => e + acc * .var .beta) 0

/-- The denominator of one tuple: `prefix[b] − combine(tuple)`. -/
def term (b : Nat) (t : List Expr) : Expr := .var (.busPrefix b) - combine t

/-- `eval_fraction`'s pin for packed column `c`:
`(Π terms)·f_c − Σᵢ mᵢ · Π_{j≠i} terms_j`. -/
def fractionPin (c : Nat) (l : Lookup) : Expr :=
  let ts := l.tuples.map (term l.bus)
  let n := ts.length
  let numer := Expr.sum ((List.range n).map fun i =>
    l.mults.getD i 0 * Expr.prod ((List.range n).filter (· ≠ i) |>.map fun j => ts.getD j 0))
  Expr.prod ts * .var (.perm false (c + 1)) - numer

/-- `eval_accumulator`: `acc₀ = 0`, `acc' = acc + Σ f`, `terminal = acc + Σ f` at the end. -/
def accumulatorConstraints (ls : List Lookup) : List Expr :=
  let acc := Expr.var (.perm false 0)
  let acc' := Expr.var (.perm true 0)
  let rowSum := Expr.sum ((List.range ls.length).map fun c => .var (.perm false (c + 1)))
  [isFirst * acc, isTrans * (acc' - acc - rowSum), isLastRow * (.var .terminal - acc - rowSum)]

/-- All LogUp constraints of an AIR, in `eval_all` order. -/
def logupConstraints (ls : List Lookup) : List Expr :=
  if ls.isEmpty then []
  else ((List.range ls.length).map fun c => fractionPin c (ls.getD c default)) ++
    accumulatorConstraints ls

/-! ## The AIRs -/

/-- An AIR as the verifier sees it. -/
structure Air where
  name : String
  mainWidth : Nat
  preWidth : Nat
  numPublic : Nat
  /-- `log_num_quotient_chunks`, i.e. `log2_ceil(max(deg, 2) − 1)` of the full system. -/
  logChunks : Nat
  /-- Base constraints in emission order. -/
  base : List Expr
  /-- Packed lookup columns in `pack_same_bus` order. -/
  lookups : List Lookup
  /-- `count_weight` summed over all lookups (the multiplicity height-bound weight). -/
  countWeight : Nat
  deriving Inhabited

/-- Everything the verifier folds: base constraints, then LogUp. -/
def Air.constraints (a : Air) : List Expr := a.base ++ logupConstraints a.lookups

namespace InputAir
-- preprocessed: id 0, pos 1, lit 2, len 3, is_last 4, is_real 5; main: use 0
def base : List Expr :=
  [ isTrans * ((1 - p 4) * (m' 0 - m 0)),        -- (I1)
    (1 - p 5) * m 0 ]                             -- (I2)
def lookups : List Lookup :=
  [ ⟨copyBus, [[p 0, p 1, p 2, p 3]], [-(m 0)]⟩ ]
def air : Air := ⟨"input", 1, 6, 0, 0, base, lookups, 0⟩
end InputAir

namespace DerivedAir
-- main: id 0, pos 1, lit 2, len 3, is_last 4, use 5, mult 6, is_real 7
-- public: id_start 0, id_end 1, is_final 2
def idBound : Expr := pv 1 - pv 2
def base : List Expr :=
  [ boolC (m 4), boolC (m 7),
    isFirst * (m 7 - 1), isFirst * (m 0 - pv 0), isFirst * (m 1 - 1),
    isTrans * (m' 0 - m 0 - m 4),                              -- (D1)
    isTrans * ((m 4 - 1) * (m 1 - m' 1 + 1)),                  -- (D2)
    isTrans * (m 4 * (m' 1 - 1)),
    m 4 * (m 1 - m 3),                                         -- (D3)
    isTrans * ((m 4 - 1) * (m 3 - m' 3)),                      -- (D4)
    isTrans * ((m 4 - 1) * (m 5 - m' 5)),
    isTrans * ((1 - m 7) * m' 7),                              -- (D5)
    (1 - m 7) * m 5,
    (1 - m 7) * m 6,
    isTrans * ((m 7 - m' 7) * (1 - m 4)),                      -- (D6)
    isLastRow * (m 7 * (1 - m 4)),
    isTrans * ((m 7 - m' 7) * (m 0 - idBound)),                -- (D7)
    isLastRow * (m 7 * (m 0 - idBound)) ]
def lookups : List Lookup :=
  [ ⟨copyBus, [[m 0, m 1, m 2, m 3]], [-(m 5)]⟩,
    ⟨memBus, [[m 0, 0, m 2]], [-(m 6)]⟩ ]
def air : Air := ⟨"derived", 8, 0, 3, 1, base, lookups, 0⟩
end DerivedAir

namespace HintAir
-- line 0, h 1, hidx 2, pos 3, len 4, lit 5, is_unit 6, s_u 7, seen 8, last 9,
-- chain_reset 10, mult 11, lo 12, hi 13, is_real 14; public: id_start 0, id_end 1
def base : List Expr :=
  [ boolC (m 6), boolC (m 8), boolC (m 9), boolC (m 10), boolC (m 14),
    isFirst * (m 3 - 1), isFirst * (m 8 - m 6), isFirst * (m 14 - 1), isFirst * (m 2 - 1),
    isFirst * (m 0 - pv 0),
    isTrans * ((1 - m 9) * (m' 1 - m 1)),                      -- (H1)
    isTrans * ((1 - m 9) * (m' 2 - m 2)),
    isTrans * ((1 - m 9) * (m' 4 - m 4)),
    isTrans * ((1 - m 9) * (m' 3 - m 3 - 1)),                  -- (H2)
    isTrans * (m 9 * (m' 3 - 1)),
    m 9 * (m 3 - m 4),                                         -- (H3)
    isTrans * (m' 14 * (m' 8 - (1 - m 9) * m 8 - m' 6)),       -- (H4)
    m 9 * (m 8 - 1),
    m 9 * (m 0 - 1 - m 1 - m 12 - 65536 * m 13),               -- (H5)
    isTrans * ((1 - m 14) * m' 14),                            -- (H6)
    (1 - m 14) * (1 - m 6),
    (1 - m 14) * m 9,
    (1 - m 14) * m 11,
    (1 - m 6) * m 11,                                          -- (H7)
    (1 - m 9) * m 10,                                          -- (H8)
    isTrans * (m' 0 - m 0 - m 10),
    isTrans * (m 9 * (m 10 - 1) * (m' 2 - m 2 - 1)),
    isTrans * (m 10 * (m' 2 - 1)),
    isTrans * ((m 14 - m' 14) * (1 - m 10)),                   -- (H9)
    isTrans * ((m 14 - m' 14) * (m 0 - pv 1)),
    isLastRow * (m 14 * (1 - m 10)),
    isLastRow * (m 14 * (m 0 - pv 1)) ]
def lookups : List Lookup :=
  [ ⟨copyBus, [[m 1, m 3, m 5, m 4]], [m 14]⟩,
    ⟨memBus, [[m 0, m 7, m 5], [m 0, m 2, 0 - m 5]], [1 - m 6, -(m 11)]⟩,
    ⟨rngBus, [[m 2 - 1 - m 7], [m 12]], [1 - m 6, m 9]⟩,
    ⟨rngBus, [[m 13]], [m 9]⟩ ]
def air : Air := ⟨"hint", 15, 0, 2, 1, base, lookups, 5⟩
end HintAir

namespace ConflictAir
-- line 0, h 1, pos 2, len 3, lit 4, s_u 5, last 6, lo 7, hi 8, is_real 9
def base : List Expr :=
  [ boolC (m 6), boolC (m 9),
    isFirst * (m 9 - 1), isFirst * (m 0 - pv 0), isFirst * (m 2 - 1),
    isTrans * (m' 0 - m 0 - m 6),                              -- (C1)
    isTrans * ((1 - m 6) * (m' 1 - m 1)),                      -- (C2)
    isTrans * ((1 - m 6) * (m' 3 - m 3)),
    isTrans * ((1 - m 6) * (m' 2 - m 2 - 1)),                  -- (C3)
    isTrans * (m 6 * (m' 2 - 1)),
    m 6 * (m 2 - m 3),                                         -- (C4)
    m 6 * (m 0 - 1 - m 1 - m 7 - (32768 * 2) * m 8),           -- (C5)
    isTrans * ((1 - m 9) * m' 9),                              -- (C6)
    (1 - m 9) * m 6,
    isTrans * ((m 9 - m' 9) * (1 - m 6)),                      -- (C7)
    isLastRow * (m 9 * (1 - m 6)),
    isTrans * ((m 9 - m' 9) * (m 0 - pv 1)),                   -- (C8)
    isLastRow * (m 9 * (m 0 - pv 1)) ]
def lookups : List Lookup :=
  [ ⟨copyBus, [[m 1, m 2, m 4, m 3]], [m 9]⟩,
    ⟨memBus, [[m 0, m 5, m 4]], [m 9]⟩,
    ⟨rngBus, [[m 7], [m 8]], [m 6, m 6]⟩ ]
def air : Air := ⟨"conflict", 10, 0, 2, 1, base, lookups, 4⟩
end ConflictAir

namespace RangeAir
def lookups : List Lookup := [ ⟨rngBus, [[p 0]], [-(m 0)]⟩ ]
def air : Air := ⟨"range", 1, 1, 0, 0, [], lookups, 0⟩
end RangeAir

/-- The batch, in `build_airs` order. -/
def airs : List Air := [InputAir.air, DerivedAir.air, HintAir.air, ConflictAir.air, RangeAir.air]

/-- The number of buses. -/
def numBuses : Nat := 3

end Verifier
