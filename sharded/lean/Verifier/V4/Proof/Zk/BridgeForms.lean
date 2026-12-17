import Verifier.V4.Proof.BridgeBus

/-!
# The ZK constraint forms, rewritten into the forms the model consumes

The zero-knowledge tree (`zk-optimized-lrup`) emits the line
tables `T_derived`, `T_hint`, `T_conflict` in degree-2 forms and, with private shard
boundaries, without any end binding.  This file holds, independently of the
executable ZK verifier, the row-level identities and row structures the ZK bridge
(`Zk/BridgeRowsZk.lean`) uses to reach the private-boundary model
(`DerivedOKp`, `HintOKp`, `ConflictOKp` of `Soundness/V4/Private/Model.lean`).

1. **H4**.  ZK emits `is_real' · (seen' − seen + last − is_unit') = 0`
   (transition) and keeps `last · (seen − 1) = 0` (every row); the model has
   `is_real' · (seen' − (1 − last) · seen − is_unit') = 0`.  `h4_model_iff_zk`: under the
   second conjunct the two are equivalent, over any commutative ring, with no booleanity.
2. **H8**.  ZK emits `(last − Δ) · (hidx' − hidx − 1) = 0` with `(1 − last) · Δ = 0`
   (both transition); the model has `last · (1 − Δ) · (hidx' − hidx − 1) = 0`.
   `h8_model_iff_zk`: equivalent under the first conjunct, no booleanity.
3. **Last row**.  Every line table carries `is_real[N−1] = 0` (the model's
   `last_isReal`); `real_step_of_last_zero` shows the constraints force a real→pad step at a
   transition row.
4. **Mask columns**.  The three terminal-mask columns sit at main columns `w, w+1, w+2`
   (`w` = the AIR's non-ZK main width).  `segOf` reads only columns below `w`
   (`segOf_congr_main`), and so do the row structures (they are stated on cells
   `a 0 … a (w−1)`).
5. **No same-bus packing**.  `rowOccs` of an AIR whose lookup list is the unpacked
   (one tuple per column) version of another's is the *same list* of occurrences
   (`rowOccs_of_unpacked`).

Each ZK row structure (`DerivedRowZk`, `HintRowZk`, `ConflictRowZk`) lists the base
constraints of the Rust ZK `eval` (`lrup-air/src/{derived,hint,conflict}.rs`, `Ends::Private`)
in emission order, in the indicator vocabulary of `BridgeRows.lean` (`a` the row, `b` the next
row, `f`/`t`/`l` the first/transition/last-row indicators, `s` the public `id_start`), with the
same field names as the non-ZK structure where the constraint is unchanged.
-/

namespace Verifier.V4.Zk

open Verifier
open Verifier.V4
open Soundness.Model (F)
open Soundness.V4.Model (DerivedTable HintTable ConflictTable Segment)

/-! ## 1–3. Pointwise identities, over any commutative ring -/

section Generic
variable {R : Type*} [CommRing R]

/-- **H4**: with `last · (seen − 1) = 0` on the current row, the model's degree-3 form
`r' · (s' − (1 − l) · s − u') = 0` and the ZK degree-2 form `r' · (s' − s + l − u') = 0`
(`r' = is_real'`, `s = seen`, `s' = seen'`, `l = last`, `u' = is_unit'`) are equivalent. -/
theorem h4_model_iff_zk (r' s s' l u' : R) (hl : l * (s - 1) = 0) :
    r' * (s' - (1 - l) * s - u') = 0 ↔ r' * (s' - s + l - u') = 0 := by
  constructor
  · intro h; linear_combination h - r' * hl
  · intro h; linear_combination h + r' * hl

/-- **H4**, the direction the bridge uses: ZK form and `last · (seen − 1) = 0` give the
model form. -/
theorem h4_model_of_zk {r' s s' l u' : R} (hz : r' * (s' - s + l - u') = 0)
    (hl : l * (s - 1) = 0) : r' * (s' - (1 - l) * s - u') = 0 :=
  (h4_model_iff_zk r' s s' l u' hl).mpr hz

/-- **H8**: with `(1 − last) · Δ = 0`, the model's `l · (1 − Δ) · D = 0` and the ZK
`(l − Δ) · D = 0` (`D = hidx' − hidx − 1`) are equivalent. -/
theorem h8_model_iff_zk (l Δ D : R) (h1 : (1 - l) * Δ = 0) :
    l * (1 - Δ) * D = 0 ↔ (l - Δ) * D = 0 := by
  constructor
  · intro h; linear_combination h - D * h1
  · intro h; linear_combination h + D * h1

/-- **H8**, the direction the bridge uses. -/
theorem h8_model_of_zk {l Δ D : R} (hz : (l - Δ) * D = 0) (h1 : (1 - l) * Δ = 0) :
    l * (1 - Δ) * D = 0 :=
  (h8_model_iff_zk l Δ D h1).mpr hz

end Generic

/-! ## The reserved pad row, on the soundness side

In Rust the line tables are committed at `(rows + 1).next_power_of_two()` rows
(`lrup_shard::line_table_height`), so the honest trace always ends in a pad row; on the Lean
side the ZK trace of an instance with `degree_bits = db` has `2^(db−1)` rows and the number
of real rows is not known to the verifier.  Soundness needs no such fact: the constraints
`is_real[0] = 1`, booleanity, and `is_real[N−1] = 0` already force a real→pad step at a
*transition* row `i` (`i + 1 < N`, `is_real[i] = 1`, `is_real[i+1] = 0`), where the
transition forms `(is_real − is_real') · (…) = 0` (D6, H9, C7) apply.  The statement is about a column of the trace,
not a row identity, so it is stated with the three constraints as hypotheses. -/

/-- A boolean column that is `1` at row `0` and `0` at row `N − 1` steps from `1` to `0` at
some transition row; in particular `N ≥ 2`. -/
theorem real_step_of_last_zero {R : Type*} [CommRing R] [IsDomain R] {N : ℕ} {r : ℕ → R}
    (hN : 0 < N) (hbool : ∀ i, i < N → r i * (r i - 1) = 0) (h0 : r 0 = 1)
    (hlast : r (N - 1) = 0) :
    2 ≤ N ∧ ∃ i, i + 1 < N ∧ r i = 1 ∧ r (i + 1) = 0 := by
  have hex : ∃ j, j < N ∧ r j = 0 := ⟨N - 1, by omega, hlast⟩
  classical
  let j := Nat.find hex
  have hj : j < N ∧ r j = 0 := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h
    have : r 0 = 0 := h ▸ hj.2
    rw [h0] at this
    exact one_ne_zero this
  have hmin : ¬ (j - 1 < N ∧ r (j - 1) = 0) := Nat.find_min hex (by omega)
  have hr : r (j - 1) ≠ 0 := fun h => hmin ⟨by omega, h⟩
  have hb := hbool (j - 1) (by omega)
  have h1 : r (j - 1) = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact absurd h hr
    · exact sub_eq_zero.mp h
  refine ⟨by omega, j - 1, by omega, h1, ?_⟩
  rw [show j - 1 + 1 = j by omega]
  exact hj.2

/-- At the real→pad step, a transition constraint `(r i − r (i+1)) · x = 0` gives `x = 0`:
this is how the transition forms of D6, H9, C7 constrain the end of the real region. -/
theorem bind_at_step {R : Type*} [CommRing R] {r : ℕ → R} {i : ℕ} {x : R}
    (hi : r i = 1) (hi' : r (i + 1) = 0) (h : (r i - r (i + 1)) * x = 0) : x = 0 := by
  rw [hi, hi', sub_zero, one_mul] at h
  exact h

/-! ## The ZK forms in the model's vocabulary (tables of `Soundness.V4.Model`) -/

/-- (H4) on a model hint table, from the ZK form on rows `i, i+1` and `h4last` on row `i`:
the field `HintOK.h4`. -/
theorem HintTable.h4_of_zk (T : HintTable) (i : ℕ)
    (hz : T.isReal (i + 1) * (T.seen (i + 1) - T.seen i + T.last i - T.isUnit (i + 1)) = 0)
    (hl : T.last i * (T.seen i - 1) = 0) :
    T.isReal (i + 1) * (T.seen (i + 1) - (1 - T.last i) * T.seen i - T.isUnit (i + 1)) = 0 :=
  h4_model_of_zk hz hl

/-- (H8) on a model hint table, from the ZK step and the line conjunct on the same
transition: the field `HintOK.h8step`. -/
theorem HintTable.h8step_of_zk (T : HintTable) (i : ℕ)
    (hz : (T.last i - (T.line (i + 1) - T.line i)) * (T.hidx (i + 1) - T.hidx i - 1) = 0)
    (h1 : (1 - T.last i) * (T.line (i + 1) - T.line i) = 0) :
    T.last i * (1 - (T.line (i + 1) - T.line i)) * (T.hidx (i + 1) - T.hidx i - 1) = 0 :=
  h8_model_of_zk hz h1

/-! ## The ZK row equations (private shard boundaries)

The base constraints of the plain (shards `≥ 1`) line tables of `zk_priv_airs`, in emission
order, in the indicator vocabulary of `BridgeRows.lean`.  Compared with the non-ZK
`DerivedRow`/`HintRow`/`ConflictRow`: no end binding (D7, the second conjunct of H9, C8 and
their last-row variants), no zeroing of `T_derived`'s `mult` on padding rows, the degree-2 forms
of H4 and H8, and `lReal : l · is_real = 0` (the table ends in a padding row).  The only public
read is `s = id_start`. -/

/-- `PrivDerivedAir::eval` (plain) on one row. -/
structure DerivedRowZk (a b : ℕ → Fp) (f t l s : Fp) : Prop where
  bL : a 3 * (a 3 - 1) = 0
  bR : a 6 * (a 6 - 1) = 0
  fReal : f * (a 6 - 1) = 0
  fId : f * (a 0 - s) = 0
  fPos : f * (a 1 - 1) = 0
  tId : t * (b 0 - a 0 - a 3) = 0
  tPos : t * ((a 3 - 1) * (a 1 - b 1 + 1)) = 0
  tPosR : t * (a 3 * (b 1 - 1)) = 0
  tReal : t * ((1 - a 6) * b 6) = 0
  gUse : (1 - a 6) * a 4 = 0
  t6 : t * ((a 6 - b 6) * (1 - a 3)) = 0
  lReal : l * a 6 = 0

/-- `PrivHintAir::eval` (plain) on one row: `h4last` emitted before the transition (H4), the
degree-2 forms `tSeenZk` (H4) and `tStepZk` (H8), H9's first conjunct only. -/
structure HintRowZk (a b : ℕ → Fp) (f t l s : Fp) : Prop where
  bU : a 5 * (a 5 - 1) = 0
  bS : a 7 * (a 7 - 1) = 0
  bL : a 8 * (a 8 - 1) = 0
  bR : a 10 * (a 10 - 1) = 0
  fPos : f * (a 3 - 1) = 0
  fSeen : f * (a 7 - a 5) = 0
  fReal : f * (a 10 - 1) = 0
  fHidx : f * (a 2 - 1) = 0
  fLine : f * (a 0 - s) = 0
  tH : t * ((1 - a 8) * (b 1 - a 1)) = 0
  tHidx : t * ((1 - a 8) * (b 2 - a 2)) = 0
  tPos : t * ((1 - a 8) * (b 3 - a 3 - 1)) = 0
  tPosR : t * (a 8 * (b 3 - 1)) = 0
  h4last : a 8 * (a 7 - 1) = 0
  tSeenZk : t * (b 10 * (b 7 - a 7 + a 8 - b 5)) = 0
  tReal : t * ((1 - a 10) * b 10) = 0
  gUnit : (1 - a 10) * (1 - a 5) = 0
  gLast : (1 - a 10) * a 8 = 0
  gMultR : (1 - a 10) * a 9 = 0
  gMultU : (1 - a 5) * a 9 = 0
  tLine : t * ((1 - a 8) * (b 0 - a 0)) = 0
  tStepZk : t * ((a 8 - (b 0 - a 0)) * (b 2 - a 2 - 1)) = 0
  tReset : t * ((b 0 - a 0) * (b 2 - 1)) = 0
  t9 : t * ((a 10 - b 10) * (1 - (b 0 - a 0))) = 0
  lReal : l * a 10 = 0

/-- (H4) at the cells, gated by the transition indicator: the model's degree-3 form. -/
theorem tSeen_of_zk {a b : ℕ → Fp} {t : Fp} (hz : t * (b 10 * (b 7 - a 7 + a 8 - b 5)) = 0)
    (hl : a 8 * (a 7 - 1) = 0) : t * (b 10 * (b 7 - (1 - a 8) * a 7 - b 5)) = 0 := by
  linear_combination hz + t * b 10 * hl

/-- (H8) at the cells, gated by the transition indicator: the model's degree-3 form. -/
theorem tStep_of_zk {a b : ℕ → Fp} {t : Fp}
    (hz : t * ((a 8 - (b 0 - a 0)) * (b 2 - a 2 - 1)) = 0)
    (h1 : t * ((1 - a 8) * (b 0 - a 0)) = 0) :
    t * (a 8 * (1 - (b 0 - a 0)) * (b 2 - a 2 - 1)) = 0 := by
  linear_combination hz + (b 2 - a 2 - 1) * h1

/-- `PrivConflictAir::eval` (plain) on one row: no C8. -/
structure ConflictRowZk (a b : ℕ → Fp) (f t l s : Fp) : Prop where
  bL : a 5 * (a 5 - 1) = 0
  bR : a 7 * (a 7 - 1) = 0
  fReal : f * (a 7 - 1) = 0
  fLine : f * (a 0 - s) = 0
  fPos : f * (a 2 - 1) = 0
  tLine : t * (b 0 - a 0 - a 5) = 0
  tH : t * ((1 - a 5) * (b 1 - a 1)) = 0
  tPos : t * ((1 - a 5) * (b 2 - a 2 - 1)) = 0
  tPosR : t * (a 5 * (b 2 - 1)) = 0
  tReal : t * ((1 - a 7) * b 7) = 0
  gLast : (1 - a 7) * a 5 = 0
  t7 : t * ((a 7 - b 7) * (1 - a 5)) = 0
  lReal : l * a 7 = 0

/-! ## 4. The mask columns are invisible to `segOf`

The ZK main trace of an AIR of non-ZK main width `w` has width `w + 3`; columns
`w, w+1, w+2` carry the terminal mask and are read by no AIR constraint and no lookup (that
is a fact about the ZK AIR data, decided by the exec-dependent half, e.g. `varsOK` of
every base constraint and lookup expression against `main c` with `c < w`).  The bridge's
projection to the model reads only columns below the non-ZK widths `1, 7, 11, 8, 1`
(`InputAir`, `DerivedAir`, `HintAir`, `ConflictAir`, `RangeAir` `mainWidth`), so any two
main traces agreeing there give the same segment. -/

/-- `inputTbl` reads main column `0` only. -/
theorem inputTbl_congr {n : ℕ} {main main' pre : ℕ → ℕ → Fp}
    (h : ∀ j, main j 0 = main' j 0) : inputTbl n main pre = inputTbl n main' pre := by
  simp only [inputTbl, h]

/-- `derivedTbl` reads main columns `0 … 6` only. -/
theorem derivedTbl_congr {n : ℕ} {main main' : ℕ → ℕ → Fp}
    (h : ∀ c, c < 7 → ∀ j, main j c = main' j c) : derivedTbl n main = derivedTbl n main' := by
  simp only [derivedTbl, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega)]

/-- `hintTbl` reads main columns `0 … 10` only. -/
theorem hintTbl_congr {n : ℕ} {main main' : ℕ → ℕ → Fp}
    (h : ∀ c, c < 11 → ∀ j, main j c = main' j c) : hintTbl n main = hintTbl n main' := by
  simp only [hintTbl, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega),
    h 9 (by omega), h 10 (by omega)]

/-- `conflictTbl` reads main columns `0 … 7` only. -/
theorem conflictTbl_congr {n : ℕ} {main main' : ℕ → ℕ → Fp}
    (h : ∀ c, c < 8 → ∀ j, main j c = main' j c) : conflictTbl n main = conflictTbl n main' := by
  simp only [conflictTbl, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

/-- `rngTbl` reads main column `0` only. -/
theorem rngTbl_congr {n : ℕ} {main main' pre : ℕ → ℕ → Fp}
    (h : ∀ j, main j 0 = main' j 0) : rngTbl n main pre = rngTbl n main' pre := by
  simp only [rngTbl, h]

/-- **The mask columns are invisible to the bridge**: two main traces of a shard that agree
on the non-ZK columns of each instance (`T_input` column `0` if present, `T_derived`
`0 … 6`, `T_hint` `0 … 10`, `T_conflict` `0 … 7`, `T_range` `0`) give the same segment of
the model, whatever the columns from the non-ZK width on (the three mask columns) hold. -/
theorem segOf_congr_main (w : Bool) (db : ℕ → ℕ) {main main' : ℕ → ℕ → ℕ → Fp}
    (pre : ℕ → ℕ → ℕ → Fp) (st en : ℕ) (fin : Bool)
    (hI : w = true → ∀ j, main 0 j 0 = main' 0 j 0)
    (hD : ∀ c, c < 7 → ∀ j, main (dOff w) j c = main' (dOff w) j c)
    (hH : ∀ c, c < 11 → ∀ j, main (dOff w + 1) j c = main' (dOff w + 1) j c)
    (hC : ∀ c, c < 8 → ∀ j, main (dOff w + 2) j c = main' (dOff w + 2) j c)
    (hR : ∀ j, main (dOff w + 3) j 0 = main' (dOff w + 3) j 0) :
    segOf w db main pre st en fin = segOf w db main' pre st en fin := by
  have hin : (if w then some (inputTbl (2 ^ db 0) (main 0) (pre 0)) else none) =
      (if w then some (inputTbl (2 ^ db 0) (main' 0) (pre 0)) else none) := by
    cases w
    · rfl
    · simp only [ite_true, inputTbl_congr (hI rfl)]
  unfold segOf
  rw [hin, derivedTbl_congr hD, hintTbl_congr hH, conflictTbl_congr hC, rngTbl_congr hR]

/-! ## 5. No same-bus packing: the per-row occurrence list is unchanged

The non-ZK AIRs pack same-bus interactions into one `Lookup` with several tuples (`T_hint`'s
MEM consume/provide and its two RANGE lookups, `T_conflict`'s two RANGE lookups); the ZK
tree packs nothing, so its lookup list is the *unpacked* list, one
`Lookup` per tuple, in the same order.  `rowOccs` flattens every lookup into its
`(tuple, multiplicity)` pairs, so it sees no difference: the occurrences of every row are
the same list, hence the same multiset per bus, and `rowNet`/`tableOccs` coincide.

The model's bus vocabulary (`Soundness/V4/Model/Buses.lean`, `fcount` per interaction)
has no notion of packing at all, so the statement lives at the level of `rowOccs`.  What the
exec-dependent half must show is the data equation `ZkAir.lookups = unpackLookups
NonZkAir.lookups` for `T_hint` and `T_conflict` (and `ZkAir.lookups = NonZkAir.lookups`
for the three AIRs that never packed), by `decide`/`rfl` on the transcribed AIRs; then
`hint_rowNet`, `conflict_rowNet` etc. of `BridgeBus.lean` transfer through
`rowNet_of_unpacked`. -/

/-- One packed lookup column split into one column per tuple, each with its own
multiplicity, on the same bus. -/
def unpackLookup (l : Lookup) : List Lookup :=
  (l.tuples.zip l.mults).map fun p => ⟨l.bus, [p.1], [p.2]⟩

/-- A list of lookup columns with every column unpacked, in order. -/
def unpackLookups (ls : List Lookup) : List Lookup := ls.flatMap unpackLookup

/-- **Unpacking preserves the occurrences of every row**: an AIR whose lookups are the
unpacked lookups of another has, on every row, the same list of occurrences. -/
theorem rowOccs_of_unpacked {a a' : Air} (h : a'.lookups = unpackLookups a.lookups)
    (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j : ℕ) :
    rowOccs a' n main pre pub j = rowOccs a n main pre pub j := by
  simp only [rowOccs, h, unpackLookups, unpackLookup, List.flatMap_assoc, List.flatMap_map]
  congr 1
  funext l
  rw [List.map_eq_flatMap]
  rfl

/-- Unpacking preserves the occurrences of a whole table. -/
theorem tableOccs_of_unpacked {a a' : Air} (h : a'.lookups = unpackLookups a.lookups)
    (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) :
    tableOccs a' n main pre pub = tableOccs a n main pre pub := by
  unfold tableOccs
  congr 1
  funext j
  exact rowOccs_of_unpacked h n main pre pub j

/-- Unpacking preserves the net weight of every row towards every `(bus, tuple)`, so the
`*_rowNet` lemmas of `BridgeBus.lean` transfer to the ZK AIRs. -/
theorem rowNet_of_unpacked {a a' : Air} (h : a'.lookups = unpackLookups a.lookups)
    (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j b : ℕ) (t : List Fp) :
    Bridge.rowNet a' n main pre pub j b t = Bridge.rowNet a n main pre pub j b t := by
  unfold Bridge.rowNet
  rw [rowOccs_of_unpacked h]

/-- Unpacking an already unpacked lookup (one tuple, one multiplicity) changes nothing. -/
theorem unpackLookup_single (bus : ℕ) (t : List Expr) (μ : Expr) :
    unpackLookup ⟨bus, [t], [μ]⟩ = [⟨bus, [t], [μ]⟩] := rfl

/-- The three AIRs that never packed (`T_input`, `T_derived`, `T_range`: one tuple per
lookup) are their own unpacking. -/
theorem unpackLookups_input : unpackLookups InputAir.lookups = InputAir.lookups := rfl

/-- See `unpackLookups_input`. -/
theorem unpackLookups_derived : unpackLookups DerivedAir.lookups = DerivedAir.lookups := rfl

/-- See `unpackLookups_input`. -/
theorem unpackLookups_range : unpackLookups RangeAir.lookups = RangeAir.lookups := rfl

/-- `hint_rowNet` for any AIR whose lookups are `T_hint`'s, unpacked (five columns: COPY,
MEM consume, MEM provide, R_ord, R_gap). -/
theorem hint_rowNet_of_unpacked {a' : Air} (h : a'.lookups = unpackLookups HintAir.lookups)
    (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j b : ℕ) (t : List Fp) :
    Bridge.rowNet a' n main pre pub j b t =
      (if 0 = b ∧ [main j 1, main j 3, main j 4, main j 8] = t then main j 10 else 0) +
      ((if 1 = b ∧ [main j 0, main j 6, main j 4] = t then 1 - main j 5 else 0) +
        ((if 1 = b ∧ [main j 0, main j 2, -main j 4] = t then -main j 9 else 0) +
          ((if 2 = b ∧ [main j 2 - 1 - main j 6] = t then main j 10 else 0) +
            if 2 = b ∧ [main j 0 - 1 - main j 1 - 1048576 * (main j 2 - 1 - main j 6)] = t then
              main j 5 * main j 10 else 0))) := by
  rw [rowNet_of_unpacked (a := HintAir.air) h, hint_rowNet]

/-- `conflict_rowNet` for any AIR whose lookups are `T_conflict`'s, unpacked (four
columns: COPY, MEM, RANGE `hi`, RANGE `lo`). -/
theorem conflict_rowNet_of_unpacked {a' : Air}
    (h : a'.lookups = unpackLookups ConflictAir.lookups)
    (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j b : ℕ) (t : List Fp) :
    Bridge.rowNet a' n main pre pub j b t =
      (if 0 = b ∧ [main j 1, main j 2, main j 3, main j 5] = t then main j 7 else 0) +
      ((if 1 = b ∧ [main j 0, main j 4, main j 3] = t then main j 7 else 0) +
        ((if 2 = b ∧ [main j 6] = t then main j 5 else 0) +
          if 2 = b ∧ [main j 0 - 1 - main j 1 - 1048576 * main j 6] = t then main j 5 else 0)) := by
  rw [rowNet_of_unpacked (a := ConflictAir.air) h, conflict_rowNet]

end Verifier.V4.Zk
