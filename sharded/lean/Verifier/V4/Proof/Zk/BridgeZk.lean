import Verifier.V4.Proof.Zk.BridgeInputZk
import Verifier.V4.Proof.Bridge
import Soundness.V4.Analysis.BusProvider
import Soundness.V4.Private.Theorem

set_option autoImplicit false

/-!
# From the ZK shards' rows to the private-boundary model, and UNSAT of the committed formula

The ZK analogue of `V4/Proof/Bridge.lean` (`validShardedTrace_of`, `cnf_unsat_of_rowFacts`), for
the sharded ZK verifier with private shard boundaries.

**Hypotheses** (`ZkRowFacts r o main pre`): a ZK run `r` passing every non-PCS check of
`zkVerifyProg` (`ZkShardedRun.Checks`); an opening `o` of `com_F` at T_input's committed log
height whose skeleton cells (committed even rows, `o.cell (2j) c`) are shard `0`'s
preprocessed cells; every base constraint of every ZK AIR of every shard vanishes on every
row of the trace subgroup of the **true** height `2^(db − 1)` (`AirRowsOK`, over the cells
`main`, `pre`); and the joint lookup occurrences of all shards balance (`NetZero`).

**Conclusions.**  `validPrivTrace_ofZk`: if `decodeSkeleton o = some cnf`, the trace
`traceOfZk` — every shard's segment with `id_start := n + 1` in shard `0` (fixed by ANCHOR,
`n` the clause count), the public base otherwise, `T_range`'s `val`, `mult` main columns, and
the layout `starts 0 = n`, `starts k = base k − 1` (ids `0`-based) — is a `ValidPrivTrace` of
`Soundness.V4.Private` for `formulaOf cnf`.  `decodeSkeleton_some_ofZk`: the skeleton is
canonical, so such a `cnf` exists.  `cnf_unsat_of_zkRowFacts`: every decoded formula is
unsatisfiable, as a core `Std.Sat.CNF` (through `main_theorem_private`).

The proof, besides the per-table facts of `BridgeRowsZk`/`BridgeBusZk`/`BridgeInputZk`:
* **ANCHOR** (`anchor_ids`): the bus has exactly the four participants of shard `0`; the line
  tables' `is_first` is the first-row indicator, T_input's `is_final` the indicator of its last
  real row, so balance at each table's row-0 id forces it to be `id_{r−1} + 1`;
* **RANGE** has the model's participants only (hint, conflict, T_range; T_input's literals are
  checked nonzero by I8', not by a lookup), so it balances as in the non-ZK bridge;
* **MEM** has four-element tuples; T_derived's provide reads its public `is_final`, which is
  the segment's (`zkPubF_derived`);
* **layout** (`ZkShardedRun.layout`): shard `k ≥ 1` starts at `base k`, and
  `base (k + 1) = base k + zkStep`, `zkStep` the segment's `step` (`step_segOfZk`); shard `0`'s
  range `[n, n + step)` ends below `base 1 − 1` because the clause count is below T_input's
  height (`clauseCount_lt`: T_input ends in a padding row);
* **literals** (`maxVar_double_lt`, `cnf_vars_of_ne`): every decoded literal is nonzero with
  `2 |l| < p` (`decoded_encodes`), which gives the model's `2 · maxVar < p` and core's variable
  bounds.
-/

namespace Verifier.V4.Zk

open Verifier Verifier.V4
open Soundness.Model (F goldilocks)
open Soundness.V4.Model (fcount Segment)
open Soundness.V4.Private (PrivTrace ValidPrivTrace memProvideP memConsumeP)
open Verifier.Bridge (enc4)

/-! ## The hypotheses -/

/-- **What the protocol half delivers for a ZK run** (the ZK `RowFacts`): the non-PCS checks,
the opening's skeleton as shard `0`'s preprocessed T_input cells, every base constraint of every
ZK AIR on every row of the true trace subgroup, and the joint LogUp balance. -/
structure ZkRowFacts (r : ZkShardedRun) (o : ZkOpening) (main pre : ℕ → ℕ → ℕ → ℕ → Fp) :
    Prop where
  checks : r.Checks
  logHeight : o.logHeight = r.fcom.logHeight
  skeleton : ∀ j < 2 ^ o.logHeight, ∀ c < 7, pre 0 0 j c = (o.cell (2 * j) c).toF
  rows : ∀ k < r.shards.length, ∀ i < (r.shard k).numInst,
    AirRowsOK ((r.shard k).air i) (2 ^ (r.shard k).tdb i) (main k i) (pre k i)
      ((r.shard k).pubF i)
  net : NetZero (jointOccsOf r.shards.length (fun k => (r.shard k).rowShape) main pre)

/-! ## The trace -/

/-- The `id_start` the model sees: `n + 1` for shard `0` (ANCHOR), the public one otherwise. -/
def stZk (r : ZkShardedRun) (n k : ℕ) : ℕ := if k = 0 then n + 1 else (r.shard k).spec.idStart

/-- The trace of the private-boundary model a ZK run determines, for a formula with `n`
clauses: shard `0` starts at the first derived id `n` (`0`-based), shard `k ≥ 1` at its base
minus one. -/
noncomputable def traceOfZk (r : ZkShardedRun) (main pre : ℕ → ℕ → ℕ → ℕ → Fp) (n : ℕ) :
    PrivTrace where
  numSegs := r.shards.length
  seg k := segOfZk (r.shard k).spec.withInput (r.shard k).tdb (main k) (pre k) (stZk r n k)
    (r.shard k).spec.isFinal
  starts k := if k = 0 then n else r.base k - 1

/-! ## Per-shard facts -/

section
variable {r : ZkShardedRun} {o : ZkOpening} {main pre : ℕ → ℕ → ℕ → ℕ → Fp}
  (h : ZkRowFacts r o main pre)
include h

theorem ZkRowFacts.lay : 0 < r.shards.length ∧
    (∀ k < r.shards.length,
      (r.shard k).spec.idStart = (if k = 0 then 0 else r.base k) ∧
      ((r.shard k).spec.isFinal = true ↔ k + 1 = r.shards.length) ∧
      ((r.shard k).spec.withInput = true ↔ k = 0)) ∧
    r.base r.shards.length ≤ 2 ^ zkIdSpaceBits :=
  ZkShardedRun.layout h.checks.specs

theorem ZkRowFacts.shape (k : ℕ) (hk : k < r.shards.length) :
    ZkShapeFacts r.fcom.inputDb (r.shard k).spec (r.shard k).proof :=
  zkShapeFacts_of (h.checks.shape _ (r.shard_mem hk))

theorem ZkRowFacts.w0 : (r.shard 0).spec.withInput = true :=
  ((h.lay.2.1 0 h.lay.1).2.2).mpr rfl

theorem ZkRowFacts.wk {k : ℕ} (hk : k < r.shards.length) (hk0 : k ≠ 0) :
    (r.shard k).spec.withInput = false := by
  have := (h.lay.2.1 k hk).2.2
  cases hw : (r.shard k).spec.withInput
  · rfl
  · exact absurd (this.mp hw) hk0

omit h in
theorem numInst_eq (sh : ZkShard) : sh.numInst = dOff sh.spec.withInput + 4 :=
  zkShardAirs_length _

omit h in
theorem air_eq (sh : ZkShard) (i : ℕ) : sh.air i = (zkShardAirs sh.spec.withInput).getD i default :=
  rfl

theorem ZkRowFacts.tdb_le {k : ℕ} (hk : k < r.shards.length) {i : ℕ}
    (hi : i < dOff (r.shard k).spec.withInput + 4) : (r.shard k).tdb i ≤ 30 := by
  have := (h.shape k hk).db_le i (by rw [ZkShardSpec.zkAirs, zkShardAirs_length]; exact hi)
  unfold ZkShard.tdb ZkShard.db; omega

theorem ZkRowFacts.tdb_rng {k : ℕ} (hk : k < r.shards.length) :
    (r.shard k).tdb (dOff (r.shard k).spec.withInput + 3) = 20 := by
  have := (h.shape k hk).db_rng
  rw [ZkShardSpec.zkAirs, zkShardAirs_length, show dOff (r.shard k).spec.withInput + 4 - 1 =
    dOff (r.shard k).spec.withInput + 3 by omega] at this
  unfold ZkShard.tdb ZkShard.db; rw [this]; rfl

theorem ZkRowFacts.tdb_input : (r.shard 0).tdb 0 = o.logHeight := by
  have := (h.shape 0 h.lay.1).db_input h.w0
  unfold ZkShard.tdb ZkShard.db; rw [this, ZkFormulaCommitment.inputDb, h.logHeight]; rfl

/-- The rows of shard `k`'s instance `i`, at the ZK AIR of its position. -/
theorem ZkRowFacts.rowsAt {k : ℕ} (hk : k < r.shards.length) {i : ℕ}
    (hi : i < dOff (r.shard k).spec.withInput + 4) :
    AirRowsOK ((zkShardAirs (r.shard k).spec.withInput).getD i default)
      (2 ^ (r.shard k).tdb i) (main k i) (pre k i) ((r.shard k).pubF i) := by
  have := h.rows k hk i (by rw [numInst_eq]; exact hi)
  rwa [air_eq] at this

/-! ## T_input -/

theorem ZkRowFacts.inputRows :
    InputRowsZk (2 ^ o.logHeight) (pre 0 0) (main 0 0) := by
  intro j hj
  have hr := h.rowsAt h.lay.1 (i := 0) (by omega)
  rw [h.w0, zkAirs_input, h.tdb_input] at hr
  exact input_rowEqsZk hr hj

theorem ZkRowFacts.inputCols : ∃ rI, InputCols (2 ^ o.logHeight) (pre 0 0) (main 0 0) rI :=
  inputCols_of (Nat.two_pow_pos _) h.inputRows

end

/-! ## ANCHOR -/

theorem small_ne_zero {v : ℕ} (h1 : 0 < v) (h2 : v < 4) : (v : Fp) ≠ 0 :=
  Soundness.V4.Analysis.natCast_ne_zero h1 (by unfold goldilocks; omega)

theorem one_ne' : (1 : Fp) ≠ 0 := by simpa using small_ne_zero (v := 1) (by omega) (by omega)
theorem two_ne' : (2 : Fp) ≠ 0 := by simpa using small_ne_zero (v := 2) (by omega) (by omega)
theorem three_ne' : (3 : Fp) ≠ 0 := by simpa using small_ne_zero (v := 3) (by omega) (by omega)

/-- **ANCHOR balance with four participants**: three consumers of multiplicity `1` (the row-0
ids `d, e, c`) and one provider of multiplicity `3` (`a = id_{r−1} + 1`) balance at every
tuple only if all three ids are `a`. -/
theorem anchor_eq {d e c a : Fp}
    (hx : ∀ x : Fp, (if d = x then (1 : Fp) else 0) + (if e = x then 1 else 0) +
      (if c = x then 1 else 0) + (if a = x then -3 else 0) = 0) :
    d = a ∧ e = a ∧ c = a := by
  have key : ∀ y : Fp, (d = y ∨ e = y ∨ c = y) →
      ((if d = y then (1 : Fp) else 0) + (if e = y then 1 else 0) +
      (if c = y then 1 else 0) ≠ 0) := by
    intro y hy
    split_ifs
    · rw [show (1 : Fp) + 1 + 1 = 3 by norm_num]; exact three_ne'
    · rw [show (1 : Fp) + 1 + 0 = 2 by norm_num]; exact two_ne'
    · rw [show (1 : Fp) + 0 + 1 = 2 by norm_num]; exact two_ne'
    · rw [show (1 : Fp) + 0 + 0 = 1 by norm_num]; exact one_ne'
    · rw [show (0 : Fp) + 1 + 1 = 2 by norm_num]; exact two_ne'
    · rw [show (0 : Fp) + 1 + 0 = 1 by norm_num]; exact one_ne'
    · rw [show (0 : Fp) + 0 + 1 = 1 by norm_num]; exact one_ne'
    · -- no consumer at `y`: only reached for `y` none of `d, e, c`
      exfalso
      rename_i h1 h2 h3
      rcases hy with hy | hy | hy
      · exact h1 hy
      · exact h2 hy
      · exact h3 hy
  have hit : ∀ y : Fp, (d = y ∨ e = y ∨ c = y) → a = y := by
    intro y hy
    by_contra hne
    have h := hx y
    rw [if_neg hne, add_zero] at h
    exact key y hy h
  exact ⟨(hit d (Or.inl rfl)).symm, (hit e (Or.inr (Or.inl rfl))).symm,
    (hit c (Or.inr (Or.inr rfl))).symm⟩

theorem sum_ite_single {n j0 : ℕ} (hj0 : j0 < n) (a y : ℕ → Fp) (c : Fp)
    (hy : ∀ j < n, y j = if j = j0 then c else 0) (x : Fp) :
    ∑ j ∈ Finset.range n, (if a j = x then y j else 0) = if a j0 = x then c else 0 := by
  rw [Finset.sum_eq_single_of_mem j0 (Finset.mem_range.mpr hj0) fun j hj hne => by
    rw [hy j (Finset.mem_range.mp hj), if_neg hne]; simp, hy j0 hj0, if_pos rfl]

section
variable {r : ZkShardedRun} {o : ZkOpening} {main pre : ℕ → ℕ → ℕ → ℕ → Fp}
  (h : ZkRowFacts r o main pre)
include h

/-- The net of `(b, t)` over all shards is `0`, shard by shard summed. -/
theorem ZkRowFacts.netSum (b : ℕ) (t : List Fp) :
    ∑ k ∈ Finset.range r.shards.length,
      netCount (shardOccsOf (r.shard k).rowShape (main k) (pre k)) b t = 0 := by
  rw [← netCount_jointOccsOf]; exact h.net b t

omit h in
/-- `is_first` of an anchored line table is the first-row indicator. -/
theorem isFirst_of_rows {n c : ℕ} {M : ℕ → ℕ → Fp} (hn : 0 < n)
    (h0 : (1 : Fp) * (M 0 c - 1) = 0) (hT : ∀ j, j + 1 < n → (1 : Fp) * M (j + 1) c = 0) :
    ∀ j < n, M j c = if j = 0 then 1 else 0 :=
  isFirst_eq (fun _ => by linear_combination h0) (fun j hj => by linear_combination hT j hj)

/-- **ANCHOR**: the row-0 ids of shard `0`'s three line tables are `id_{r−1} + 1`. -/
theorem ZkRowFacts.anchor_ids {rI : ℕ} (hC : InputCols (2 ^ o.logHeight) (pre 0 0) (main 0 0) rI) :
    main 0 1 0 0 = pre 0 0 (rI - 1) 0 + 1 ∧ main 0 2 0 0 = pre 0 0 (rI - 1) 0 + 1 ∧
      main 0 3 0 0 = pre 0 0 (rI - 1) 0 + 1 := by
  have hpos := h.lay.1
  have hw := h.w0
  -- the three anchored tables' `is_first` columns
  have hD := h.rowsAt hpos (i := 1) (by rw [hw]; decide)
  have hH := h.rowsAt hpos (i := 2) (by rw [hw]; decide)
  have hCf := h.rowsAt hpos (i := 3) (by rw [hw]; decide)
  rw [hw] at hD hH hCf
  rw [zA_t1] at hD; rw [zA_t2] at hH; rw [zA_t3] at hCf
  have fD := isFirst_of_rows (c := 7) (n := 2 ^ (r.shard 0).tdb 1) (Nat.two_pow_pos _) (by
      have := (derived_rowEqsZkA hD (Nat.two_pow_pos _)).fFirst; simpa using this)
    (fun j hj => by
      have := (derived_rowEqsZkA hD (show j < _ by omega)).tFirst
      rwa [(trans_ind hj).1, (trans_ind hj).2.1] at this)
  have fH := isFirst_of_rows (c := 11) (n := 2 ^ (r.shard 0).tdb 2) (Nat.two_pow_pos _) (by
      have := (hint_rowEqsZkA hH (Nat.two_pow_pos _)).fFirst; simpa using this)
    (fun j hj => by
      have := (hint_rowEqsZkA hH (show j < _ by omega)).tFirst
      rwa [(trans_ind hj).1, (trans_ind hj).2.1] at this)
  have fC := isFirst_of_rows (c := 8) (n := 2 ^ (r.shard 0).tdb 3) (Nat.two_pow_pos _) (by
      have := (conflict_rowEqsZkA hCf (Nat.two_pow_pos _)).fFirst; simpa using this)
    (fun j hj => by
      have := (conflict_rowEqsZkA hCf (show j < _ by omega)).tFirst
      rwa [(trans_ind hj).1, (trans_ind hj).2.1] at this)
  refine anchor_eq fun x => ?_
  have hs := h.netSum 0 [x]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hpos) fun k hk hk0 => by
    rw [shardZk_anchor _ _ _ _ rfl, h.wk (Finset.mem_range.mp hk) hk0]; rfl] at hs
  rw [shardZk_anchor _ _ _ _ rfl, hw, if_pos rfl] at hs
  simp only [ZkShard.rowShape] at hs
  rw [sum_ite_single (Nat.two_pow_pos _) _ _ 1 fD, sum_ite_single (Nat.two_pow_pos _) _ _ 1 fH,
    sum_ite_single (Nat.two_pow_pos _) _ _ 1 fC, h.tdb_input,
    sum_ite_single (j0 := rI - 1) (by have := hC.r_lt; omega) _ _ (-3) (fun j hj => by
      rw [hC.fin j hj]
      by_cases e : j = rI - 1
      · rw [if_pos (by have := hC.r_pos; omega), if_pos e]; ring
      · rw [if_neg (by have := hC.r_pos; omega), if_neg e]; ring)] at hs
  exact hs

end

/-! ## T_range is the ramp `0 … 2^20 − 1` -/

section
variable {r : ZkShardedRun} {o : ZkOpening} {main pre : ℕ → ℕ → ℕ → ℕ → Fp}
  (h : ZkRowFacts r o main pre)
include h

theorem ZkRowFacts.rngRows {k : ℕ} (hk : k < r.shards.length) :
    AirRowsOK ZkRangeAir.air (2 ^ 20) (main k (dOff (r.shard k).spec.withInput + 3))
      (pre k (dOff (r.shard k).spec.withInput + 3))
      ((r.shard k).pubF (dOff (r.shard k).spec.withInput + 3)) := by
  have hr := h.rowsAt hk (i := dOff (r.shard k).spec.withInput + 3) (by omega)
  rwa [zkAirs_rng, h.tdb_rng hk] at hr

/-- `val j = j` on every row of every shard's `T_range`. -/
theorem ZkRowFacts.rngVal {k : ℕ} (hk : k < r.shards.length) :
    ∀ j < 2 ^ 20, main k (dOff (r.shard k).spec.withInput + 3) j 0 = (j : Fp) := by
  have hr := h.rngRows hk
  intro j
  induction j with
  | zero =>
    intro hj
    have := (range_rowEqsZk hr hj).fVal
    simpa using this
  | succ j ih =>
    intro hj
    have := (range_rowEqsZk hr (show j < 2 ^ 20 by omega)).tVal
    rw [(trans_ind hj).1, (trans_ind hj).2.1, one_mul, ih (by omega)] at this
    push_cast; linear_combination this

/-! ## The cross-shard bound -/

theorem ZkRowFacts.crossBound :
    ∑ k ∈ Finset.range r.shards.length,
        (4 * 2 ^ (r.shard k).tdb (dOff (r.shard k).spec.withInput + 1) +
          4 * 2 ^ (r.shard k).tdb (dOff (r.shard k).spec.withInput + 2)) < goldilocks := by
  have hcb := h.checks.crossBound
  simp only [zkCrossBoundOK, decide_eq_true_eq] at hcb
  rw [zkCrossBound_sum, P_eq_gold] at hcb
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k hk => ?_) hcb
  show _ ≤ zkWeightedHeight (zkShardAirs (r.shard k).spec.withInput) (r.shard k).proof.degreeBits
  rw [zkWeightedHeight_shardAirs]
  have hdef : (default : ℕ) = 0 := rfl
  simp only [ZkShard.tdb, ZkShard.db, Array.getElem!_eq_getD, hdef]
  have := Nat.zero_le (2 ^ ((r.shard k).proof.degreeBits.getD 1 0 - 1))
  cases (r.shard k).spec.withInput <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ## The line tables' bits, whatever `id_start` -/

/-- The `id_start` the rows of shard `k` pin (row `0`'s id when anchored, the public one
otherwise). -/
def rowStart (main : ℕ → ℕ → ℕ → ℕ → Fp) (sh : ZkShard) (k i : ℕ) : Fp :=
  if sh.spec.withInput then main k i 0 0 else (sh.pubF i).getD 0 0

theorem ZkRowFacts.hintOK_at {k : ℕ} (hk : k < r.shards.length) :
    Soundness.V4.Private.HintOKp
      (hintTbl (2 ^ (r.shard k).tdb (dOff (r.shard k).spec.withInput + 1))
        (main k (dOff (r.shard k).spec.withInput + 1)))
      (rowStart main (r.shard k) k (dOff (r.shard k).spec.withInput + 1) - 1) := by
  have hr := h.rowsAt hk (i := dOff (r.shard k).spec.withInput + 1) (by omega)
  rw [zkAirs_hint] at hr
  refine hintOKp_zk hr (Nat.two_pow_pos _) ?_
  unfold rowStart; split_ifs <;> rfl

theorem ZkRowFacts.conflictOK_at {k : ℕ} (hk : k < r.shards.length) :
    Soundness.V4.Private.ConflictOKp
      (conflictTbl (2 ^ (r.shard k).tdb (dOff (r.shard k).spec.withInput + 2))
        (main k (dOff (r.shard k).spec.withInput + 2)))
      (rowStart main (r.shard k) k (dOff (r.shard k).spec.withInput + 2) - 1) := by
  have hr := h.rowsAt hk (i := dOff (r.shard k).spec.withInput + 2) (by omega)
  rw [zkAirs_conflict] at hr
  refine conflictOKp_zk hr (Nat.two_pow_pos _) ?_
  unfold rowStart; split_ifs <;> rfl

theorem ZkRowFacts.derivedOK_at {k : ℕ} (hk : k < r.shards.length) :
    Soundness.V4.Private.DerivedOKp
      (derivedTbl (2 ^ (r.shard k).tdb (dOff (r.shard k).spec.withInput))
        (main k (dOff (r.shard k).spec.withInput)))
      (rowStart main (r.shard k) k (dOff (r.shard k).spec.withInput) - 1) := by
  have hr := h.rowsAt hk (i := dOff (r.shard k).spec.withInput) (by omega)
  rw [zkAirs_derived] at hr
  refine derivedOKp_zk hr (Nat.two_pow_pos _) ?_
  unfold rowStart; split_ifs <;> rfl

end

/-! ## The model's buses balance -/

section
variable {r : ZkShardedRun} {o : ZkOpening} {main pre : ℕ → ℕ → ℕ → ℕ → Fp}
  (h : ZkRowFacts r o main pre)
include h

/-- The model's COPY/MEM/RANGE balance from the joint net, shard by shard. -/
theorem ZkRowFacts.balanced_of_net {T : Type} (provide consume : ℕ → T → F) (b : ℕ)
    (enc : T → List Fp)
    (hk : ∀ k < r.shards.length, ∀ t,
      netCount (shardOccsOf (r.shard k).rowShape (main k) (pre k)) b (enc t) =
        consume k t - provide k t) :
    Soundness.V4.Model.BusBalanced r.shards.length provide consume := by
  intro t
  have hs := h.netSum b (enc t)
  rw [Finset.sum_congr rfl fun k hk' => hk k (Finset.mem_range.mp hk') t,
    Finset.sum_sub_distrib, sub_eq_zero] at hs
  exact hs.symm

theorem ZkRowFacts.copyBalanced (n : ℕ) :
    Soundness.V4.Model.BusBalanced r.shards.length
      (fun k => ((traceOfZk r main pre n).seg k).copyProvide)
      (fun k => ((traceOfZk r main pre n).seg k).copyConsume) :=
  h.balanced_of_net _ _ 1 enc4 fun k _ t => shardZk_copy _ _ _ _ rfl _ _ t

/-- **MEM balances in the model**, with the four-element tuples. -/
theorem ZkRowFacts.memBalanced (n : ℕ) :
    Soundness.V4.Model.BusBalanced r.shards.length
      (fun k => memProvideP ((traceOfZk r main pre n).seg k))
      (fun k => memConsumeP ((traceOfZk r main pre n).seg k)) :=
  h.balanced_of_net _ _ 2 enc4 fun k _ t =>
    shardZk_mem _ _ _ _ rfl _ _ (by
      show ((r.shard k).pubF (dOff (r.shard k).spec.withInput)).getD 1 0 = _
      rw [zkPubF_derived]; rfl) t

/-- **RANGE balances in the model**: its participants are exactly the model's (hint and
conflict consumers, `T_range`'s `val × mult`). -/
theorem ZkRowFacts.rngBalanced (n : ℕ) :
    Soundness.V4.Model.BusBalanced r.shards.length
      (fun k => ((traceOfZk r main pre n).seg k).rngProvide)
      (fun k => ((traceOfZk r main pre n).seg k).rngConsume) :=
  h.balanced_of_net _ _ 3 (fun t => [t]) fun k _ t => shardZk_rng _ _ _ _ rfl _ _ t

end

/-! ## The decoded literals -/

/-- **`2 · maxVar < p`** from literals of magnitude below `p / 2`. -/
theorem maxVar_double_lt (cnf : Cnf)
    (h : ∀ c ∈ cnf.clauses, ∀ l ∈ c, l ≠ 0 ∧ 2 * l.natAbs < goldilocks) :
    2 * maxVar cnf < goldilocks := by
  have hg := gold_eq_num
  have : maxVar cnf < goldilocks / 2 + 1 := by
    rw [Bridge.maxVar_eq]
    exact Bridge.outer_lt _ _ _ (by omega) fun c hc x hx => by
      have := (h c (Array.mem_toList_iff.mp hc) x hx).2; omega
  omega

/-- Core's variable bounds for `cnfOf cnf`, from nonzero literals (`Bridge.cnf_vars` without
the `2^31` bound of `litOK`). -/
theorem cnf_vars_of_ne (cnf : Cnf) (h : ∀ c ∈ cnf.clauses, ∀ l ∈ c, l ≠ 0) :
    ∀ C ∈ (cnfOf cnf).clauses, ∀ l ∈ C, 1 ≤ l.1 ∧ l.1 ≤ maxVar cnf := by
  intro C hC l hl
  simp only [cnfOf, Array.mem_map] at hC
  obtain ⟨c, hc, rfl⟩ := hC
  rw [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals] at hl
  simp only [List.mem_map, Array.mem_toList_iff] at hl
  obtain ⟨x, hx, rfl⟩ := hl
  exact ⟨Int.natAbs_pos.mpr (h c hc x hx), Bridge.var_le_maxVar cnf hc hx⟩


/-! ## The layout -/

/-- A segment's `step` (the tallest of its line tables) is the verifier's `zkStep`. -/
theorem step_segOfZk (w : Bool) (sh : ZkShard) (main pre : ℕ → ℕ → ℕ → Fp) (st : ℕ)
    (fin : Bool) :
    Soundness.V4.Private.step (segOfZk w sh.tdb main pre st fin) = zkStep w sh.proof.degreeBits := by
  have hdef : (default : ℕ) = 0 := rfl
  cases w <;>
    simp [Soundness.V4.Private.step, segOfZk, zkStep, ZkShard.tdb, ZkShard.db,
      Array.getElem!_eq_getD, hdef, dOff]

theorem ZkShardedRun.base_succ (r : ZkShardedRun) (k : ℕ) :
    r.base (k + 1) = r.base k + zkStep (k == 0) (r.shard k).proof.degreeBits := by
  unfold ZkShardedRun.base; rw [Finset.sum_range_succ]; omega

/-! ## The two theorems -/

section
variable {r : ZkShardedRun} {o : ZkOpening} {main pre : ℕ → ℕ → ℕ → ℕ → Fp}
  (h : ZkRowFacts r o main pre)
include h

theorem ZkRowFacts.logHeight_le : o.logHeight ≤ 30 := by
  have := h.tdb_le h.lay.1 (i := 0) (by omega); rwa [h.tdb_input] at this

theorem ZkRowFacts.cells :
    ∀ j < 2 ^ o.logHeight, ∀ c < 7, pre 0 0 j c = (o.cell (2 * j) c).toF :=
  h.skeleton

/-- The skeleton is canonical: `decodeSkeleton` returns a formula. -/
theorem decodeSkeleton_some_ofZk : ∃ cnf, decodeSkeleton o = some cnf := by
  obtain ⟨rI, hC⟩ := h.inputCols
  exact ⟨_, decodeSkeleton_eq o hC h.logHeight_le h.cells⟩

/-- **The AIR half of the ZK soundness proof**: the trace the ZK run determines is a
`ValidPrivTrace` of the private-boundary model for the decoded formula. -/
theorem validPrivTrace_ofZk {cnf : Cnf} (hdec : decodeSkeleton o = some cnf) :
    ValidPrivTrace (maxVar cnf) cnf.clauses.size (formulaOf cnf)
      (traceOfZk r main pre cnf.clauses.size) := by
  obtain ⟨rI, hC⟩ := h.inputCols
  have hlh := h.logHeight_le
  have hdec' := decodeSkeleton_eq o hC hlh h.cells
  rw [hdec, Option.some.injEq] at hdec'
  subst hdec'
  obtain ⟨henc, hfit, hsize, hlits⟩ := decoded_encodes o hC hlh h.cells
  obtain ⟨n, hn⟩ : ∃ n, (decodedCnf o rI).clauses.size = n := ⟨_, rfl⟩
  rw [hn]
  rw [hn] at hsize
  obtain ⟨hpos, hlay, htop⟩ := h.lay
  have hN : 2 ^ o.logHeight ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hlh
  have hrN := hC.r_lt
  -- the clause count is below T_input's height (T_input ends in a padding row)
  have hnlt0 : n + 1 ≤ 2 ^ o.logHeight := by
    have := (ramp_le hC hN (rI - 1) (by have := hC.r_pos; omega)).1
    have := hC.r_pos
    omega
  have hnlt : n + 1 ≤ 2 ^ r.fcom.logHeight := h.logHeight ▸ hnlt0
  have hnle : n < 2 ^ 30 := by omega
  -- ANCHOR: the anchored tables start at `n + 1`
  have hA : pre 0 0 (rI - 1) 0 + 1 = ((n + 1 : ℕ) : Fp) := by
    rw [hsize, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  obtain ⟨aD, aH, aC⟩ := h.anchor_ids hC
  rw [hA] at aD aH aC
  have hw0 := h.w0
  -- the publics each table's rows pin
  have hst : ∀ k < r.shards.length, ∀ i, i < 3 →
      rowStart main (r.shard k) k (dOff (r.shard k).spec.withInput + i) = (stZk r n k : Fp) := by
    intro k hk i hi
    by_cases hk0 : k = 0
    · subst hk0
      simp only [rowStart, hw0, ↓reduceIte, stZk, dOff]
      interval_cases i
      · exact aD
      · exact aH
      · exact aC
    · have hwk := h.wk hk hk0
      simp only [rowStart, hwk, Bool.false_eq_true, ↓reduceIte, stZk, hk0]
      interval_cases i
      · rw [show dOff false + 0 = dOff false from rfl, ← hwk, zkPubF_derived]; rfl
      · rw [← hwk, zkPubF_hint]; rfl
      · rw [← hwk, zkPubF_conflict]; rfl
  -- the layout: every shard's range ends at or below the next base, minus one
  have hstep : ∀ k < r.shards.length,
      Soundness.V4.Private.step ((traceOfZk r main pre n).seg k) =
        zkStep (k == 0) (r.shard k).proof.degreeBits := by
    intro k hk
    show Soundness.V4.Private.step (segOfZk _ _ _ _ _ _) = _
    rw [step_segOfZk]
    congr 1
    have := (hlay k hk).2.2
    cases hw : (r.shard k).spec.withInput <;> cases hk0 : (k == 0) <;> simp_all
  have hbase1 : 1 ≤ r.base 0 := by
    unfold ZkShardedRun.base; have := Nat.one_le_two_pow (n := r.fcom.logHeight); omega
  have hbase_mono : ∀ k, r.base 0 ≤ r.base k := fun k => by
    unfold ZkShardedRun.base; simp
  have hend : ∀ k < r.shards.length,
      (traceOfZk r main pre n).starts k + Soundness.V4.Private.step ((traceOfZk r main pre n).seg k) ≤
        r.base (k + 1) - 1 := by
    intro k hk
    rw [hstep k hk, ZkShardedRun.base_succ]
    show (if k = 0 then n else r.base k - 1) + _ ≤ _
    have := hbase_mono k
    split_ifs with hk0
    · subst hk0
      unfold ZkShardedRun.base
      simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
      omega
    · omega
  refine
    { clauseCount := (Bridge.formulaOf_length _).trans hn
      numSegs_pos := hpos
      starts_zero := by simp [traceOfZk]
      starts_step := fun k (hk : k + 1 < r.shards.length) => by
        have := hend k (by omega)
        show _ ≤ (if k + 1 = 0 then n else r.base (k + 1) - 1)
        rw [if_neg (by omega)]
        exact this
      idSpace := by
        have := hend (r.shards.length - 1) (by omega)
        rw [show r.shards.length - 1 + 1 = r.shards.length by omega] at this
        show (traceOfZk r main pre n).starts (r.shards.length - 1) +
          Soundness.V4.Private.step ((traceOfZk r main pre n).seg (r.shards.length - 1)) ≤ 2 ^ 40
        unfold zkIdSpaceBits at htop
        omega
      pub_idStart := fun k (hk : k < r.shards.length) => by
        show ((stZk r n k : ℕ) : F) - 1 = ((if k = 0 then n else r.base k - 1 : ℕ) : F)
        unfold stZk
        split_ifs with hk0
        · push_cast; ring
        · have := (hlay k hk).1
          rw [if_neg hk0] at this
          rw [this, natCast_sub_one (by have := hbase_mono k; omega)]
      pub_isFinal := fun k (hk : k < r.shards.length) => by
        show (if (r.shard k).spec.isFinal then (1 : F) else 0) =
          if k + 1 = r.shards.length then 1 else 0
        have := (hlay k hk).2.1
        by_cases hf : (r.shard k).spec.isFinal = true
        · rw [ite_eq_left hf, ite_eq_left (this.mp hf)]
        · rw [ite_eq_right hf, ite_eq_right (fun h => hf (this.mpr h))]
      inputPlacement := fun k (hk : k < r.shards.length) => by
        show (segOfZk _ _ _ _ _ _).input.isSome ↔ k = 0
        rw [← (hlay k hk).2.2]
        unfold segOfZk
        cases (r.shard k).spec.withInput <;> simp
      varBound := maxVar_double_lt _ hlits
      formulaBound := ?_
      heightBound := fun k (hk : k < r.shards.length) => by
        have t1 := h.tdb_le hk (i := dOff (r.shard k).spec.withInput) (by omega)
        have t2 := h.tdb_le hk (i := dOff (r.shard k).spec.withInput + 1) (by omega)
        have t3 := h.tdb_le hk (i := dOff (r.shard k).spec.withInput + 2) (by omega)
        refine ⟨⟨Nat.one_le_two_pow, pow_le_32' (by omega)⟩, ⟨Nat.one_le_two_pow,
          pow_le_32' (by omega)⟩, ⟨Nat.one_le_two_pow, pow_le_32' (by omega)⟩⟩
      encodes := fun k (hk : k < r.shards.length) T hT => by
        change (segOfZk _ _ _ _ _ _).input = some T at hT
        unfold segOfZk at hT
        by_cases hw : (r.shard k).spec.withInput = true
        · have hk0 : k = 0 := ((hlay k hk).2.2).mp hw
          subst hk0
          rw [ite_eq_left hw, Option.some.injEq] at hT
          subst hT
          rw [h.tdb_input]
          exact encodes_of henc hfit
        · rw [ite_eq_right hw] at hT; exact absurd hT (by simp)
      rngRange := fun k (hk : k < r.shards.length) => by
        refine ⟨?_, fun i hi => ?_⟩
        · show 2 ^ (r.shard k).tdb (dOff _ + 3) = 2 ^ 20
          rw [h.tdb_rng hk]
        · exact h.rngVal hk i hi
      derivedOK := fun k (hk : k < r.shards.length) => by
        have := h.derivedOK_at hk
        rw [show dOff (r.shard k).spec.withInput = dOff (r.shard k).spec.withInput + 0 from rfl,
          hst k hk 0 (by omega)] at this
        exact this
      hintOK := fun k (hk : k < r.shards.length) => by
        have := h.hintOK_at hk
        rw [hst k hk 1 (by omega)] at this
        exact this
      conflictOK := fun k (hk : k < r.shards.length) => by
        have := h.conflictOK_at hk
        rw [hst k hk 2 (by omega)] at this
        exact this
      multBound := h.crossBound
      copyBalanced := h.copyBalanced n
      memBalanced := h.memBalanced n
      rngBalanced := h.rngBalanced n }
  intro C hC'
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hC'
  have hc' : c < (decodedCnf o rI).clauses.size := by rwa [Bridge.formulaOf_length] at hc
  have hl : (formulaOf (decodedCnf o rI))[c].length =
      (Bridge.clauseAt (decodedCnf o rI) c).size := by
    rw [← Option.getD_some (a := (formulaOf _)[c]) (b := []), ← List.getElem?_eq_getElem hc,
      ← Bridge.getD_eq, Bridge.formulaOf_getD, List.length_map, Array.length_toList]
  have := Bridge.size_le_off (decodedCnf o rI) hc'
  have hgg := Soundness.V4.Analysis.goldilocks_gt
  omega

/-- **The AIR half, concluded**: every formula the opening decodes to is unsatisfiable, as a
core `Std.Sat.CNF` (through `Soundness.V4.Private.main_theorem_private`). -/
theorem cnf_unsat_of_zkRowFacts {cnf : Cnf} (hdec : decodeSkeleton o = some cnf) :
    Std.Sat.CNF.Unsat (cnfOf cnf) := by
  have hu := Soundness.V4.Private.main_theorem_private (validPrivTrace_ofZk h hdec)
  rw [Bridge.formulaOf_eq] at hu
  obtain ⟨rI, hC⟩ := h.inputCols
  have hdec' := decodeSkeleton_eq o hC h.logHeight_le h.cells
  rw [hdec, Option.some.injEq] at hdec'
  subst hdec'
  obtain ⟨-, -, -, hlits⟩ := decoded_encodes o hC h.logHeight_le h.cells
  exact (Soundness.Model.unsat_iff_cnf_unsat _ _ (maxVar_double_lt _ hlits)
    (cnf_vars_of_ne _ fun c hc l hl => (hlits c hc l hl).1)).mp hu

end

end Verifier.V4.Zk
