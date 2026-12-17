import Verifier.V4.Proof.Zk.BridgeAirsZk
import Verifier.V4.Proof.BridgeInput


set_option autoImplicit false

/-!
# The committed T_input skeleton is canonical, decodes, and encodes the decoded formula

T_input is prover data in ZK: its 7 skeleton columns `id, pos, lit,
is_last, is_real, inv, is_final` are the preprocessed cells of shard `0`'s instance `0`.  On
rows satisfying I1'–I8' (`InputRowZk`, every row of a table of height `N`):

1. **the column facts** (`InputCols`): `is_real` is a prefix `0..r` with `1 ≤ r < N`; the
   ramps `id' = id + is_last`, `pos' = is_last ? 1 : pos + 1` inside it, from `id = pos = 1`;
   `is_last = 1` on row `r − 1`; `is_final = [j + 1 = r]`; the pad rows all zero; I8'
   (`lit · inv = is_real`, so a real row's `lit` is a nonzero field element with inverse `inv`);
2. **`decodeSkeleton` returns `some cnf`** for the opening whose committed even rows carry these
   cells (`decodeSkeleton_eq`), with `cnf.clauses = skelClauses real` — the rows alone force
   canonicity, no bus fact is needed;
3. the decoded clause list re-encodes to exactly the first four columns (`rowsOfArr_skelClauses`,
   a fold invariant over `skelClauses`, with `litF (skelLit row) = lit`: `litF_skelLit`), so
   `inputTableV4F cnf` is the skeleton and v4's `encodes_of` gives
   **`EncodesFormula (inputTbl N use skel) (formulaOf cnf)`**; the clause count is `id_{r−1}`,
   and every literal `l` is nonzero with `2 |l| < p` (`skelLit_ok`).
-/

namespace Verifier.V4.Zk

open Verifier Verifier.V4
open Soundness.Model (F goldilocks)

/-! ## Generic column lemmas -/

theorem bool01 {x : Fp} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := Verifier.Bridge.bool_of h

/-- A boolean column that is `1` at row `0`, never steps `0 → 1`, and is `0` at row `N − 1`
is the indicator of a prefix `0..r` with `1 ≤ r < N`. -/
theorem prefix_of_column {N : ℕ} {x : ℕ → Fp} (hN : 0 < N)
    (hb : ∀ j < N, x j * (x j - 1) = 0) (h0 : x 0 = 1)
    (hmono : ∀ j, j + 1 < N → (1 - x j) * x (j + 1) = 0) (hlast : x (N - 1) = 0) :
    ∃ r, 1 ≤ r ∧ r < N ∧ ∀ j < N, x j = if j < r then 1 else 0 := by
  classical
  have hex : ∃ j, j < N ∧ x j = 0 := ⟨N - 1, by omega, hlast⟩
  let r := Nat.find hex
  have hr : r < N ∧ x r = 0 := Nat.find_spec hex
  have hlt : ∀ j < r, x j = 1 := by
    intro j hj
    have hn : ¬ (j < N ∧ x j = 0) := Nat.find_min hex hj
    rcases bool01 (hb j (by omega)) with h | h
    · exact absurd ⟨by omega, h⟩ hn
    · exact h
  have hr0 : r ≠ 0 := by
    intro h
    have : x 0 = 0 := h ▸ hr.2
    rw [h0] at this; exact one_ne_zero this
  have hge : ∀ k, r + k < N → x (r + k) = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hr.2
    | succ k ih =>
      intro hk
      have := hmono (r + k) (by omega)
      rw [ih (by omega), sub_zero, one_mul] at this
      rw [← add_assoc]; exact this
  refine ⟨r, by omega, hr.1, fun j hj => ?_⟩
  split_ifs with h
  · exact hlt j h
  · have := hge (j - r) (by omega)
    rwa [show r + (j - r) = j by omega] at this

/-- A transition row, from the cyclic form. -/
theorem trans_ind {N j : ℕ} (hj : j + 1 < N) :
    (j + 1) % N = j + 1 ∧ (if j + 1 = N then (0 : Fp) else 1) = 1 ∧
      (if j + 1 = N then (1 : Fp) else 0) = 0 := by
  refine ⟨Nat.mod_eq_of_lt hj, ?_, ?_⟩ <;> simp [show j + 1 ≠ N by omega]

/-! ## T_input's columns -/

/-- I1'–I8' on every row of a table of height `N`: `s` the skeleton cells, `u` the main
cells. -/
def InputRowsZk (N : ℕ) (s u : ℕ → ℕ → Fp) : Prop :=
  ∀ j < N, InputRowZk (s j) (s ((j + 1) % N)) (u j) (if j = 0 then 1 else 0)
    (if j + 1 = N then 0 else 1) (if j + 1 = N then 1 else 0)

/-- What I1'–I8' say about T_input's columns, with `r` the number of real rows. -/
structure InputCols (N : ℕ) (s u : ℕ → ℕ → Fp) (r : ℕ) : Prop where
  r_pos : 1 ≤ r
  r_lt : r < N
  real : ∀ j < N, s j 4 = if j < r then 1 else 0
  fin : ∀ j < N, s j 6 = if j + 1 = r then 1 else 0
  id0 : s 0 0 = 1
  pos0 : s 0 1 = 1
  boolL : ∀ j < N, s j 3 = 0 ∨ s j 3 = 1
  stepId : ∀ j, j + 1 < r → s (j + 1) 0 = s j 0 + s j 3
  stepPos : ∀ j, j + 1 < r → s (j + 1) 1 = if s j 3 = 1 then 1 else s j 1 + 1
  lastL : s (r - 1) 3 = 1
  i8 : ∀ j < N, s j 2 * s j 5 - s j 4 = 0
  pad : ∀ j, r ≤ j → j < N → s j 0 = 0 ∧ s j 1 = 0 ∧ s j 2 = 0 ∧ s j 3 = 0 ∧ s j 5 = 0 ∧
    s j 6 = 0 ∧ u j 0 = 0

theorem inputCols_of {N : ℕ} {s u : ℕ → ℕ → Fp} (hN : 0 < N) (h : InputRowsZk N s u) :
    ∃ r, InputCols N s u r := by
  have hT : ∀ j, j + 1 < N → InputRowZk (s j) (s (j + 1)) (u j) (if j = 0 then 1 else 0) 1 0 := by
    intro j hj
    have R := h j (by omega)
    obtain ⟨e1, e2, e3⟩ := trans_ind (N := N) hj
    rw [e1, e2, e3] at R; exact R
  have R0 := h 0 hN
  have RL := h (N - 1) (by omega)
  have f4 : s 0 4 - 1 = 0 := by simpa using R0.fReal
  have f0 : s 0 0 - 1 = 0 := by simpa using R0.fId
  have f1 : s 0 1 - 1 = 0 := by simpa using R0.fPos
  have l4 : s (N - 1) 4 = 0 := by
    have := RL.lReal; simp only [show N - 1 + 1 = N by omega, ↓reduceIte, one_mul] at this
    exact this
  obtain ⟨r, hr1, hrN, hreal⟩ := prefix_of_column hN (fun j hj => (h j hj).bR)
    (sub_eq_zero.mp f4) (fun j hj => by simpa using (hT j hj).tReal) l4
  have hpadR : ∀ j, r ≤ j → j < N → s j 4 = 0 := fun j h1 h2 => by
    rw [hreal j h2, if_neg (by omega)]
  have hrealR : ∀ j, j < r → s j 4 = 1 := fun j h1 => by
    rw [hreal j (by omega), if_pos h1]
  have gate : ∀ {j : ℕ} {x : Fp}, r ≤ j → j < N → (1 - s j 4) * x = 0 → x = 0 :=
    fun h1 h2 hx => by rwa [hpadR _ h1 h2, sub_zero, one_mul] at hx
  refine ⟨r, ⟨hr1, hrN, hreal, fun j hj => ?_, sub_eq_zero.mp f0, sub_eq_zero.mp f1,
    fun j hj => bool01 (h j hj).bL, fun j hj => ?_,
    fun j hj => ?_, ?_, fun j hj => (h j hj).i8, fun j h1 h2 => ?_⟩⟩
  · -- is_final
    by_cases hj1 : j + 1 < N
    · have := (hT j hj1).t7
      rw [one_mul, hreal j hj, hreal (j + 1) hj1] at this
      have e := sub_eq_zero.mp this
      rw [e]
      by_cases a : j < r <;> by_cases b : j + 1 < r <;> simp [a, b] <;> omega
    · have hj' : r ≤ j := by omega
      rw [gate hj' hj (h j hj).pFin, if_neg (by omega)]
  · have := (hT j (by omega)).tId
    rw [one_mul, hrealR (j + 1) hj, one_mul] at this
    linear_combination this
  · have R := hT j (by omega)
    have tP := R.tPos; have tR := R.tPosR
    rw [one_mul, hrealR (j + 1) hj] at tP tR
    rcases bool01 (h j (by omega)).bL with hl | hl
    · rw [hl] at tP; rw [if_neg (by rw [hl]; exact zero_ne_one)]
      linear_combination tP
    · rw [hl] at tR; rw [if_pos hl]; linear_combination tR
  · have := (hT (r - 1) (by omega)).t6
    rw [one_mul, hrealR (r - 1) (by omega), show r - 1 + 1 = r by omega,
      hpadR r le_rfl hrN, sub_zero, one_mul] at this
    exact (sub_eq_zero.mp this).symm
  · have R := h j h2
    exact ⟨gate h1 h2 R.pId, gate h1 h2 R.pPos, gate h1 h2 R.pLit, gate h1 h2 R.pLast,
      gate h1 h2 R.pInv, gate h1 h2 R.pFin, gate h1 h2 R.pUse⟩

/-! ## The decoded clause list re-encodes to the skeleton's first four columns -/

/-- The rows `inputRowsV4F` lays out for clause `i` (0-based). -/
def clauseRows (i : ℕ) (c : Array Int) : List (List Fp) :=
  (List.range c.size).map fun j =>
    [((1 + i : ℕ) : Fp), ((j + 1 : ℕ) : Fp), litF (c.getD j 0), if j + 1 = c.size then 1 else 0]

/-- The v4 skeleton rows of a clause list. -/
def rowsOfArr (cs : Array (Array Int)) : List (List Fp) :=
  (List.range cs.size).flatMap fun i => clauseRows i (cs.getD i #[])

theorem inputRowsV4F_eq_rowsOfArr (cnf : Cnf) : inputRowsV4F cnf = rowsOfArr cnf.clauses := rfl

/-- The rows of an unfinished clause `cur` numbered `k`: `is_last = 0` throughout. -/
def partialRows (k : ℕ) (cur : Array Int) : List (List Fp) :=
  (List.range cur.size).map fun j => [((1 + k : ℕ) : Fp), ((j + 1 : ℕ) : Fp), litF (cur.getD j 0), 0]

theorem getD_push_lt {α : Type} {cs : Array α} {c d : α} {i : ℕ} (h : i < cs.size) :
    (cs.push c).getD i d = cs.getD i d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, h, Nat.ne_of_lt h]

theorem getD_push_size {α : Type} (cs : Array α) (c d : α) : (cs.push c).getD cs.size d = c := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push]

theorem flatMap_range_congr {α : Type} {n : ℕ} {f g : ℕ → List α} (h : ∀ i < n, f i = g i) :
    (List.range n).flatMap f = (List.range n).flatMap g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      ih (fun i hi => h i (by omega))]
    simp only [List.flatMap_cons, List.flatMap_nil, h n (by omega)]

theorem rowsOfArr_push (cs : Array (Array Int)) (c : Array Int) :
    rowsOfArr (cs.push c) = rowsOfArr cs ++ clauseRows cs.size c := by
  unfold rowsOfArr
  rw [Array.size_push, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, getD_push_size]
  congr 1
  exact flatMap_range_congr fun i hi => by rw [getD_push_lt hi]

theorem clauseRows_push (k : ℕ) (cur : Array Int) (l : Int) :
    clauseRows k (cur.push l) =
      partialRows k cur ++ [[((1 + k : ℕ) : Fp), ((cur.size + 1 : ℕ) : Fp), litF l, 1]] := by
  unfold clauseRows partialRows
  rw [Array.size_push, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    getD_push_size, if_pos rfl]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  rw [getD_push_lt hj', if_neg (by omega)]

theorem partialRows_push (k : ℕ) (cur : Array Int) (l : Int) :
    partialRows k (cur.push l) =
      partialRows k cur ++ [[((1 + k : ℕ) : Fp), ((cur.size + 1 : ℕ) : Fp), litF l, 0]] := by
  unfold partialRows
  rw [Array.size_push, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    getD_push_size]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [getD_push_lt (List.mem_range.mp hj)]

/-- One step of `skelClauses`'s fold. -/
def skelStep (acc : Array (Array Int) × Array Int) (row : Array Nat) :
    Array (Array Int) × Array Int :=
  let cur := acc.2.push (skelLit row)
  if row.getD 3 0 == 1 then (acc.1.push cur, #[]) else (acc.1, cur)

theorem skelClauses_eq (real : List (Array Nat)) :
    skelClauses real = (real.foldl skelStep (#[], #[])).1 := rfl

/-- The first four skeleton columns of a decoded row, in `Fp`. -/
def proj (x : Array Nat) : List Fp :=
  [((x.getD 0 0 : ℕ) : Fp), ((x.getD 1 0 : ℕ) : Fp), litF (skelLit x), ((x.getD 3 0 : ℕ) : Fp)]

/-- The ramp between consecutive rows (`skelStepOK` as a proposition). -/
def StepsOK : List (Array Nat) → Prop
  | x :: y :: rest =>
    (y.getD 0 0 = x.getD 0 0 + x.getD 3 0 ∧
      y.getD 1 0 = (if x.getD 3 0 = 1 then 1 else x.getD 1 0 + 1)) ∧ StepsOK (y :: rest)
  | _ => True

/-- **The fold invariant of `skelClauses`**: on rows with boolean `is_last`, the ramp, the
first row continuing the state (`id = #done + 1`, `pos = #cur + 1`) and the last row closing a
clause, the folded clause list lays out exactly the rows' first four columns, and its length is
the last row's id. -/
theorem fold_rows : ∀ (rest : List (Array Nat)) (x : Array Nat) (done : Array (Array Int))
    (cur : Array Int),
    (∀ y ∈ x :: rest, y.getD 3 0 = 0 ∨ y.getD 3 0 = 1) →
    x.getD 0 0 = done.size + 1 → x.getD 1 0 = cur.size + 1 →
    StepsOK (x :: rest) → ((x :: rest).getLast (List.cons_ne_nil _ _)).getD 3 0 = 1 →
    rowsOfArr ((x :: rest).foldl skelStep (done, cur)).1 =
        rowsOfArr done ++ partialRows done.size cur ++ (x :: rest).map proj ∧
      ((x :: rest).foldl skelStep (done, cur)).1.size =
        ((x :: rest).getLast (List.cons_ne_nil _ _)).getD 0 0
  | [], x, done, cur, _, hid, hpos, _, hlast => by
    simp only [List.getLast_singleton] at hlast
    simp only [List.foldl_cons, List.foldl_nil, skelStep, hlast, beq_self_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, List.getLast_singleton, Array.size_push]
    refine ⟨?_, hid.symm⟩
    rw [rowsOfArr_push, clauseRows_push, List.append_assoc,
      show 1 + done.size = done.size + 1 from Nat.add_comm _ _]
    simp [proj, hid, hpos, hlast]
  | y :: rest, x, done, cur, hb, hid, hpos, hst, hlast => by
    obtain ⟨⟨hy0, hy1⟩, hst'⟩ := hst
    have hb' : ∀ z ∈ y :: rest, z.getD 3 0 = 0 ∨ z.getD 3 0 = 1 :=
      fun z hz => hb z (List.mem_cons_of_mem _ hz)
    have hlast' : ((y :: rest).getLast (List.cons_ne_nil _ _)).getD 3 0 = 1 := by
      rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hlast
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    rcases hb x (List.mem_cons_self) with hL | hL
    · -- `x` continues the current clause
      have hstep : skelStep (done, cur) x = (done, cur.push (skelLit x)) := by
        unfold skelStep; rw [hL]; rfl
      rw [List.foldl_cons, hstep]
      obtain ⟨h1, h2⟩ := fold_rows rest y done (cur.push (skelLit x)) hb'
        (by rw [hy0, hid, hL]) (by rw [hy1, if_neg (by omega), hpos, Array.size_push])
        hst' hlast'
      refine ⟨?_, h2⟩
      rw [h1, partialRows_push]
      simp [proj, hid, hpos, hL, Nat.add_comm 1 done.size]
    · -- `x` closes it
      have hstep : skelStep (done, cur) x = (done.push (cur.push (skelLit x)), #[]) := by
        unfold skelStep; rw [hL]; rfl
      rw [List.foldl_cons, hstep]
      obtain ⟨h1, h2⟩ := fold_rows rest y (done.push (cur.push (skelLit x))) #[] hb'
        (by rw [hy0, hid, hL, Array.size_push]) (by rw [hy1, if_pos hL]; rfl) hst' hlast'
      refine ⟨?_, h2⟩
      rw [h1, rowsOfArr_push, clauseRows_push]
      simp [partialRows, proj, hid, hpos, hL, Nat.add_comm 1 done.size]

/-- Every literal of the folded clause list is `skelLit` of some row. -/
theorem fold_lits (P : Int → Prop) : ∀ (xs : List (Array Nat)) (done : Array (Array Int))
    (cur : Array Int), (∀ x ∈ xs, P (skelLit x)) → (∀ c ∈ done, ∀ l ∈ c, P l) →
    (∀ l ∈ cur, P l) → ∀ c ∈ (xs.foldl skelStep (done, cur)).1, ∀ l ∈ c, P l
  | [], done, _, _, hd, _ => by simpa using hd
  | x :: xs, done, cur, hx, hd, hc => by
    rw [List.foldl_cons]
    have hc' : ∀ l ∈ cur.push (skelLit x), P l := by
      intro l hl
      rcases Array.mem_push.mp hl with hl | hl
      · exact hc l hl
      · rw [hl]; exact hx x List.mem_cons_self
    have hx' : ∀ y ∈ xs, P (skelLit y) := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    by_cases hL : x.getD 3 0 = 1
    · have hstep : skelStep (done, cur) x = (done.push (cur.push (skelLit x)), #[]) := by
        unfold skelStep; rw [hL]; rfl
      rw [hstep]
      refine fold_lits P xs _ _ hx' (fun c hc'' l hl => ?_) (by simp)
      rcases Array.mem_push.mp hc'' with h | h
      · exact hd c h l hl
      · rw [h] at hl; exact hc' l hl
    · have hstep : skelStep (done, cur) x = (done, cur.push (skelLit x)) := by
        unfold skelStep; rw [if_neg (by rw [beq_iff_eq]; exact hL)]
      rw [hstep]
      exact fold_lits P xs _ _ hx' hd hc'

theorem stepsOK_of_getElem : ∀ (xs : List (Array Nat)),
    (∀ i (h : i + 1 < xs.length),
      xs[i + 1].getD 0 0 = xs[i].getD 0 0 + xs[i].getD 3 0 ∧
      xs[i + 1].getD 1 0 = (if xs[i].getD 3 0 = 1 then 1 else xs[i].getD 1 0 + 1)) →
    StepsOK xs
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: rest, h => by
    refine ⟨h 0 (by simp), stepsOK_of_getElem (y :: rest) fun i hi => ?_⟩
    exact h (i + 1) (by simp at hi ⊢; omega)

/-! ## The skeleton in `ℕ` -/

theorem val01 {x : Fp} (h : x = 0 ∨ x = 1) : (x = 0 ∧ x.val = 0) ∨ (x = 1 ∧ x.val = 1) := by
  rcases h with h | h
  · exact Or.inl ⟨h, by rw [h, ZMod.val_zero]⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [h]; exact ZMod.val_one _

theorem P_eq_gold : P = goldilocks := Verifier.P_eq_goldilocks

section
variable {N r : ℕ} {s u : ℕ → ℕ → Fp}

/-- The ramps in `ℕ`: ids and positions stay below the row index. -/
theorem ramp_le (hC : InputCols N s u r) (hN : N ≤ 2 ^ 30) :
    ∀ j < r, (s j 0).val ≤ j + 1 ∧ (s j 1).val ≤ j + 1 := by
  intro j
  induction j with
  | zero => intro _; rw [hC.id0, hC.pos0, ZMod.val_one]; omega
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1⟩ := ih (by omega)
    have hL : (s j 3).val ≤ 1 := by
      rcases val01 (hC.boolL j (by have := hC.r_lt; omega)) with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    refine ⟨?_, ?_⟩
    · rw [hC.stepId j hj]
      have := ZMod.val_add_le (s j 0) (s j 3); omega
    · rw [hC.stepPos j hj]
      split_ifs
      · rw [ZMod.val_one]; omega
      · have := ZMod.val_add_le (s j 1) 1; rw [ZMod.val_one] at this; omega

/-- **The real rows in `ℕ`**: the conditions `skelRealRowOK` reads. -/
structure RealRowNat (s : ℕ → ℕ → Fp) (r j : ℕ) : Prop where
  real : (s j 4).val = 1
  last : (s j 3).val = 0 ∨ (s j 3).val = 1
  lit : (s j 2).val ≠ 0
  inv : (s j 2).val * (s j 5).val % P = 1
  fin : (s j 6).val = if j + 1 = r then 1 else 0

/-- On a real row I8' reads `lit · inv = 1`: `lit` is nonzero and `inv` is its inverse. -/
theorem realRowNat (hC : InputCols N s u r) {j : ℕ} (hj : j < r) : RealRowNat s r j := by
  have hjN : j < N := by have := hC.r_lt; omega
  have h4 : s j 4 = 1 := by rw [hC.real j hjN, if_pos hj]
  have hinv : s j 2 * s j 5 = 1 := by have := hC.i8 j hjN; rw [h4] at this; linear_combination this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h4]; exact ZMod.val_one _
  · rcases val01 (hC.boolL j hjN) with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  · intro h0
    rw [ZMod.val_eq_zero] at h0
    rw [h0, zero_mul] at hinv
    exact zero_ne_one hinv
  · rw [P_eq_gold, ← ZMod.val_mul, hinv]; exact ZMod.val_one _
  · rw [hC.fin j hjN]
    split_ifs
    · exact ZMod.val_one _
    · exact ZMod.val_zero

end

/-! ## The canonical decoding of a literal -/

theorem P_eq_num : P = 18446744069414584321 := rfl

theorem gold_eq_num : goldilocks = 18446744069414584321 := by unfold goldilocks; norm_num

/-- **`litF` inverts `skelLit`**: the field element `litF` assigns to the decoded literal of a
row is the row's `lit` cell, for a canonical value `x < p` (`x − p ↦ −(p − x) = x`). -/
theorem litF_skelLit (row : Array Nat) (h : row.getD 2 0 < P) :
    litF (skelLit row) = ((row.getD 2 0 : ℕ) : Fp) := by
  unfold skelLit
  simp only
  split_ifs with hx
  · unfold litF
    split_ifs with hpos
    · rw [Int.natAbs_natCast]
    · have h0 : row.getD 2 0 = 0 := by omega
      rw [h0]; simp
  · have hlt : (row.getD 2 0 : Int) - (P : Int) = -((P - row.getD 2 0 : ℕ) : Int) := by
      push_cast [show row.getD 2 0 ≤ P by omega]; ring
    have hP0 : ((P : ℕ) : Fp) = 0 := by rw [P_eq_gold]; exact ZMod.natCast_self _
    rw [hlt]
    unfold litF
    rw [if_neg (by omega), Int.natAbs_neg, Int.natAbs_natCast, Nat.cast_sub (by omega), hP0]
    ring

/-- **The decoded literal of a real row** is nonzero, of magnitude below `p / 2`. -/
theorem skelLit_ok (row : Array Nat) (h0 : row.getD 2 0 ≠ 0) (h : row.getD 2 0 < P) :
    skelLit row ≠ 0 ∧ 2 * (skelLit row).natAbs < goldilocks := by
  have hg := gold_eq_num
  have hP := P_eq_num
  unfold skelLit
  simp only
  split_ifs with hx
  · rw [Int.natAbs_natCast]; omega
  · have hlt : (row.getD 2 0 : Int) - (P : Int) = -((P - row.getD 2 0 : ℕ) : Int) := by
      push_cast [show row.getD 2 0 ≤ P by omega]; ring
    rw [hlt, Int.natAbs_neg, Int.natAbs_natCast]
    omega

/-! ## `decodeSkeleton` on a canonical skeleton -/

section
variable (o : ZkOpening) {r : ℕ} {s u : ℕ → ℕ → Fp}

theorem skelRow_getD (hcell : ∀ j < 2 ^ o.logHeight, ∀ c < 7, s j c = (o.cell (2 * j) c).toF)
    {j : ℕ} (hj : j < 2 ^ o.logHeight) (c : ℕ) :
    (o.skelRow j).getD c 0 = if c < 7 then (s j c).val else 0 := by
  unfold ZkOpening.skelRow
  split_ifs with hc
  · simp [Array.getD_eq_getD_getElem?, zkSkelWidth, hc, FE.canon_toNat', hcell j hj c hc]
  · simp [Array.getD_eq_getD_getElem?, zkSkelWidth, hc]

theorem length_takeWhile_of {α : Type} (p : α → Bool) : ∀ (l : List α) (r : ℕ)
    (hrl : r < l.length), (∀ i (h : i < r), p (l[i]'(by omega)) = true) →
    ∀ (h : r < l.length), p l[r] = false → (l.takeWhile p).length = r
  | [], _, h, _, _, _ => absurd h (by simp)
  | x :: l, 0, _, _, _, hr => by
    have hx : p x = false := by simpa using hr
    simp [List.takeWhile_cons, hx]
  | x :: l, r + 1, hlt, hp, _, hr => by
    have hx : p x = true := hp 0 (by omega)
    rw [List.takeWhile_cons, if_pos hx, List.length_cons]
    congr 1
    exact length_takeWhile_of p l r (by simp at hlt; omega)
      (fun i hi => hp (i + 1) (by omega)) (by simp at hlt; omega) hr

/-- The decoded formula of a canonical skeleton. -/
def decodedCnf (r : ℕ) : Cnf :=
  ⟨(((List.range r).map o.skelRow).map fun row => (skelLit row).natAbs).foldl max 0,
    skelClauses ((List.range r).map o.skelRow)⟩

/-- **The skeleton is canonical, so `decodeSkeleton` decodes it.** -/
theorem decodeSkeleton_eq (hC : InputCols (2 ^ o.logHeight) s u r) (hlh : o.logHeight ≤ 30)
    (hcell : ∀ j < 2 ^ o.logHeight, ∀ c < 7, s j c = (o.cell (2 * j) c).toF) :
    decodeSkeleton o = some (decodedCnf o r) := by
  have hN : 2 ^ o.logHeight ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hlh
  have hg : ∀ {j : ℕ}, j < 2 ^ o.logHeight → ∀ c,
      (o.skelRow j).getD c 0 = if c < 7 then (s j c).val else 0 :=
    fun hj c => skelRow_getD o hcell hj c
  have hrN := hC.r_lt
  have hR : ∀ j < r, RealRowNat s r j := fun j hj => realRowNat hC hj
  have hle := ramp_le hC hN
  have htw : (((List.range (2 ^ o.logHeight)).map o.skelRow).takeWhile
      fun row => row.getD 4 0 == 1).length = r := by
    refine length_takeWhile_of _ _ r (by simpa using hrN) (fun i hi => ?_) (by simpa using hrN) ?_
    · simp only [List.getElem_map, List.getElem_range]
      rw [hg (by omega), if_pos (by decide), (hR i hi).real]; rfl
    · simp only [List.getElem_map, List.getElem_range]
      rw [hg hrN, if_pos (by decide), hC.real r hrN, if_neg (lt_irrefl r), ZMod.val_zero]; rfl
  have htake : List.take r ((List.range (2 ^ o.logHeight)).map o.skelRow) =
      (List.range r).map o.skelRow := by
    rw [← List.map_take, List.take_range, Nat.min_eq_left (le_of_lt hrN)]
  have key : ∀ (b : Bool) (x : Cnf), b = true → (if b = true then some x else none) = some x := by
    intro b x hb; rw [if_pos hb]
  simp only [decodeSkeleton]
  rw [htw, htake]
  refine key _ _ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨hC.r_pos, hrN⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the real rows
    intro i hi
    have R := hR i hi
    have hi' : i < 2 ^ o.logHeight := by omega
    simp only [skelRealRowOK, hg hi', Nat.reduceLT, ↓reduceIte, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨R.real, R.last⟩, R.lit⟩, R.inv⟩, ?_⟩
    rw [R.fin]
  · rw [hg (by omega), if_pos (by decide), hC.id0, ZMod.val_one]
  · rw [hg (by omega), if_pos (by decide), hC.pos0, ZMod.val_one]
  · -- the ramp
    intro i hi
    have hi1 : i + 1 < r := by omega
    simp only [skelStepOK, hg (show i < 2 ^ o.logHeight by omega),
      hg (show i + 1 < 2 ^ o.logHeight by omega), Nat.reduceLT, ↓reduceIte, Bool.and_eq_true,
      beq_iff_eq]
    obtain ⟨h0, h1⟩ := hle i (by omega)
    have hLv := (hR i (by omega)).last
    have hL1 : (s i 3).val ≤ 1 := by rcases hLv with h | h <;> omega
    have hgg := Soundness.V4.Analysis.goldilocks_gt
    refine ⟨?_, ?_⟩
    · rw [hC.stepId i hi1, ZMod.val_add_of_lt (by omega)]
    · rw [hC.stepPos i hi1]
      rcases hLv with hL | hL
      · have hL' : s i 3 ≠ 1 := fun h => by rw [h, ZMod.val_one] at hL; omega
        rw [if_neg hL', if_neg (by rw [hL]; decide),
          ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]
      · have hL' : s i 3 = 1 := by
          rw [← ZMod.natCast_zmod_val (s i 3), hL, Nat.cast_one]
        rw [if_pos hL', if_pos (by rw [hL]), ZMod.val_one]
  · rw [hg (by omega), if_pos (by decide), hC.lastL, ZMod.val_one]
  · -- the pad rows
    intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    simp only [List.length_drop, List.length_map, List.length_range] at hi
    rw [List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [Array.all_eq_true]
    intro c hc
    have hc7 : c < 7 := by simpa [ZkOpening.skelRow, zkSkelWidth] using hc
    have e : (o.skelRow (r + i))[c] = (o.skelRow (r + i)).getD c 0 := by
      simp [Array.getD_eq_getD_getElem?, hc]
    rw [e, hg (by omega), if_pos hc7, beq_iff_eq]
    obtain ⟨p0, p1, p2, p3, p5, p6, -⟩ := hC.pad (r + i) (by omega) (by omega)
    have p4 : s (r + i) 4 = 0 := by rw [hC.real _ (by omega), if_neg (by omega)]
    interval_cases c <;> simp [p0, p1, p2, p3, p4, p5, p6]

end

/-! ## The decoded formula is encoded by T_input -/

/-- `fold_rows` from the empty state, for a non-empty list. -/
theorem fold_rows_list : ∀ (l : List (Array Nat)) (hl : l ≠ []),
    (∀ y ∈ l, y.getD 3 0 = 0 ∨ y.getD 3 0 = 1) →
    (l.head hl).getD 0 0 = 1 → (l.head hl).getD 1 0 = 1 → StepsOK l →
    (l.getLast hl).getD 3 0 = 1 →
    rowsOfArr (skelClauses l) = l.map proj ∧ (skelClauses l).size = (l.getLast hl).getD 0 0
  | [], hl, _, _, _, _, _ => absurd rfl hl
  | x :: rest, _, hb, h0, h1, hst, hlast => by
    have := fold_rows rest x #[] #[] hb h0 h1 hst hlast
    simpa [skelClauses_eq, rowsOfArr, partialRows] using this

section
variable (o : ZkOpening) {r : ℕ} {s u : ℕ → ℕ → Fp}

/-- The ramps in `ℕ` between consecutive real rows. -/
theorem ramp_nat (hC : InputCols (2 ^ o.logHeight) s u r) (hlh : o.logHeight ≤ 30) :
    ∀ i, i + 1 < r → (s (i + 1) 0).val = (s i 0).val + (s i 3).val ∧
      (s (i + 1) 1).val = if (s i 3).val = 1 then 1 else (s i 1).val + 1 := by
  intro i hi1
  have hN : 2 ^ o.logHeight ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hlh
  have hrN := hC.r_lt
  obtain ⟨h0, h1⟩ := ramp_le hC hN i (by omega)
  have hL1 : (s i 3).val = 0 ∨ (s i 3).val = 1 := by
    rcases val01 (hC.boolL i (by omega)) with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have hgg := Soundness.V4.Analysis.goldilocks_gt
  refine ⟨?_, ?_⟩
  · rw [hC.stepId i hi1, ZMod.val_add_of_lt (by rcases hL1 with h | h <;> omega)]
  · rw [hC.stepPos i hi1]
    rcases hL1 with hL | hL
    · have hL' : s i 3 ≠ 1 := fun h => by rw [h, ZMod.val_one] at hL; omega
      rw [if_neg hL', if_neg (by omega),
        ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]
    · have hL' : s i 3 = 1 := by
        rw [← ZMod.natCast_zmod_val (s i 3), hL, Nat.cast_one]
      rw [if_pos hL', if_pos hL, ZMod.val_one]

/-- **T_input encodes the decoded formula.**  On rows satisfying I1'–I8', the decoded clause
list lays out exactly the skeleton's first four columns (`inputTableV4F`), fits the table, has
`id_{r−1}` clauses, and only nonzero literals `l` with `2 |l| < p`. -/
theorem decoded_encodes (hC : InputCols (2 ^ o.logHeight) s u r) (hlh : o.logHeight ≤ 30)
    (hcell : ∀ j < 2 ^ o.logHeight, ∀ c < 7, s j c = (o.cell (2 * j) c).toF) :
    (∀ j < 2 ^ o.logHeight, ∀ c < 4, s j c = inputTableV4F (decodedCnf o r) j c) ∧
    Bridge.off (decodedCnf o r) (decodedCnf o r).clauses.size ≤ 2 ^ o.logHeight ∧
    (decodedCnf o r).clauses.size = (s (r - 1) 0).val ∧
    (∀ c ∈ (decodedCnf o r).clauses, ∀ l ∈ c, l ≠ 0 ∧ 2 * l.natAbs < goldilocks) := by
  have hg : ∀ {j : ℕ}, j < 2 ^ o.logHeight → ∀ c,
      (o.skelRow j).getD c 0 = if c < 7 then (s j c).val else 0 :=
    fun hj c => skelRow_getD o hcell hj c
  have hrN := hC.r_lt
  have hR : ∀ j < r, RealRowNat s r j := fun j hj => realRowNat hC hj
  set real := (List.range r).map o.skelRow with hreal
  have hlen : real.length = r := by simp [real]
  have hne : real ≠ [] := by
    intro h; have := congrArg List.length h; simp [real] at this; have := hC.r_pos; omega
  have hget : ∀ i (h : i < real.length), real[i] = o.skelRow i := by
    intro i h; simp [real]
  have hlastE : real.getLast hne = o.skelRow (r - 1) := by
    rw [List.getLast_eq_getElem, hget]; rw [hlen]
  have hheadE : real.head hne = o.skelRow 0 := by
    rw [List.head_eq_getElem, hget]
  have hfold := fold_rows_list real hne
    (fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      have hi' := List.mem_range.mp hi
      rw [hg (by omega), if_pos (by decide)]; exact (hR i hi').last)
    (by rw [hheadE, hg (by omega), if_pos (by decide), hC.id0, ZMod.val_one])
    (by rw [hheadE, hg (by omega), if_pos (by decide), hC.pos0, ZMod.val_one])
    (stepsOK_of_getElem real fun i hi => by
      rw [hget, hget]
      rw [hlen] at hi
      simp only [hg (show i < 2 ^ o.logHeight by omega),
        hg (show i + 1 < 2 ^ o.logHeight by omega), Nat.reduceLT, ↓reduceIte]
      exact ramp_nat o hC hlh i hi)
    (by rw [hlastE, hg (by omega), if_pos (by decide), hC.lastL, ZMod.val_one])
  obtain ⟨hrows, hsize⟩ := hfold
  have hcl : (decodedCnf o r).clauses = skelClauses real := rfl
  have hin : inputRowsV4F (decodedCnf o r) = real.map proj := by
    rw [inputRowsV4F_eq_rowsOfArr, hcl, hrows]
  refine ⟨fun j hj c hc => ?_, ?_, ?_, ?_⟩
  · unfold inputTableV4F
    rw [hin]
    by_cases hjr : j < r
    · have e : (real.map proj).getD j [] = proj (o.skelRow j) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
          (by rw [hlen]; exact hjr), hget]; rfl
      rw [e]
      have R := hR j hjr
      interval_cases c
      · simp only [proj, hg hj, Nat.reduceLT, ↓reduceIte, List.getD_cons_zero,
          ZMod.natCast_zmod_val]
      · simp only [proj, hg hj, Nat.reduceLT, ↓reduceIte, List.getD_cons_succ,
          List.getD_cons_zero, ZMod.natCast_zmod_val]
      · simp only [proj, List.getD_cons_succ, List.getD_cons_zero]
        have hlt : (o.skelRow j).getD 2 0 < P := by
          rw [hg hj 2, if_pos (by decide), P_eq_gold]; exact ZMod.val_lt _
        rw [litF_skelLit _ hlt, hg hj 2, if_pos (by decide), ZMod.natCast_zmod_val]
      · simp only [proj, hg hj, Nat.reduceLT, ↓reduceIte, List.getD_cons_succ,
          List.getD_cons_zero, ZMod.natCast_zmod_val]
    · have e : (real.map proj).getD j [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hlen]; omega)]; rfl
      rw [e, List.getD_nil]
      obtain ⟨p0, p1, p2, p3, -⟩ := hC.pad j (by omega) hj
      interval_cases c <;> assumption
  · rw [← inputRowsV4F_length, hin, List.length_map, hlen]; omega
  · rw [hcl, hsize, hlastE, hg (by omega), if_pos (by decide)]
  · intro c hc l hl
    rw [hcl, skelClauses_eq] at hc
    refine fold_lits (fun l => l ≠ 0 ∧ 2 * l.natAbs < goldilocks) real #[] #[]
      (fun x hx => ?_) (by simp) (by simp) c hc l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    have hiN : i < 2 ^ o.logHeight := by omega
    refine skelLit_ok _ ?_ ?_
    · rw [hg hiN 2, if_pos (by decide)]; exact (hR i hi').lit
    · rw [hg hiN 2, if_pos (by decide), P_eq_gold]; exact ZMod.val_lt _

end

end Verifier.V4.Zk
