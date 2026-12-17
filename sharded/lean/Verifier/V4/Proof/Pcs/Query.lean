import Verifier.V4.Proof.Pcs.OpenInput

/-!
# What an accepting `verifyQuery` establishes

`verifyQuery logMax betas commits steps index ro` walks the commit-phase rounds of one query:
at round `r` it inserts the value folded so far among the opened siblings, checks the row
against commitment `r`, folds it at `β_r`, and rolls in the reduced opening of the new height
if `ro` has one.  `verifyQuery_spec`: if it returns `some folded` (with all its calls in `W`)
then, for the FRI run `d` whose layers are read from committed rows that the Merkle checks
open (`Committed.Agrees`), the query's top point passes (`Run.Pass`), and every height of `ro`
is reached by the folding.

The proof reads `verifyQuery` through `VQ.verifyQuery_eq` (named loop body, by unfolding).
-/

namespace Verifier.V4.Pcs

set_option linter.unusedVariables false

namespace VQ

/-- The state of the round loop: early return, folded value, remaining reduced openings,
current log-height, current index. -/
abbrev St := Option (Option EF3) × EF3 × List (Nat × EF3) × Nat × Nat

/-- One commit-phase round of `verifyQuery`. -/
def body (logMax : Nat) (betas : Array EF3) (commits : Array Commitment)
    (steps : Array CommitPhaseStep) :
    Nat → Option (Option EF3) × EF3 × List (Nat × EF3) × Nat × Nat →
      Prog (ForInStep (Option (Option EF3) × EF3 × List (Nat × EF3) × Nat × Nat)) := fun r __s =>
  have __r := __s.fst;
  have __s := __s.snd;
  have folded := __s.fst;
  have __s := __s.snd;
  have rest := __s.fst;
  have __s := __s.snd;
  have logCur := __s.fst;
  have idx := __s.snd;
  have st := steps[r]!;
  have maxLa := min maxLogArity logCur;
  have la := st.logArity;
  if (!(decide (1 ≤ la) && decide (la ≤ maxLa))) = true then
    pure (ForInStep.done (some none, folded, rest, logCur, idx))
  else
    have arity := @HPow.hPow Nat Nat Nat (@instHPow Nat Nat instPowNat) 2 la;
    if (st.siblingValues.size != arity - 1) = true then
      pure (ForInStep.done (some none, folded, rest, logCur, idx))
    else
      have pos := idx % arity;
      have evals :=
        Array.map
          (fun j =>
            if (j == pos) = true then folded
            else
              if j < pos then st.siblingValues.getD j EF3.zero else st.siblingValues.getD (j - 1) EF3.zero)
          (Array.range arity);
      have logFolded := logCur - la;
      have idx := idx >>> la;
      have row := Array.foldl (fun acc e => acc ++ e.toList.toArray) #[] evals;
      do
      let __do_lift ←
        merkleVerify (commits.getD r #[])
          [(3 * arity, @HPow.hPow Nat Nat Nat (@instHPow Nat Nat instPowNat) 2 logFolded)] idx #[row]
          st.openingProof
      if (!__do_lift) = true then pure (ForInStep.done (some none, folded, rest, logCur, idx))
        else
          have folded := foldRow idx logFolded la (betas.getD r EF3.zero) evals;
          have logCur := logFolded;
          match rest with
          | (lh, v) :: rs =>
            if (lh == logFolded) = true then
              have folded := folded + EF3.powTwo la (betas.getD r EF3.zero) * v;
              have rest := rs;
              pure (ForInStep.yield (none, folded, rest, logCur, idx))
            else pure (ForInStep.yield (none, folded, rest, logCur, idx))
          | [] => pure (ForInStep.yield (none, folded, rest, logCur, idx))

/-- After the round loop. -/
def post (s : Option (Option EF3) × EF3 × List (Nat × EF3) × Nat × Nat) : Prog (Option EF3) :=
  OI.brk s.1 (fun r => pure r)
    (fun _ => if (s.2.2.2.1 != logBlowup) = true then pure none
      else if (!s.2.2.1.isEmpty) = true then pure none else pure (some s.2.1))

theorem verifyQuery_eq (logMax : Nat) (betas : Array EF3) (commits : Array Commitment)
    (steps : Array CommitPhaseStep) (index : Nat) (r : Nat × EF3) (rs : List (Nat × EF3)) :
    verifyQuery logMax betas commits steps index (r :: rs) =
      if (r.1 != logMax) = true then pure none
      else forIn [:steps.size] (none, r.2, rs, logMax, index) (body logMax betas commits steps)
        >>= post :=
  rfl

end VQ

open Verifier.Fri Verifier.V4.Fri Finset Soundness.Model

/-! ## Helpers -/

theorem npow_core (a b : ℕ) : @HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ instPowNat) a b = a ^ b := rfl

/-- The point of height `h` of query index `i`. -/
theorem pt_pow {L h : ℕ} (hh : h ≤ L) (hL : L ≤ 32) (i : ℕ) :
    ptTop omegaK3 L i ^ 2 ^ (L - h) = omegaK3 h ^ reverseBits (i >>> (L - h)) h := by
  refine ptTop_pow omegaK3 hh ?_ ?_ i
  · rw [omegaK3, omegaK3, ← map_pow, show L = h + (L - h) by omega, Nat.add_sub_cancel_left,
      ωF_pow_two_pow (by omega)]
  · rw [omegaK3, ← map_pow, ωF_pow_n (by omega), map_one]

theorem readG_pt (row : ℕ → List Fp) {n : ℕ} (hn : n ≤ 32) (la : ℕ) {m : ℕ} (hm : m < 2 ^ n) :
    readG row n la (omegaK3 n ^ reverseBits m n) = efK (row (m >>> la)) (m % 2 ^ la) :=
  onDom_pt hn _ hm

/-- The extension element stored at position `j` of a base-flattened row of words: the three
coordinates `row[3j], row[3j+1], row[3j+2]`. -/
def efAt (row : Array FE) (j : ℕ) : EF3 :=
  ⟨row.getD (3 * j) FE.zero, row.getD (3 * j + 1) FE.zero, row.getD (3 * j + 2) FE.zero⟩

theorem efK_rowF (row : Array FE) (j : ℕ) : efK (rowF row) j = (efAt row j).toK3 := by
  rw [efK, EF3.toK3_eq_ofCoeffs3]
  congr 1
  funext i
  fin_cases i <;> simp only [rowF_getD] <;> rfl

/-- The base-flattened row of extension elements (`ExtensionMmcs`: three coordinates each). -/
def flatRow (A : Array EF3) : Array FE := A.foldl (fun acc e => acc ++ e.toList.toArray) #[]

theorem flatRow_toList_aux (l : List EF3) (acc : Array FE) :
    (l.foldl (fun acc e => acc ++ e.toList.toArray) acc).toList =
      acc.toList ++ l.flatMap EF3.toList := by
  induction l generalizing acc with
  | nil => simp
  | cons e l ih => rw [List.foldl_cons, ih]; simp

theorem flatMap_three_getElem? (l : List EF3) (k i : ℕ) (hi : i < 3) :
    (l.flatMap EF3.toList)[3 * k + i]? = l[k]?.map fun e => e.toList.getD i FE.zero := by
  induction l generalizing k with
  | nil => simp
  | cons e l ih =>
    have he : e.toList.length = 3 := rfl
    cases k with
    | zero =>
      rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by omega),
        List.getElem?_cons_zero, Option.map_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    | succ k =>
      rw [List.flatMap_cons, List.getElem?_append_right (by omega), he,
        show 3 * (k + 1) + i - 3 = 3 * k + i by omega, ih k, List.getElem?_cons_succ]

theorem flatRow_getD (A : Array EF3) {k : ℕ} (hk : k < A.size) {i : ℕ} (hi : i < 3) :
    (flatRow A).getD (3 * k + i) FE.zero = A[k].toList.getD i FE.zero := by
  have ht : (flatRow A).toList = A.toList.flatMap EF3.toList := by
    rw [flatRow, ← Array.foldl_toList, flatRow_toList_aux]; simp
  have h1 := flatMap_three_getElem? A.toList k i hi
  rw [← ht, Array.getElem?_toList] at h1
  have hA : A.toList[k]? = some A[k] := by simp [hk]
  rw [hA, Option.map_some] at h1
  rw [Array.getD_eq_getD_getElem?, h1, Option.getD_some]

theorem efAt_flatRow (A : Array EF3) {k : ℕ} (hk : k < A.size) : efAt (flatRow A) k = A[k] := by
  have e0 := flatRow_getD A hk (i := 0) (by norm_num)
  have e1 := flatRow_getD A hk (i := 1) (by norm_num)
  have e2 := flatRow_getD A hk (i := 2) (by norm_num)
  rw [Nat.add_zero] at e0
  simp only [efAt, e0, e1, e2]
  rfl

/-- The row `verifyQuery` checks in a round: the siblings, with the folded value at `pos`. -/
def evalsOf (folded : EF3) (sib : Array EF3) (arity pos : ℕ) : Array EF3 :=
  (Array.range arity).map fun j =>
    if (j == pos) = true then folded
    else if j < pos then sib.getD j EF3.zero else sib.getD (j - 1) EF3.zero

theorem evalsOf_size (folded : EF3) (sib : Array EF3) (arity pos : ℕ) :
    (evalsOf folded sib arity pos).size = arity := by simp [evalsOf]

theorem evalsOf_pos (folded : EF3) (sib : Array EF3) {arity pos : ℕ} (h : pos < arity) :
    (evalsOf folded sib arity pos)[pos]'(by rw [evalsOf_size]; exact h) = folded := by
  simp [evalsOf]

/-! ## One round, mathematically -/

theorem shift_lt_height {d : Fri.Run K3} (hv : d.Valid) {i : ℕ} (hi : i < 2 ^ d.L) {r : ℕ}
    (hr : r ≤ d.R) : i >>> d.e r < 2 ^ d.height r := by
  have h1 := (d.e_add_height hv hr).1
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, h1]
  exact hi

section Round

variable {d : Fri.Run K3} (Fr : ℕ → ℕ → List Fp) (hv : d.Valid) (hL32 : d.L ≤ 32)
  {j : ℕ} (hj : j < d.R) (hg : d.g j = readG (Fr j) (d.height j) (d.la j))
  {i : ℕ} (hi : i < 2 ^ d.L)
include hv hL32 hj hg hi

/-- **The committed value at the queried point** is the entry `pos` of the opened row. -/
theorem g_at_query (evals : Array EF3) (hrow : rowF (flatRow evals) = Fr j (i >>> d.e (j + 1)))
    (hpos : (i >>> d.e j) % 2 ^ d.la j < evals.size) :
    d.g j (ptTop omegaK3 d.L i ^ 2 ^ d.e j) =
      (evals[(i >>> d.e j) % 2 ^ d.la j]'hpos).toK3 := by
  have h1 := (d.e_add_height hv hj.le).1
  have hpt := pt_pow (L := d.L) (h := d.height j) (by omega) hL32 i
  rw [show d.L - d.height j = d.e j by omega] at hpt
  rw [hpt, hg, readG_pt _ (by omega) _ (shift_lt_height hv hi hj.le),
    ← Nat.shiftRight_add, ← d.e_succ, ← hrow, efK_rowF, efAt_flatRow _ hpos]

/-- **The fold**: `foldRow` on the opened row is the fold of the committed layer. -/
theorem foldRow_at_query (evals : Array EF3) (hev : evals.size = 2 ^ d.la j)
    (hrow : rowF (flatRow evals) = Fr j (i >>> d.e (j + 1))) (β : EF3) (hβ : d.beta j = β.toK3) :
    (foldRow (i >>> d.e (j + 1)) (d.height (j + 1)) (d.la j) β evals).toK3 =
      fold (d.g j) (d.height j) (d.la j) (d.beta j) (ptTop omegaK3 d.L i ^ 2 ^ d.e (j + 1)) := by
  have hsucc := d.height_succ hv hj
  have h1 := (d.e_add_height hv (by omega : j + 1 ≤ d.R)).1
  have hlt := shift_lt_height hv hi (by omega : j + 1 ≤ d.R)
  have h2 := d.e_succ j
  have h32 : d.height (j + 1) + d.la j ≤ 32 := by omega
  rw [foldRow_toK3_eq_fold (d.g j) h32 β evals hev ?_, ← hsucc, hβ]
  · congr 1
    have hpt := pt_pow (L := d.L) (h := d.height (j + 1)) (by omega) hL32 i
    rw [show d.L - d.height (j + 1) = d.e (j + 1) by omega] at hpt
    rw [hpt, omegaK3, map_pow]
  · intro k hk
    set idx := i >>> d.e (j + 1)
    set m := idx * 2 ^ d.la j + k
    have hm1 : m >>> d.la j = idx := by
      simp only [m, Nat.shiftRight_eq_div_pow]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hk, zero_add]
    have hm2 : m % 2 ^ d.la j = k := by
      simp only [m]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    have hmlt : m < 2 ^ (d.height (j + 1) + d.la j) := by
      rw [pow_add]
      calc m = idx * 2 ^ d.la j + k := rfl
        _ < idx * 2 ^ d.la j + 2 ^ d.la j := by omega
        _ = (idx + 1) * 2 ^ d.la j := by ring
        _ ≤ 2 ^ d.height (j + 1) * 2 ^ d.la j := Nat.mul_le_mul_right _ hlt
    have hfp := Verifier.Numeric.foldPoint_self m (d.height (j + 1)) (d.la j) h32
    rw [hm1, hm2] at hfp
    rw [hfp, map_pow, ← omegaK3, hg, ← hsucc, readG_pt _ (by omega) _ (by rw [hsucc]; exact hmlt),
      hm1, hm2, ← hrow, efK_rowF, efAt_flatRow _ (by rw [hev]; exact hk),
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hev]; exact hk),
      Option.getD_some]

end Round

/-! ## The whole of `verifyQuery` -/

/-- **`verifyQuery` accepted.**  For a FRI run `d` matching the proof (log-sizes, arities,
`β`s) whose layers are read from rows `Fr` that the commit-phase Merkle checks open, and reduced
openings `ro` (strictly decreasing heights) that are `d`'s inputs at the query's points (and
`d.input` vanishes at the other heights): every round's committed value at the query's point
is the value folded so far, the returned value is the last layer there, and every height of
`ro` is reached by the folding. -/
theorem verifyQuery_spec {f : S12 → S12} {W : List (S12 × S12)} {d : Fri.Run K3} {logMax : ℕ}
    {betas : Array EF3} {commits : Array Commitment} {steps : Array CommitPhaseStep} {i : ℕ}
    {ro : List (ℕ × EF3)} {folded : EF3} (Fr : ℕ → ℕ → List Fp)
    (h : (verifyQuery logMax betas commits steps i ro).eval f = some folded)
    (hW : ∀ e ∈ (verifyQuery logMax betas commits steps i ro).log f, e ∈ W)
    (hL : d.L = logMax) (hL32 : logMax ≤ 32) (hv : d.Valid) (hR : d.R = steps.size)
    (hla : ∀ r < d.R, (steps[r]!).logArity = d.la r)
    (hbeta : ∀ r < d.R, d.beta r = (betas.getD r EF3.zero).toK3)
    (hg : ∀ r < d.R, d.g r = readG (Fr r) (d.height r) (d.la r))
    (hfri : ∀ r < d.R, ∀ idx (row : Array FE) path,
      (merkleVerify (commits.getD r #[]) [(3 * 2 ^ d.la r, 2 ^ d.height (r + 1))] idx #[row]
        path).eval f = true →
      (∀ e ∈ (merkleVerify (commits.getD r #[]) [(3 * 2 ^ d.la r, 2 ^ d.height (r + 1))] idx
        #[row] path).log f, e ∈ W) →
      rowF row = Fr r idx)
    (hi : i < 2 ^ logMax) (hsorted : ro.Pairwise (fun p q => q.1 < p.1))
    (hval : ∀ p ∈ ro, p.2.toK3 = d.input p.1 (ptTop omegaK3 logMax i ^ 2 ^ (logMax - p.1)))
    (hzero : ∀ hh, (∀ v, (hh, v) ∉ ro) → ∀ y, d.input hh y = 0) :
    (∀ r < d.R, d.g r (ptTop omegaK3 logMax i ^ 2 ^ d.e r) =
        d.layer r (ptTop omegaK3 logMax i ^ 2 ^ d.e r)) ∧
      folded.toK3 = d.layer d.R (ptTop omegaK3 logMax i ^ 2 ^ d.e d.R) ∧
      ∀ p ∈ ro, ∃ r ≤ d.R, d.height r = p.1 := by
  subst hL
  set x := ptTop omegaK3 d.L i with hx
  rcases ro with _ | ⟨first, rs⟩
  · simp [verifyQuery] at h
  rw [VQ.verifyQuery_eq] at h hW
  by_cases hf : (first.1 != d.L) = true
  · rw [ite_eq_left hf] at h; cases h
  rw [ite_eq_right hf] at h hW
  have hf1 : first.1 = d.L := by simpa using hf
  rw [Prog.eval_bind] at h
  rw [Prog.log_bind] at hW
  have hrs : ∀ p ∈ rs, p.1 < d.L := fun p hp => hf1 ▸ List.rel_of_pairwise_cons hsorted hp
  have key := forIn_range_inv f steps.size (none, first.2, rs, d.L, i)
    (VQ.body d.L betas commits steps) W (fun e he => hW e (List.mem_append_left _ he))
    (fun j (st : Option (Option EF3) × EF3 × List (ℕ × EF3) × ℕ × ℕ) =>
      st.1 = none ∧ st.2.2.2.1 = d.height j ∧ st.2.2.2.2 = i >>> d.e j ∧
      ((st.2.2.1 = (first :: rs).filter (fun p => decide (p.1 < d.height j)) ∧
        st.2.1.toK3 = d.layer j (x ^ 2 ^ d.e j) ∧
        (∀ r < j, d.g r (x ^ 2 ^ d.e r) = d.layer r (x ^ 2 ^ d.e r)) ∧
        (∀ p ∈ first :: rs, d.height j ≤ p.1 → ∃ r ≤ j, d.height r = p.1)) ∨
       (∃ p rs', st.2.2.1 = p :: rs' ∧ d.height j < p.1)))
    (fun st => st.1 = some none) ⟨rfl, d.height_zero.symm, by simp [Run.e], Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
    ?_
  rotate_left
  · rw [d.height_zero, List.filter_cons, ite_eq_right (by simp [hf1]), List.filter_eq_self.2]
    intro p hp; simpa using hrs p hp
  · have := hval first List.mem_cons_self
    rw [hf1, Nat.sub_self] at this
    simp only [Run.e, Finset.range_zero, Finset.sum_empty]
    exact this
  · intro r hr; omega
  · intro p hp hle
    rw [d.height_zero] at hle
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨0, Nat.zero_le _, by rw [d.height_zero, hf1]⟩
    · exact absurd (hrs p hp) (by omega)
  · intro j hj st hst hbW
    obtain ⟨r0, fo, rest, logCur, idx⟩ := st
    obtain ⟨h1, hlc, hidx, hgd⟩ := hst
    simp only at h1 hlc hidx hgd
    subst h1 hlc hidx
    have hjR : j < d.R := hR ▸ hj
    have hlaj := hla j hjR
    have hsucc := d.height_succ hv hjR
    have hes := d.e_succ j
    have hh1 := (d.e_add_height hv (by omega : j + 1 ≤ d.R))
    unfold VQ.body at hbW ⊢
    dsimp only at hbW ⊢
    rw [hlaj] at hbW ⊢
    by_cases c1 : (!(decide (1 ≤ d.la j) && decide (d.la j ≤ min maxLogArity (d.height j)))) = true
    · right; rw [ite_eq_left c1]; exact ⟨_, rfl, rfl⟩
    rw [ite_eq_right c1] at hbW ⊢
    by_cases c2 : ((steps[j]!).siblingValues.size != 2 ^ d.la j - 1) = true
    · right; rw [ite_eq_left c2]; exact ⟨_, rfl, rfl⟩
    rw [ite_eq_right c2] at hbW ⊢
    rw [Prog.eval_bind]
    rw [Prog.log_bind] at hbW
    have hlf : d.height j - d.la j = d.height (j + 1) := by omega
    have hix : i >>> d.e j >>> d.la j = i >>> d.e (j + 1) := by rw [← Nat.shiftRight_add, hes]
    rw [hlf, hix] at hbW ⊢
    have hc1 : 1 ≤ d.la j ∧ d.la j ≤ 3 := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le,
        not_or, not_lt] at c1
      simp only [maxLogArity] at c1
      omega
    have hc2 : (steps[j]!).siblingValues.size = 2 ^ d.la j - 1 := by simpa using c2
    set pos := i >>> d.e j % 2 ^ d.la j with hpos
    have hposlt : pos < 2 ^ d.la j := Nat.mod_lt _ (by positivity)
    generalize hev : Array.map (fun j_1 => if (j_1 == pos) = true then fo
        else if j_1 < pos then (steps[j]!).siblingValues.getD j_1 EF3.zero
          else (steps[j]!).siblingValues.getD (j_1 - 1) EF3.zero)
        (Array.range (2 ^ d.la j)) = ev at hbW ⊢
    have hevs : ev.size = 2 ^ d.la j := by rw [← hev]; simp
    have hevp : ev[pos]'(by rw [hevs]; exact hposlt) = fo := by subst hev; simp
    have hrowdef : Array.foldl (fun acc e => acc ++ e.toList.toArray) #[] ev = flatRow ev := rfl
    rw [hrowdef] at hbW ⊢
    generalize hmb : (merkleVerify (commits.getD j #[]) [(3 * 2 ^ d.la j, 2 ^ d.height (j + 1))]
      (i >>> d.e (j + 1)) #[flatRow ev] (steps[j]!).openingProof).eval f = mb at hbW ⊢
    cases mb
    · right; exact ⟨_, rfl, rfl⟩
    have hrow : rowF (flatRow ev) = Fr j (i >>> d.e (j + 1)) :=
      hfri j hjR _ _ _ hmb (fun e he => hbW e (List.mem_append_left _ he))
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    left
    have hlt1 : d.height (j + 1) < d.height j := by omega
    have hxe : x ^ 2 ^ (d.L - d.height (j + 1)) = x ^ 2 ^ d.e (j + 1) := by
      rw [show d.L - d.height (j + 1) = d.e (j + 1) by omega]
    have hfold := foldRow_at_query Fr hv hL32 hjR (hg j hjR) hi ev hevs hrow (betas.getD j EF3.zero)
      (hbeta j hjR)
    have hlayer : ∀ y, d.layer (j + 1) y = fold (d.g j) (d.height j) (d.la j) (d.beta j) y +
        d.beta j ^ 2 ^ d.la j * d.input (d.height (j + 1)) y := fun y => rfl
    have hsr : ∀ l : List (ℕ × EF3), l.Sublist (first :: rs) → l.Pairwise (fun p q => q.1 < p.1) :=
      fun l hl => hsorted.sublist hl
    rcases hgd with ⟨hrest, hfo, hpass, hreach⟩ | ⟨p0, rs0, hrest, hp0⟩
    · -- the good case
      have hpassj : d.g j (x ^ 2 ^ d.e j) = d.layer j (x ^ 2 ^ d.e j) := by
        rw [g_at_query Fr hv hL32 hjR (hg j hjR) hi ev hrow (by rw [hevs]; exact hposlt), ← hfo]
        congr 1
      have hpass' : ∀ r < j + 1, d.g r (x ^ 2 ^ d.e r) = d.layer r (x ^ 2 ^ d.e r) := by
        intro r hr
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
        · exact hpass r hr
        · exact hpassj
      have hrsub : rest.Sublist (first :: rs) := hrest ▸ List.filter_sublist
      have hrestmem : ∀ p ∈ first :: rs, p.1 < d.height j → p ∈ rest := by
        intro p hp hlt; rw [hrest]; exact List.mem_filter.2 ⟨hp, by simpa using hlt⟩
      rcases hrc : rest with _ | ⟨⟨lh, v⟩, rs'⟩
      · -- nothing left to roll in
        refine ⟨_, rfl, rfl, rfl, rfl, Or.inl ⟨?_, ?_, hpass', ?_⟩⟩
        · symm; rw [List.filter_eq_nil_iff]
          intro p hp hlt
          have := hrestmem p hp (by simp at hlt; omega)
          rw [hrc] at this; cases this
        · show (foldRow _ _ _ _ ev).toK3 = _
          rw [hfold, hlayer, hzero (d.height (j + 1)) (fun v hv' => by
            have := hrestmem _ hv' hlt1; rw [hrc] at this; cases this), mul_zero, add_zero]
        · intro p hp hle
          by_cases hpj : d.height j ≤ p.1
          · obtain ⟨r, hr, hr'⟩ := hreach p hp hpj; exact ⟨r, by omega, hr'⟩
          · have := hrestmem p hp (by omega); rw [hrc] at this; cases this
      · have hsr' := hsr _ (hrc ▸ hrsub)
        have hmax : ∀ q ∈ rs', q.1 < lh := fun q hq => List.rel_of_pairwise_cons hsr' hq
        have hlhmem : (lh, v) ∈ first :: rs := hrsub.subset (by rw [hrc]; exact List.mem_cons_self)
        have hlhlt : lh < d.height j := by
          have : (lh, v) ∈ rest := by rw [hrc]; exact List.mem_cons_self
          rw [hrest] at this; simpa using (List.mem_filter.1 this).2
        by_cases hlh : (lh == d.height (j + 1)) = true
        · -- roll in
          have hlh' : lh = d.height (j + 1) := by simpa using hlh
          simp only [hlh, ite_true]
          refine ⟨_, rfl, rfl, rfl, rfl, Or.inl ⟨?_, ?_, hpass', ?_⟩⟩
          · show rs' = _
            have : (first :: rs).filter (fun p => decide (p.1 < d.height (j + 1))) =
                rest.filter (fun p => decide (p.1 < d.height (j + 1))) := by
              rw [hrest, List.filter_filter]
              apply List.filter_congr; intro p _
              by_cases hp : p.1 < d.height (j + 1)
              · simp [hp, show p.1 < d.height j by omega]
              · simp [hp]
            rw [this, hrc, List.filter_cons, ite_eq_right (by simp [hlh']), List.filter_eq_self.2]
            intro q hq; simpa [← hlh'] using hmax q hq
          · show (foldRow _ _ _ _ ev + EF3.powTwo (d.la j) (betas.getD j EF3.zero) * v).toK3 = _
            rw [EF3.toK3_add, EF3.toK3_mul, EF3.toK3_powTwo, hfold, hlayer, ← hbeta j hjR,
              hval (lh, v) hlhmem, hlh', hxe]
          · intro p hp hle
            by_cases hpj : d.height j ≤ p.1
            · obtain ⟨r, hr, hr'⟩ := hreach p hp hpj; exact ⟨r, by omega, hr'⟩
            · have := hrestmem p hp (by omega)
              rw [hrc, List.mem_cons] at this
              rcases this with rfl | hq
              · exact ⟨j + 1, le_rfl, hlh'.symm⟩
              · have := hmax p hq; omega
        · simp only [hlh, ite_false, Bool.false_eq_true]
          have hlh' : lh ≠ d.height (j + 1) := by simpa using hlh
          rcases Nat.lt_or_gt_of_ne hlh' with hlo | hhi
          · -- below the new height: nothing rolled in
            refine ⟨_, rfl, rfl, rfl, rfl, Or.inl ⟨?_, ?_, hpass', ?_⟩⟩
            · show (lh, v) :: rs' = _
              rw [← hrc, hrest]
              apply List.filter_congr; intro p hp
              by_cases hp1 : p.1 < d.height (j + 1)
              · simp [hp1, show p.1 < d.height j by omega]
              · have hnot : ¬ p.1 < d.height j := by
                  intro hlt
                  have := hrestmem p hp hlt
                  rw [hrc, List.mem_cons] at this
                  rcases this with rfl | hq
                  · exact hp1 hlo
                  · have := hmax p hq; omega
                simp [hp1, hnot]
            · show (foldRow _ _ _ _ ev).toK3 = _
              rw [hfold, hlayer, hzero (d.height (j + 1)) (fun v' hv' => by
                have := hrestmem _ hv' hlt1
                rw [hrc, List.mem_cons] at this
                rcases this with h' | hq
                · simp only [Prod.mk.injEq] at h'; omega
                · have := hmax _ hq; simp at this; omega), mul_zero, add_zero]
            · intro p hp hle
              by_cases hpj : d.height j ≤ p.1
              · obtain ⟨r, hr, hr'⟩ := hreach p hp hpj; exact ⟨r, by omega, hr'⟩
              · have := hrestmem p hp (by omega)
                rw [hrc, List.mem_cons] at this
                rcases this with rfl | hq
                · simp only at hle; omega
                · have := hmax p hq; omega
          · -- above it: the run is doomed
            exact ⟨_, rfl, rfl, rfl, rfl, Or.inr ⟨(lh, v), rs', rfl, hhi⟩⟩
    · -- the doomed case
      subst hrest
      obtain ⟨lh, v⟩ := p0
      have hne : (lh == d.height (j + 1)) = false := by simp at hp0 ⊢; omega
      simp only [hne, Bool.false_eq_true, ite_false]
      exact ⟨_, rfl, rfl, rfl, rfl, Or.inr ⟨(lh, v), rs0, rfl, by simp at hp0 ⊢; omega⟩⟩
  -- after the loop
  generalize (forIn [:steps.size] (none, first.2, rs, d.L, i) (VQ.body d.L betas commits steps)).eval f
    = st at key h
  rcases key with ⟨h1, hlc, -, hgd⟩ | hq
  swap
  · simp [VQ.post, OI.brk, hq] at h
  have hRh : d.height d.R = 1 := by
    have := d.e_add_height hv le_rfl; unfold Run.Valid at hv; omega
  rw [← hR] at hlc hgd
  simp only [VQ.post, OI.brk, h1, hlc, hRh] at h
  have hlb : (1 != logBlowup) = false := rfl
  simp only [hlb, Bool.false_eq_true, ite_false] at h
  by_cases hemp : (!st.2.2.1.isEmpty) = true
  · rw [ite_eq_left hemp] at h; cases h
  rw [ite_eq_right hemp] at h
  have hemp' : st.2.2.1 = [] := by simpa using hemp
  have hfo : st.2.1 = folded := by
    have := Prog.eval_pure (α := Option EF3) f (some st.2.1)
    rw [this] at h; exact Option.some.inj h
  rcases hgd with ⟨hrest, hfo', hpass, hreach⟩ | ⟨p0, rs0, hrest, -⟩
  · refine ⟨hpass, hfo ▸ hfo', fun p hp => hreach p hp ?_⟩
    rw [hRh]
    by_contra hlt
    have : p ∈ (first :: rs).filter (fun p => decide (p.1 < d.height d.R)) :=
      List.mem_filter.2 ⟨hp, by simp; omega⟩
    rw [← hrest, hemp'] at this; cases this
  · rw [hemp'] at hrest; cases hrest

end Verifier.V4.Pcs
