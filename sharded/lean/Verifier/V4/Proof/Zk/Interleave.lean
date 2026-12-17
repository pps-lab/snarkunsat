import Verifier.Proof.Numeric.Lde
import Verifier.Proof.Numeric.TwoAdic
import Verifier.V4.Proof.Pcs.ColPoly

/-!
# Zero interleaving of the preprocessed columns (ZK)

Under the hiding PCS (`HidingFriPcs::commit_preprocessing`, `p3-fri 0.6.3 hiding_pcs.rs`) a
preprocessed matrix of height `n = 2^logH` is committed as follows: `with_zero_cols(w)` widens
every row by `w` zeros and the result is read back with width `w`, so the matrix `rows'` of
height `2n` has

  `rows'[2i] = rows[i]`,  `rows'[2i+1] = 0`  (`i < n`)

(`ZeroInterleaved`; the executable form is `interleaveZeroRows` in `V4/Exec/ZkCommit.lean`,
which this file does not import).  `rows'` is read as evaluations over the natural domain of
size `2n` and extended (`TwoAdicFriPcs::commit`, blowup `2`, coset `7·⟨ω_{logH+2}⟩`, rows
bit-reversed): the committed matrix is `ldeMatrix rows' w (logH + 1)` (`zkPreMatrix`).

## The correspondence of indices

* skeleton: row `i < n` of `rows` sits at `ω_logH^i` of `H = ⟨ω_logH⟩` (natural order);
* interleaved: row `j < 2n` of `rows'` sits at `ω_{logH+1}^j` of `H′ = ⟨ω_{logH+1}⟩`;
  so row `2i` (= row `i` of `rows`) sits at `ω_{logH+1}^{2i} = ω_logH^i` (`ωF_succ_pow_two_mul`),
  the same point of `H` as in the skeleton, and the zero rows `2i+1` sit on the other coset
  `ω_{logH+1}·H`;
* LDE: row `m < 4n` of `ldeMatrix rows' w (logH+1)` holds the values at
  `7 · ω_{logH+2}^{reverseBits m (logH+2)}` (`ldeMatrix_spec` with `logN = logH + 1`).
* In ZK `degree_bits` terms: `db_ext = logH + 1` (`zkInputDb`, `zkRangeDb = 21`), trace height
  `2^(db_ext−1) = n`, interpolants of degree `< 2^db_ext = 2n`, LDE log-height `db_ext + 1`.

Note that the LDE lives on the coset `7·⟨ω_{logH+2}⟩`, which misses `H`: the statement "on `H`
the LDE gives the original rows" is a statement about the **polynomial** the LDE evaluates.

## What is proved

* `interleavePoly_eval_root`: for the skeleton interpolant `P` (degree `< n`),
  `interleavePoly logH P = (1 + X^n)/2 · P` takes on `H′` exactly the interleaved values
  (since `(ω_{logH+1}^j)^n = (−1)^j`); `degree_interleavePoly_lt`: its degree is `< 2n`.
  Hence (`interleave_interp`, `interleave_interp_unique`) it is **the** interpolant of the
  interleaved column on `H′`.
* `eval_H_of_interleaved`: **any** function (polynomial) taking the interleaved values on `H′`
  takes the skeleton's values on `H` — the interleaved column's interpolant restricted to `H` is
  the skeleton column (`interleavePoly_eval_H`: it agrees with `P` on `H`).
* `ldeMatrix_interleave_spec`: entry `c` of row `m` of `ldeMatrix rows' w (logH+1)` is
  `(interleavePoly logH (P c))(7·ω_{logH+2}^{reverseBits m (logH+2)})`.
* `honest_col_interleaved`: the PCS form: a column
  committed (at LDE log-height `logH + 2`) as the honest LDE of a zero-interleaved matrix has a
  committed polynomial (`colPoly`, degree `≤ 2^(logH+1)`) that takes the skeleton's values on `H`.
  (Salted rows are not handled here: `hrows` has `honest_col`'s unsalted form.)
-/

namespace Verifier.V4.Zk

open Soundness.Model Finset Polynomial Verifier.Numeric

/-! ## The interleaving, abstractly -/

/-- `rows'` is the zero interleaving of the first `2^logN` rows of `rows` in the columns
`< width`: row `2i` of `rows'` is row `i` of `rows`, row `2i + 1` is zero. -/
def ZeroInterleaved (rows rows' : Array (Array FE)) (width logN : ℕ) : Prop :=
  ∀ c < width, ∀ i < 2 ^ logN,
    ((rows'.getD (2 * i) #[]).getD c FE.zero).toF = ((rows.getD i #[]).getD c FE.zero).toF ∧
    ((rows'.getD (2 * i + 1) #[]).getD c FE.zero).toF = 0

/-! ## Roots of unity -/

/-- The even powers of `ω_{logN+1}` are the powers of `ω_logN`. -/
theorem ωF_succ_pow_two_mul {logN : ℕ} (h : logN < 32) (i : ℕ) :
    ωF (logN + 1) ^ (2 * i) = ωF logN ^ i := by
  rw [pow_mul, ωF_succ_sq h]

/-- `ω_{logN+1}^(2^logN) = −1`. -/
theorem ωF_succ_pow_half {logN : ℕ} (h : logN < 32) : ωF (logN + 1) ^ 2 ^ logN = -1 := by
  have := ωF_pow_half (n := logN + 1) (by omega) (by omega)
  rwa [Nat.add_sub_cancel] at this

/-- `(ω_{logN+1}^j)^(2^logN) = (−1)^j`. -/
theorem ωF_succ_pow_pow_half {logN : ℕ} (h : logN < 32) (j : ℕ) :
    (ωF (logN + 1) ^ j) ^ 2 ^ logN = (-1) ^ j := by
  rw [← pow_mul, mul_comm, pow_mul, ωF_succ_pow_half h]

/-- `2 ≠ 0` in the base field. -/
theorem two_ne_zero_Fp : (2 : Fp) ≠ 0 := by
  have h : ((2 : ℕ) : Fp) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hle : goldilocks ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    unfold goldilocks at hle; omega
  exact_mod_cast h

/-! ## The interpolant of an interleaved column -/

/-- The interpolant of the zero interleaving of a column with interpolant `P` (on `⟨ω_logN⟩`):
`(1 + X^(2^logN)) / 2 · P`. -/
noncomputable def interleavePoly (logN : ℕ) (P : Fp[X]) : Fp[X] :=
  C (2 : Fp)⁻¹ * (1 + X ^ 2 ^ logN) * P

/-- `interleavePoly logN P` at `x` is `(1 + x^(2^logN))/2 · P(x)`. -/
theorem eval_interleavePoly (logN : ℕ) (P : Fp[X]) (x : Fp) :
    (interleavePoly logN P).eval x = 2⁻¹ * (1 + x ^ 2 ^ logN) * P.eval x := by
  simp [interleavePoly]

/-- `interleavePoly logN P` has degree `< 2^(logN+1)` when `P` has degree `< 2^logN`. -/
theorem degree_interleavePoly_lt {logN : ℕ} {P : Fp[X]} (hP : P.degree < 2 ^ logN) :
    (interleavePoly logN P).degree < 2 ^ (logN + 1) := by
  have hPn : P.natDegree < 2 ^ logN := by
    by_cases h0 : P = 0
    · rw [h0, natDegree_zero]; positivity
    · exact (natDegree_lt_iff_degree_lt h0).mpr hP
  have h1 : (1 + X ^ 2 ^ logN : Fp[X]).natDegree ≤ 2 ^ logN :=
    (natDegree_add_le _ _).trans (max_le (by rw [natDegree_one]; positivity)
      (natDegree_X_pow_le _))
  have hn : (interleavePoly logN P).natDegree < 2 ^ (logN + 1) := by
    unfold interleavePoly
    refine lt_of_le_of_lt (natDegree_mul_le) ?_
    have := (natDegree_C_mul_le (2 : Fp)⁻¹ (1 + X ^ 2 ^ logN : Fp[X])).trans h1
    rw [pow_succ]; omega
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hn)

/-- **The interleaved values on `H′`.**  If `P` takes the values `col i` on `ω_logN^i`
(`i < 2^logN`), then `interleavePoly logN P` takes on `ω_{logN+1}^j` (`j < 2^(logN+1)`) the
value `col (j/2)` for even `j` and `0` for odd `j`. -/
theorem interleavePoly_eval_root {logN : ℕ} (h : logN < 32) {P : Fp[X]} {col : ℕ → Fp}
    (hP : ∀ i < 2 ^ logN, P.eval (ωF logN ^ i) = col i) {j : ℕ} (hj : j < 2 ^ (logN + 1)) :
    (interleavePoly logN P).eval (ωF (logN + 1) ^ j) = if j % 2 = 0 then col (j / 2) else 0 := by
  rw [eval_interleavePoly, ωF_succ_pow_pow_half h]
  have hj2 : j / 2 < 2 ^ logN := by rw [pow_succ] at hj; omega
  split_ifs with he
  · have hj' : j = 2 * (j / 2) := by omega
    have hev : Even j := Nat.even_iff.mpr he
    rw [hev.neg_one_pow, hj', ωF_succ_pow_two_mul h, ← hj', hP _ hj2,
      show (1 + 1 : Fp) = 2 by norm_num, inv_mul_cancel₀ two_ne_zero_Fp, one_mul]
  · have hod : Odd j := Nat.odd_iff.mpr (by omega)
    rw [hod.neg_one_pow, add_neg_cancel, mul_zero, zero_mul]

/-- `interleavePoly logN P` agrees with `P` on `H = ⟨ω_logN⟩`. -/
theorem interleavePoly_eval_H {logN : ℕ} (h : logN < 32) (P : Fp[X]) (i : ℕ) :
    (interleavePoly logN P).eval (ωF logN ^ i) = P.eval (ωF logN ^ i) := by
  rw [eval_interleavePoly, ← ωF_succ_pow_two_mul h, ωF_succ_pow_pow_half h, pow_mul,
    neg_one_sq, one_pow, show (1 + 1 : Fp) = 2 by norm_num, inv_mul_cancel₀ two_ne_zero_Fp,
    one_mul]

/-! ## Matrices -/

section Matrix

variable {rows rows' : Array (Array FE)} {width logN : ℕ}

/-- **The interpolant of an interleaved column.**  If `P c` interpolates column `c` of `rows`
on `⟨ω_logN⟩` and `rows'` is the zero interleaving of `rows`, then `interleavePoly logN (P c)`
(degree `< 2^(logN+1)`, `degree_interleavePoly_lt`) interpolates column `c` of `rows'` on
`⟨ω_{logN+1}⟩`, point `ω_{logN+1}^j` carrying row `j`. -/
theorem interleave_interp (h : logN < 32) (hI : ZeroInterleaved rows rows' width logN)
    (P : ℕ → Fp[X])
    (hP : ∀ c < width, ∀ i < 2 ^ logN,
      (P c).eval (ωF logN ^ i) = ((rows.getD i #[]).getD c FE.zero).toF) :
    ∀ c < width, ∀ j < 2 ^ (logN + 1),
      (interleavePoly logN (P c)).eval (ωF (logN + 1) ^ j) =
        ((rows'.getD j #[]).getD c FE.zero).toF := by
  intro c hc j hj
  rw [interleavePoly_eval_root h (hP c hc) hj]
  have hj2 : j / 2 < 2 ^ logN := by rw [pow_succ] at hj; omega
  obtain ⟨he, ho⟩ := hI c hc (j / 2) hj2
  split_ifs with h2
  · rw [← he, ← show j = 2 * (j / 2) by omega]
  · rw [show j = 2 * (j / 2) + 1 by omega, ho]

/-- **Uniqueness**: the interpolant (degree `< 2^(logN+1)`) of column `c` of the interleaved
matrix on `⟨ω_{logN+1}⟩` is `interleavePoly logN (P c)`. -/
theorem interleave_interp_unique (h : logN < 32) (hI : ZeroInterleaved rows rows' width logN)
    (P : ℕ → Fp[X]) (hdeg : ∀ c < width, (P c).degree < 2 ^ logN)
    (hP : ∀ c < width, ∀ i < 2 ^ logN,
      (P c).eval (ωF logN ^ i) = ((rows.getD i #[]).getD c FE.zero).toF)
    {c : ℕ} (hc : c < width) {Q : Fp[X]} (hQd : Q.degree < 2 ^ (logN + 1))
    (hQ : ∀ j < 2 ^ (logN + 1), Q.eval (ωF (logN + 1) ^ j) =
      ((rows'.getD j #[]).getD c FE.zero).toF) :
    Q = interleavePoly logN (P c) :=
  eq_of_eval_ωF (by omega) hQd (degree_interleavePoly_lt (hdeg c hc)) fun j hj => by
    rw [hQ j hj, interleave_interp h hI P hP c hc j hj]

/-- **Restriction to `H`.**  Any polynomial taking the interleaved column's values on
`⟨ω_{logN+1}⟩` takes the original column's values on `H = ⟨ω_logN⟩`: `ω_logN^i =
ω_{logN+1}^{2i}` carries row `2i` of `rows'`, which is row `i` of `rows`. -/
theorem eval_H_of_interleaved (h : logN < 32) (hI : ZeroInterleaved rows rows' width logN)
    {c : ℕ} (hc : c < width) {Q : Fp[X]}
    (hQ : ∀ j < 2 ^ (logN + 1), Q.eval (ωF (logN + 1) ^ j) =
      ((rows'.getD j #[]).getD c FE.zero).toF) :
    ∀ i < 2 ^ logN, Q.eval (ωF logN ^ i) = ((rows.getD i #[]).getD c FE.zero).toF := by
  intro i hi
  rw [← ωF_succ_pow_two_mul h, hQ (2 * i) (by rw [pow_succ]; omega)]
  exact (hI c hc i hi).1

/-- **The LDE of an interleaved matrix.**  If `P c` (degree `< 2^logN`) interpolates column `c`
of `rows` on `⟨ω_logN⟩` and `rows'` is the zero interleaving of `rows`, then row `m` of
`ldeMatrix rows' width (logN+1)` (height `2^(logN+2)`) has `width` entries, entry `c` being
`(interleavePoly logN (P c))(7 · ω_{logN+2}^(reverseBits m (logN+2)))` — the evaluation of a
polynomial of degree `< 2^(logN+1)` that agrees with `P c` on `H` (`interleavePoly_eval_H`). -/
theorem ldeMatrix_interleave_spec (h : logN + 1 < 32) (hI : ZeroInterleaved rows rows' width logN)
    (P : ℕ → Fp[X]) (hdeg : ∀ c < width, (P c).degree < 2 ^ logN)
    (hP : ∀ c < width, ∀ i < 2 ^ logN,
      (P c).eval (ωF logN ^ i) = ((rows.getD i #[]).getD c FE.zero).toF) :
    (ldeMatrix rows' width (logN + 1)).size = 2 ^ (logN + 2) ∧ ∀ m < 2 ^ (logN + 2),
      ((ldeMatrix rows' width (logN + 1)).getD m #[]).size = width ∧ ∀ c < width,
        (((ldeMatrix rows' width (logN + 1)).getD m #[]).getD c FE.zero).toF =
          (interleavePoly logN (P c)).eval (7 * ωF (logN + 2) ^ reverseBits m (logN + 2)) :=
  ldeMatrix_spec rows' width h (fun c => interleavePoly logN (P c))
    (fun c hc => degree_interleavePoly_lt (hdeg c hc))
    (interleave_interp (by omega) hI P hP)

/-- The LDE of an interleaved matrix evaluates, column by column, a polynomial of degree
`< 2^(logN+1)` that takes the original column's values on `H`. -/
theorem exists_ldePoly_interleave (h : logN + 1 < 32) (hI : ZeroInterleaved rows rows' width logN)
    {c : ℕ} (hc : c < width) :
    ∃ Q : Fp[X], Q.degree < 2 ^ (logN + 1) ∧
      (∀ i < 2 ^ logN, Q.eval (ωF logN ^ i) = ((rows.getD i #[]).getD c FE.zero).toF) ∧
      ∀ m < 2 ^ (logN + 2),
        (((ldeMatrix rows' width (logN + 1)).getD m #[]).getD c FE.zero).toF =
          Q.eval (7 * ωF (logN + 2) ^ reverseBits m (logN + 2)) := by
  have hex : ∀ c, ∃ P : Fp[X], P.degree < 2 ^ logN ∧ ∀ i < 2 ^ logN,
      P.eval (ωF logN ^ i) = ((rows.getD i #[]).getD c FE.zero).toF := by
    intro c
    obtain ⟨P, hPd, hPe⟩ := exists_interp (rows.map fun r => r.getD c FE.zero) (logN := logN)
      (by omega)
    exact ⟨P, hPd, fun i hi => by rw [hPe i hi, ldeMatrix_column]⟩
  choose P hPd hPe using hex
  obtain ⟨-, hl⟩ := ldeMatrix_interleave_spec h hI P (fun c _ => hPd c) (fun c _ => hPe c)
  refine ⟨interleavePoly logN (P c), degree_interleavePoly_lt (hPd c), fun i hi => ?_,
    fun m hm => (hl m hm).2 c hc⟩
  rw [interleavePoly_eval_H (by omega), hPe c i hi]

end Matrix

/-! ## The PCS form -/

open Verifier.Fri Verifier.V4.Fri Verifier.V4.Pcs in
/-- **A column committed as the honest LDE of a zero-interleaved matrix.**  If the committed
rows of `(t.a, t.b)` at LDE log-height `logH + 2` are `ldeMatrix rows' width (logH + 1)` for the
zero interleaving `rows'` of `rows` (height `2^logH`), the committed polynomial of column `t.c`
(degree `≤ 2^(logH+1)`) takes the skeleton's values on `H = ⟨ω_logH⟩`.  This is `honest_col`
at `logN = logH + 1` followed by `eval_H_of_interleaved`. -/
theorem honest_col_interleaved {rounds : List RoundClaim} {C : Committed} {P : Pcs K3}
    (hop : P.op = openingsOf rounds C) (hs : P.shift = ι3 7) (hclose : Close P) {logH : ℕ}
    (hlog : logH + 1 < 32) (hh : logH + 2 ∈ P.H) {t : Term} (ht : t ∈ termsAt rounds (logH + 2))
    {rows rows' : Array (Array FE)} {width : ℕ} (hc : t.c < width)
    (hI : ZeroInterleaved rows rows' width logH)
    (hrows : ∀ m < 2 ^ (logH + 2),
      C.input t.a t.b m = Pcs.rowF ((ldeMatrix rows' width (logH + 1)).getD m #[])) :
    ∀ i < 2 ^ logH, (colPoly rounds C P (logH + 2) t.a t.b t.c).eval (ωF logH ^ i) =
      ((rows.getD i #[]).getD t.c FE.zero).toF :=
  eval_H_of_interleaved (by omega) hI hc
    (honest_col (logN := logH + 1) hop hs hclose hlog hh ht hc hrows)

end Verifier.V4.Zk
