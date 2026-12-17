import Verifier.Proof.Fri.Fold

/-!
# The FRI query phase, deterministically

A `Run` fixes everything the prover committed to in the commit phase: the log-size `L` of
the largest domain (`logMax`), the number of folding rounds `R`, the log-arity `la r` of each
round, the committed layer functions `g r` (commitment `r` holds `g r` on `H_{height r}`,
in fiber rows), the folding challenges `beta r`, the final constant `final`, and the reduced
opening `input h` of each log-height `h` (zero where nothing is opened), all in unshifted
coordinates.  The **layers** are the values the verifier computes along a query:

* `layer 0 = input L` (the reduced opening at the largest height);
* `layer (r+1) = fold_{β_r}(g r) + β_r^{2^{la r}} · input (height (r+1))`.

A top point `x ∈ H_L` (the point of a query index) **passes** (`Pass`) when for every round
`g r = layer r` at `x^{2^{e r}}` (the committed value at the queried point is the value folded
so far) and `layer R = final` at the end.

**Theorem** (`layer_agrees`, `input_agrees`).  Let `P ⊆ H_L` be a set of passing points with
`|P| > 3/4 · 2^L`, and let every `β_r` be good (`BetaGood`: not in the bad set of its folding
curve, `Fri/Curve.lean`).  Then at every round `r ≤ R`:

* the layer agrees with a polynomial of degree `< 2^{height r}/2` on the image `T r` of `P`;
* the reduced opening rolled in at that height agrees with a polynomial of degree
  `< 2^{height r}/2` on `T r`, which has more than `3/4 · 2^{height r}` points.

The proof goes from the last round up.  At the bottom the final layer equals the constant on
`T R`.  If `layer (r+1)` agrees with a codeword on `T (r+1)` (more than `3/4` of its domain),
then, `β_r` being good, the whole agreement set lies in a set where the fiber coefficients of
`g r` and the rolled-in opening jointly agree with codewords; lifting through the fold, `g r`
agrees with a codeword above it, and on the passing points `g r = layer r`.  No weights are
needed: the passing set itself is carried from round to round, which is the sharp form of the
weighted argument of [BCIKS20, §8].
-/

namespace Verifier.Fri

open Polynomial Finset Verifier.RS

variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- Choose the component polynomials of a joint agreement. -/
theorem JointAgree.choose {S : Finset K} {k l : ℕ} {u : ℕ → K → K}
    (h : JointAgree S k l u) :
    ∃ P : ℕ → K[X], ∀ j ≤ l, (P j).degree < k ∧ ∀ y ∈ S, u j y = (P j).eval y := by
  have h' : ∀ j, ∃ P : K[X], j ≤ l → P.degree < k ∧ ∀ y ∈ S, u j y = P.eval y := by
    intro j
    by_cases hj : j ≤ l
    · obtain ⟨P, hP⟩ := h j hj; exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose P hP using h'
  exact ⟨P, hP⟩

/-- The commit phase of one FRI run, every committed object fixed. -/
structure Run (K : Type*) where
  /-- `log₂` of the largest domain (`logMax`). -/
  L : ℕ
  /-- The number of folding rounds (commit-phase commitments). -/
  R : ℕ
  /-- The log-arity of each round. -/
  la : ℕ → ℕ
  /-- The function committed in round `r`, on `H_{height r}` (unshifted coordinates). -/
  g : ℕ → K → K
  /-- The folding challenges. -/
  beta : ℕ → K
  /-- The final (constant) polynomial. -/
  final : K
  /-- The reduced opening of each log-height, unshifted (`y ↦ ro_h(7·y)`); zero where none. -/
  input : ℕ → K → K

namespace Run

variable (d : Run K)

/-- `log₂` of the folding factor before round `r`. -/
def e (r : ℕ) : ℕ := ∑ t ∈ range r, d.la t

/-- The log-size of the domain of round `r`. -/
def height (r : ℕ) : ℕ := d.L - d.e r

/-- The heights end at `logBlowup = 1`. -/
def Valid : Prop := d.e d.R + 1 = d.L

/-- The values computed along a query: the folded-so-far function of round `r`. -/
noncomputable def layer : ℕ → K → K
  | 0 => d.input d.L
  | r + 1 => fun y => fold (d.g r) (d.height r) (d.la r) (d.beta r) y +
      d.beta r ^ 2 ^ d.la r * d.input (d.height (r + 1)) y

/-- All query checks pass at the top point `x`. -/
def Pass (x : K) : Prop :=
  (∀ r < d.R, d.g r (x ^ 2 ^ d.e r) = d.layer r (x ^ 2 ^ d.e r)) ∧
    d.layer d.R (x ^ 2 ^ d.e d.R) = d.final

/-- The components of round `r`'s folding curve. -/
noncomputable def roundComps (r : ℕ) : ℕ → K → K :=
  foldComps (d.g r) (d.height r) (d.la r) (d.input (d.height (r + 1)))

/-- `β_r` is not a bad challenge of its folding curve. -/
def BetaGood (r : ℕ) : Prop :=
  ¬ CurveBad (dom (d.height (r + 1))) (2 ^ d.height (r + 1) / 2) (2 ^ d.la r)
    (d.roundComps r) (d.beta r)

/-- The points of round `r` above which some point of `P` lies. -/
noncomputable def img (P : Finset K) (r : ℕ) : Finset K := P.image fun x => x ^ 2 ^ d.e r

omit [Field K] [DecidableEq K] in
theorem e_succ (r : ℕ) : d.e (r + 1) = d.e r + d.la r := sum_range_succ _ _

omit [Field K] [DecidableEq K] in
theorem e_mono {r r' : ℕ} (h : r ≤ r') : d.e r ≤ d.e r' :=
  sum_le_sum_of_subset (range_subset_range.2 h)

omit [Field K] [DecidableEq K] in
theorem e_add_height {r : ℕ} (hv : d.Valid) (hr : r ≤ d.R) :
    d.height r + d.e r = d.L ∧ 1 ≤ d.height r := by
  have := d.e_mono hr
  unfold Valid at hv; unfold height; omega

omit [Field K] [DecidableEq K] in
theorem height_succ {r : ℕ} (hv : d.Valid) (hr : r < d.R) :
    d.height r = d.height (r + 1) + d.la r := by
  obtain ⟨h1, -⟩ := d.e_add_height hv ((by omega : r + 1 ≤ d.R))
  have h2 := d.e_succ r
  have h3 := d.e_mono (Nat.le_of_lt_succ (Nat.lt_succ_of_lt hr))
  unfold height at *; omega

omit [Field K] [DecidableEq K] in
theorem height_zero : d.height 0 = d.L := by simp [height, e]

theorem layer_succ_eq_curve (r : ℕ) (y : K) :
    d.layer (r + 1) y = curve (2 ^ d.la r) (d.roundComps r) (d.beta r) y :=
  fold_add_eq_curve _ _ _ _ _ _

omit [DecidableEq K] in
theorem pow_e_succ (r : ℕ) (x : K) :
    (x ^ 2 ^ d.e r) ^ 2 ^ d.la r = x ^ 2 ^ d.e (r + 1) := by
  rw [← pow_mul, ← pow_add, d.e_succ]

theorem img_subset_dom {P : Finset K} (hv : d.Valid) (hP : P ⊆ dom d.L) {r : ℕ}
    (hr : r ≤ d.R) : d.img P r ⊆ dom (d.height r) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  have hx' := hP hx
  rw [← (d.e_add_height hv hr).1] at hx'
  exact pow_mem_dom hx'

theorem card_img {P : Finset K} (hv : d.Valid) {r : ℕ} (hr : r ≤ d.R)
    (hbig : 3 * 2 ^ d.L < 4 * P.card) : 3 * 2 ^ d.height r < 4 * (d.img P r).card := by
  have h1 := card_le_mul_card_image_pow P (d.e r)
  have h2 : 2 ^ d.L = 2 ^ d.height r * 2 ^ d.e r := by
    rw [← pow_add, (d.e_add_height hv hr).1]
  rw [h2] at hbig
  have h3 : 0 < 2 ^ d.e r := by positivity
  have : 3 * 2 ^ d.height r * 2 ^ d.e r < 4 * (d.img P r).card * 2 ^ d.e r := by
    calc 3 * 2 ^ d.height r * 2 ^ d.e r = 3 * (2 ^ d.height r * 2 ^ d.e r) := by ring
      _ < 4 * P.card := hbig
      _ ≤ 4 * (2 ^ d.e r * (d.img P r).card) := Nat.mul_le_mul_left _ h1
      _ = 4 * (d.img P r).card * 2 ^ d.e r := by ring
  exact Nat.lt_of_mul_lt_mul_right this

/-- `a · (2^{h'}/2) = 2^{h'+la}/2` for `h' ≥ 1`. -/
theorem two_pow_mul_half {h' la : ℕ} (h : 1 ≤ h') :
    2 ^ la * (2 ^ h' / 2) = 2 ^ (h' + la) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, h' = m + 1 := ⟨h' - 1, by omega⟩
  rw [show m + 1 + la = (m + la) + 1 by omega, pow_succ, pow_succ, Nat.mul_div_cancel _ two_pos,
    Nat.mul_div_cancel _ two_pos, pow_add, mul_comm]

/-! ## One round -/

variable {d}

/-- **One round.**  If `layer (r+1)` agrees with a codeword on the image of the passing set,
and `β_r` is good, then the components of round `r` jointly agree with codewords on a set
containing that image. -/
theorem round_joint {P : Finset K} (hv : d.Valid) (hP : P ⊆ dom d.L)
    (hbig : 3 * 2 ^ d.L < 4 * P.card) {r : ℕ} (hr : r < d.R) (hβ : d.BetaGood r)
    {Q : K[X]} (hQ : Q.degree < (2 ^ d.height (r + 1) / 2 : ℕ))
    (hagree : ∀ x ∈ P, d.layer (r + 1) (x ^ 2 ^ d.e (r + 1)) = Q.eval (x ^ 2 ^ d.e (r + 1))) :
    ∃ S, d.img P (r + 1) ⊆ S ∧ S ⊆ dom (d.height (r + 1)) ∧
      JointAgree S (2 ^ d.height (r + 1) / 2) (2 ^ d.la r) (d.roundComps r) := by
  set D : Finset K := dom (d.height (r + 1))
  set A := agreeSet D (curve (2 ^ d.la r) (d.roundComps r) (d.beta r)) Q.eval with hA
  have hTD := d.img_subset_dom hv hP ((by omega : r + 1 ≤ d.R))
  have hTA : d.img P (r + 1) ⊆ A := by
    intro y hy
    refine mem_filter.2 ⟨hTD hy, ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [← d.layer_succ_eq_curve]; exact hagree x hx
  have key : D.card + 2 ^ d.height (r + 1) / 2 < 2 * A.card := by
    have h1 : D.card ≤ 2 ^ d.height (r + 1) := card_dom_le _
    have h2 : (d.img P (r + 1)).card ≤ A.card := card_le_card hTA
    have h3 := d.card_img hv (r := r + 1) (by omega) hbig
    omega
  obtain ⟨S, hAS, hSD, hS⟩ := jointAgree_of_not_curveBad hβ hQ key
  exact ⟨S, hTA.trans hAS, hSD, hS⟩

/-- **Lifting a round**: `layer r` agrees with a codeword on the passing points. -/
theorem layer_step {P : Finset K} (hv : d.Valid) (hP : P ⊆ dom d.L)
    (hpass : ∀ x ∈ P, d.Pass x) {r : ℕ} (hr : r < d.R) {S : Finset K}
    (hTS : d.img P (r + 1) ⊆ S)
    (hS : JointAgree S (2 ^ d.height (r + 1) / 2) (2 ^ d.la r) (d.roundComps r)) :
    ∃ Q : K[X], Q.degree < (2 ^ d.height r / 2 : ℕ) ∧
      ∀ x ∈ P, d.layer r (x ^ 2 ^ d.e r) = Q.eval (x ^ 2 ^ d.e r) := by
  obtain ⟨Pj, hPj⟩ := JointAgree.choose hS
  refine ⟨liftPoly (2 ^ d.la r) Pj, ?_, fun x hx => ?_⟩
  · have := degree_liftPoly_lt (a := 2 ^ d.la r) (P := Pj)
      fun j hj => (hPj j (le_of_lt hj)).1
    rwa [two_pow_mul_half (d.e_add_height hv ((by omega : r + 1 ≤ d.R))).2,
      ← d.height_succ hv hr] at this
  · have hy : x ^ 2 ^ d.e r ∈ dom (d.height r) := by
      have hx' := hP hx
      rw [← (d.e_add_height hv (le_of_lt hr)).1] at hx'
      exact pow_mem_dom hx'
    have hyS : (x ^ 2 ^ d.e r) ^ 2 ^ d.la r ∈ S := by
      rw [d.pow_e_succ]; exact hTS (mem_image_of_mem _ hx)
    rw [← (hpass x hx).1 r hr]
    refine eq_eval_liftPoly (fun j hj y' hy' => ?_) hy hyS
    have := (hPj j (le_of_lt hj)).2 y' hy'
    rwa [roundComps, foldComps, ite_eq_left hj] at this

/-! ## The theorem -/

/-- **Every layer agrees with a codeword on the passing points** (unique decoding, good
`β`s, more than `3/4` of the top domain passing). -/
theorem layer_agrees {P : Finset K} (hv : d.Valid) (hβ : ∀ r < d.R, d.BetaGood r)
    (hP : P ⊆ dom d.L) (hpass : ∀ x ∈ P, d.Pass x) (hbig : 3 * 2 ^ d.L < 4 * P.card)
    {r : ℕ} (hr : r ≤ d.R) :
    ∃ Q : K[X], Q.degree < (2 ^ d.height r / 2 : ℕ) ∧
      ∀ x ∈ P, d.layer r (x ^ 2 ^ d.e r) = Q.eval (x ^ 2 ^ d.e r) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = d.R - j := ⟨d.R - r, by omega⟩
  clear hr
  induction j with
  | zero =>
    refine ⟨C d.final, ?_, fun x hx => by rw [eval_C, Nat.sub_zero]; exact (hpass x hx).2⟩
    have h1 : d.height (d.R - 0) = 1 := by
      have := d.e_add_height hv (le_refl d.R); unfold Valid at hv; simp only [Nat.sub_zero]
      omega
    rw [h1]
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  | succ j ih =>
    by_cases hj : d.R ≤ j
    · rw [show d.R - (j + 1) = d.R - j by omega]; exact ih
    have hr : d.R - (j + 1) < d.R := by omega
    have hr1 : d.R - (j + 1) + 1 = d.R - j := by omega
    obtain ⟨Q, hQ, hagree⟩ := ih
    rw [← hr1] at hQ hagree
    obtain ⟨S, hTS, -, hS⟩ := round_joint hv hP hbig hr (hβ _ hr) hQ hagree
    exact layer_step hv hP hpass hr hTS hS

/-- **Every rolled-in reduced opening agrees with a codeword on the passing points**, which
make up more than `3/4` of its domain. -/
theorem input_agrees {P : Finset K} (hv : d.Valid) (hβ : ∀ r < d.R, d.BetaGood r)
    (hP : P ⊆ dom d.L) (hpass : ∀ x ∈ P, d.Pass x) (hbig : 3 * 2 ^ d.L < 4 * P.card)
    {r : ℕ} (hr : r ≤ d.R) :
    d.img P r ⊆ dom (d.height r) ∧ 3 * 2 ^ d.height r < 4 * (d.img P r).card ∧
      ∃ Q : K[X], Q.degree < (2 ^ d.height r / 2 : ℕ) ∧
        ∀ y ∈ d.img P r, d.input (d.height r) y = Q.eval y := by
  refine ⟨d.img_subset_dom hv hP hr, d.card_img hv hr hbig, ?_⟩
  cases r with
  | zero =>
    obtain ⟨Q, hQ, hagree⟩ := layer_agrees hv hβ hP hpass hbig hr
    refine ⟨Q, hQ, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [d.height_zero]; exact hagree x hx
  | succ r =>
    obtain ⟨Q, hQ, hagree⟩ := layer_agrees hv hβ hP hpass hbig hr
    obtain ⟨S, hTS, -, hS⟩ := round_joint hv hP hbig hr (hβ _ hr) hQ hagree
    obtain ⟨Q', hQ', hS'⟩ := hS (2 ^ d.la r) le_rfl
    refine ⟨Q', hQ', fun y hy => ?_⟩
    have := hS' y (hTS hy)
    rwa [roundComps, foldComps, ite_eq_right (lt_irrefl _)] at this

end Run

end Verifier.Fri
