import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Verifier.Proof.RS.Gap

/-!
# Reed–Solomon codes in the unique-decoding regime

The statements below are the interface the FRI soundness proof uses, and are proved here.

Everything is generic over a field `K` (the challenge field, with the evaluation domain
`D` a finite set of its points).  A word is a function `K → K` read on `D`; it is *close*
with agreement `A` when some polynomial of degree `< k` agrees with it on at least `A`
points of `D`, and the unique-decoding regime is `|D| + k < 2A`.

* `unique_decoding`: in that regime the agreeing polynomial is unique.
* `correlated_agreement_weighted`: the proximity gap for parametrized curves
  `u_z = Σ_{j ≤ l} z^j u_j`, with weights.  If more than `2·l·|D|` values `z` make `u_z`
  close (agreement `≥ A`, weight `≥ w`), then all of `u_0, …, u_l` agree with polynomials
  of degree `< k` on one common set of size `≥ A` and weight `≥ w`.  The unweighted
  statement is `μ ≡ 1`.  The weighted form is what the FRI query bound needs
  ([BCIKS20, §7]: without weights the query error degrades with the number of rounds).
* `deep_quotient`: a DEEP quotient that agrees with a polynomial makes the claimed value
  the value of a polynomial of degree `≤ k` that agrees with the word.
* `descend`: such a polynomial takes base-field values on many points only if its
  coefficients are in the base field.

## Proof route

`unique_decoding`, `deep_quotient` and `descend` are direct polynomial algebra
(`descend` interpolates over `F` and compares with `Polynomial.map`).

`correlated_agreement_weighted` reduces to `gap_core` (`Verifier.Proof.RS.Gap`), applied to
`U x = Σ_{j ≤ l} u_j(x) Z^j ∈ K[Z]` and one chosen decoded polynomial per good `z`.  That is
Berlekamp–Welch over `K[Z]` in Peterson–Gorenstein–Zierler form: the Hankel matrices of the
syndromes (`Verifier.Proof.RS.Hankel`, `Verifier.Proof.RS.Level`) give, outside `≤ l·e`
parameters, an exact error count and error locators `B_x(Z)` of degree `≤ l·r`; done twice
(the second time with the always-erroneous positions removed), a double count of
(error position, parameter) pairs forces the generic error count to `0`, so all surviving
words agree with their decoded polynomials on one set `S`, which contains the agreement set
(hence the size and weight) of a good `z`.  The argument needs more than
`l·|D| + 2·l·e` good parameters (`e = |D| - A`, `2e < |D|`), which the `2·l·|D|` of the
statement provides.

Reference: Ben-Sasson, Carmon, Ishai, Kopparty, Saraf, *Proximity Gaps for Reed–Solomon
Codes* (FOCS 2020; J. ACM 2023), the unique-decoding statements (§4–§5) and weighted
correlated agreement (§7); Haböck, *A summary on the FRI low degree test* (ePrint
2022/1216).
-/

namespace Verifier.RS

open Polynomial Finset

variable {K : Type*} [Field K] [DecidableEq K]

/-- The points of `D` where `f` and `g` agree. -/
def agreeSet (D : Finset K) (f g : K → K) : Finset K := D.filter fun x => f x = g x

/-- `f` agrees with some polynomial of degree `< k` on at least `A` points of `D`. -/
def AgreesWith (D : Finset K) (k A : ℕ) (f : K → K) : Prop :=
  ∃ p : K[X], p.degree < k ∧ A ≤ (agreeSet D f p.eval).card

/-- The curve `z ↦ Σ_{j ≤ l} z^j u_j`. -/
def curve (l : ℕ) (u : ℕ → K → K) (z : K) : K → K := fun x =>
  ∑ j ∈ range (l + 1), z ^ j * u j x

/-- **Unique decoding.** -/
theorem unique_decoding {D : Finset K} {k A : ℕ} (hA : D.card + k < 2 * A) {f : K → K}
    {p q : K[X]} (hp : p.degree < k) (hq : q.degree < k)
    (hpA : A ≤ (agreeSet D f p.eval).card) (hqA : A ≤ (agreeSet D f q.eval).card) :
    p = q := by
  have hunion : (agreeSet D f p.eval ∪ agreeSet D f q.eval).card ≤ D.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hui := card_union_add_card_inter (agreeSet D f p.eval) (agreeSet D f q.eval)
  have hks : k < (agreeSet D f p.eval ∩ agreeSet D f q.eval).card := by omega
  refine eq_of_degrees_lt_of_eval_finset_eq _ (hp.trans_le (by exact_mod_cast hks.le))
    (hq.trans_le (by exact_mod_cast hks.le)) fun x hx => ?_
  obtain ⟨hxp, hxq⟩ := mem_inter.1 hx
  exact ((mem_filter.1 hxp).2).symm.trans (mem_filter.1 hxq).2

open Classical in
/-- **Weighted correlated agreement for curves, unique-decoding regime.** -/
theorem correlated_agreement_weighted [Fintype K] (D : Finset K) (k A l : ℕ)
    (hA : D.card + k < 2 * A) (u : ℕ → K → K) (μ : K → ℚ) (hμ : ∀ x, 0 ≤ μ x ∧ μ x ≤ 1)
    (w : ℚ)
    (h : 2 * l * D.card < (univ.filter fun z : K => ∃ p : K[X], p.degree < k ∧
      A ≤ (agreeSet D (curve l u z) p.eval).card ∧
      w ≤ ∑ x ∈ agreeSet D (curve l u z) p.eval, μ x).card) :
    ∃ S ⊆ D, A ≤ S.card ∧ w ≤ ∑ x ∈ S, μ x ∧
      ∀ j ≤ l, ∃ p : K[X], p.degree < k ∧ ∀ x ∈ S, u j x = p.eval x := by
  classical
  -- the curve as a family of polynomials in the parameter
  let U : K → K[X] := fun x => ∑ j ∈ range (l + 1), C (u j x) * X ^ j
  have hU : ∀ x, (U x).natDegree ≤ l := fun x =>
    natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans
      (by rw [natDegree_X_pow]; exact Nat.lt_succ_iff.1 (mem_range.1 hj))
  have hUeval : ∀ x z, (U x).eval z = curve l u z x := fun x z => by
    simp only [U, curve, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hUcoeff : ∀ x, ∀ j ≤ l, (U x).coeff j = u j x := fun x j hj => by
    simp only [U, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [sum_eq_single j (fun b _ hb => by simp [Ne.symm hb])
      (fun h => absurd (mem_range.2 (Nat.lt_succ_of_le hj)) h)]
    simp
  -- a decoded polynomial for every good parameter
  let P : K → K[X] := fun z => if hz : ∃ p : K[X], p.degree < k ∧
      A ≤ (agreeSet D (curve l u z) p.eval).card ∧
      w ≤ ∑ x ∈ agreeSet D (curve l u z) p.eval, μ x then hz.choose else 0
  have hPspec : ∀ z, (∃ p : K[X], p.degree < k ∧
      A ≤ (agreeSet D (curve l u z) p.eval).card ∧
      w ≤ ∑ x ∈ agreeSet D (curve l u z) p.eval, μ x) → (P z).degree < k ∧
      A ≤ (agreeSet D (curve l u z) (P z).eval).card ∧
      w ≤ ∑ x ∈ agreeSet D (curve l u z) (P z).eval, μ x := fun z hz => by
    simp only [P, dite_eq_left hz]
    exact hz.choose_spec
  obtain ⟨z₀, hz₀⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) h)
  have hAD : A ≤ D.card :=
    (hPspec z₀ (mem_filter.1 hz₀).2).2.1.trans (card_le_card (filter_subset _ _))
  have hagreeEq : ∀ z, (D.filter fun x => (U x).eval z = (P z).eval x) =
      agreeSet D (curve l u z) (P z).eval := fun z => by
    ext x; simp only [agreeSet, mem_filter, hUeval]
  have hE : ∀ z, (∃ p : K[X], p.degree < k ∧
      A ≤ (agreeSet D (curve l u z) p.eval).card ∧
      w ≤ ∑ x ∈ agreeSet D (curve l u z) p.eval, μ x) →
      (errs D U (P z) z).card ≤ D.card - A := fun z hz => by
    have h1 : (D.filter fun x => (U x).eval z = (P z).eval x).card +
        (errs D U (P z) z).card = D.card := card_filter_add_card_filter_not _
    rw [hagreeEq] at h1
    have := (hPspec z hz).2.1
    omega
  have he : 2 * (D.card - A) + k < D.card := by omega
  obtain ⟨S, hSD, ⟨z, hz, hzS⟩, hcoef⟩ := gap_core D he U hU _ P
    (fun z hz => (hPspec z (mem_filter.1 hz).2).1) (fun z hz => hE z (mem_filter.1 hz).2) h
  rw [hagreeEq] at hzS
  have hzspec := hPspec z (mem_filter.1 hz).2
  refine ⟨S, hSD, hzspec.2.1.trans (card_le_card hzS),
    hzspec.2.2.trans (sum_le_sum_of_subset_of_nonneg hzS fun x _ _ => (hμ x).1), fun j hj => ?_⟩
  obtain ⟨p, hp, hpS⟩ := hcoef j
  exact ⟨p, hp, fun x hx => by rw [← hUcoeff x j hj]; exact hpS x hx⟩

/-- **The DEEP quotient.**  If `f = v − (z − x)·q` on `D` and `q` agrees with `p`
(`deg p < k`) on `S`, then `G = v − (z − X)·p` has degree `≤ k`, takes the value `v` at `z`,
and agrees with `f` on `S`. -/
theorem deep_quotient {D S : Finset K} (hS : S ⊆ D) {k : ℕ} {f q : K → K} {z v : K}
    (hf : ∀ x ∈ D, f x = v - (z - x) * q x) {p : K[X]} (hp : p.degree < k)
    (hpq : ∀ x ∈ S, q x = p.eval x) :
    (C v - (C z - X) * p).degree ≤ (k : WithBot ℕ) ∧ (C v - (C z - X) * p).eval z = v ∧
      ∀ x ∈ S, f x = (C v - (C z - X) * p).eval x := by
  refine ⟨?_, by simp, fun x hx => by rw [hf x (hS hx), hpq x hx]; simp⟩
  by_cases hp0 : p = 0
  · simp only [hp0, mul_zero, sub_zero]
    exact degree_C_le.trans (by exact_mod_cast Nat.zero_le k)
  · have hpk : p.natDegree < k := (natDegree_lt_iff_degree_lt hp0).2 hp
    have h1 : (C z - X : K[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; omega) natDegree_X_le)
    have h2 : ((C z - X) * p).natDegree ≤ k :=
      (natDegree_mul_le).trans (by omega)
    have h3 : (C v - (C z - X) * p).natDegree ≤ k :=
      (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; omega) h2)
    exact degree_le_of_natDegree_le h3

/-- **Descent to the base field.**  A polynomial over `K` of degree `≤ k` whose values on more
than `k` points of the base field `F` lie in `F` has its coefficients in `F`. -/
theorem descend {F : Type*} [Field F] [Algebra F K] {G : K[X]} {k : ℕ} (hG : G.degree ≤ k)
    (S : Finset F) (hS : k < S.card)
    (hval : ∀ x ∈ S, ∃ y : F, G.eval (algebraMap F K x) = algebraMap F K y) :
    ∃ G' : F[X], G = G'.map (algebraMap F K) ∧ G'.degree ≤ k := by
  classical
  choose! y hy using hval
  have hinj : Set.InjOn (id : F → F) S := Set.injOn_id _
  set G' := Lagrange.interpolate S id y with hG'_def
  have hG'deg : G'.degree < S.card := Lagrange.degree_interpolate_lt _ hinj
  have hmap : G = G'.map (algebraMap F K) := by
    refine eq_of_degrees_lt_of_eval_finset_eq (S.image (algebraMap F K)) ?_ ?_ fun t ht => ?_
    · rw [card_image_of_injective _ (algebraMap F K).injective]
      exact lt_of_le_of_lt hG (by exact_mod_cast hS)
    · rw [card_image_of_injective _ (algebraMap F K).injective, degree_map]
      exact hG'deg
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
      rw [hy x hx, eval_map, eval₂_at_apply]
      congr 1
      exact (Lagrange.eval_interpolate_at_node y hinj hx).symm
  refine ⟨G', hmap, ?_⟩
  rw [← degree_map G' (algebraMap F K), ← hmap]
  exact hG

end Verifier.RS
