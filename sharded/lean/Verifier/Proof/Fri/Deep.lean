import Verifier.Proof.Fri.Query

/-!
# Openings: batching by `α` and the DEEP quotients

The opening claims of one PCS check, grouped by log-height `h` of the LDE domain
`s·H_h` (`s = 7`): `m h` terms, term `k` being column `col h k` (the committed values, a
function of the actual point `x ∈ s·H_h`) opened at `z h k` with claimed value `v h k`.  Terms
are numbered in the order of `openInput` (commitment, matrix, point, column), each height
counting from `0` (each height's power of `α` starts at `1`).

* `quot`: the DEEP quotient `(v − f(x))·(z − x)⁻¹` that `openInput` accumulates;
* `batched`: the reduced opening of height `h`, unshifted: `y ↦ Σ_{k<m_h} α^k q_{h,k}(s·y)`,
  a point of the curve `fam` (`batched_eq_curve`);
* `alphaBadSet`: the union over the opened heights of the bad sets of these curves, at most
  `Σ_h 2·m_h·2^h` challenges (`card_alphaBadSet_le`);
* `famClose_of_alpha`: for a good `α`, a close batched opening makes every quotient of its
  family close on the same set;
* `deep_open`, `deep_unique`, `deep_descend`: the consequences for the columns — a polynomial
  `G` of degree `≤ 2^h/2` with `G(z) = v` agreeing with the column on that set; unique (so
  two opening points of a column give the same `G`); with base-field coefficients when the
  column takes base-field values there.
-/

namespace Verifier.Fri

open Polynomial Finset Verifier.RS

variable {K : Type*} [Field K] [DecidableEq K]

/-- The opening claims of one PCS check, by log-height. -/
structure Openings (K : Type*) where
  /-- The number of (column, point) terms of height `h`. -/
  m : ℕ → ℕ
  /-- The committed column of term `k` of height `h`, at the actual point. -/
  col : ℕ → ℕ → K → K
  /-- The opening point of term `k`. -/
  z : ℕ → ℕ → K
  /-- The claimed value of term `k`. -/
  v : ℕ → ℕ → K

namespace Openings

variable (o : Openings K)

/-- The DEEP quotient of term `k` of height `h`: `(v − f(x))·(z − x)⁻¹`. -/
def quot (h k : ℕ) (x : K) : K := (o.v h k - o.col h k x) * (o.z h k - x)⁻¹

/-- The family of height `h`, unshifted (`y ↦ q_{h,k}(s·y)`), padded with zeros. -/
def fam (s : K) (h k : ℕ) (y : K) : K := if k < o.m h then o.quot h k (s * y) else 0

/-- The reduced opening of height `h`, unshifted: `Σ_{k < m_h} α^k q_{h,k}(s·y)`. -/
def batched (s α : K) (h : ℕ) (y : K) : K := ∑ k ∈ range (o.m h), α ^ k * o.quot h k (s * y)

omit [DecidableEq K] in
theorem batched_eq_curve (s α : K) (h : ℕ) (y : K) :
    o.batched s α h y = curve (o.m h) (o.fam s h) α y := by
  rw [batched, curve, sum_range_succ, fam, ite_eq_right (lt_irrefl _), mul_zero, add_zero]
  refine sum_congr rfl fun k hk => ?_
  rw [fam, ite_eq_left (mem_range.1 hk)]

/-- The quotients of height `h` all agree with polynomials of degree `< 2^h/2` on `T`. -/
def FamClose (s : K) (h : ℕ) (T : Finset K) : Prop :=
  ∀ k < o.m h, ∃ Q : K[X], Q.degree < (2 ^ h / 2 : ℕ) ∧ ∀ y ∈ T, o.quot h k (s * y) = Q.eval y

/-- The family of height `h` is **jointly close**: it agrees with codewords on more than
`3/4` of `H_h`. -/
def JointlyClose (s : K) (h : ℕ) : Prop :=
  ∃ T ⊆ (dom h : Finset K), 3 * 2 ^ h < 4 * T.card ∧ o.FamClose s h T

/-- The bad batching challenges: the union over the opened heights `H` of the bad sets of the
batching curves. -/
noncomputable def alphaBadSet [Fintype K] (s : K) (H : Finset ℕ) : Finset K :=
  H.biUnion fun h => curveBadSet (dom h) (2 ^ h / 2) (o.m h) (o.fam s h)

/-- **At most `Σ_h 2·m_h·2^h` bad batching challenges.** -/
theorem card_alphaBadSet_le [Fintype K] (s : K) (H : Finset ℕ) :
    (o.alphaBadSet s H).card ≤ ∑ h ∈ H, 2 * o.m h * 2 ^ h :=
  (card_biUnion_le).trans <| sum_le_sum fun h _ =>
    (card_curveBadSet_le _ _ _ _).trans (Nat.mul_le_mul_left _ (card_dom_le h))

/-- **A good `α` passes closeness from the batched opening to its family**, on any set
`T` of more than `3/4` of `H_h` where the batched opening is close. -/
theorem famClose_of_alpha [Fintype K] {s α : K} {h : ℕ}
    (hα : α ∉ curveBadSet (dom h) (2 ^ h / 2) (o.m h) (o.fam s h))
    {T : Finset K} (hTD : T ⊆ dom h) (hT : 3 * 2 ^ h < 4 * T.card)
    {Q : K[X]} (hQ : Q.degree < (2 ^ h / 2 : ℕ)) (hagree : ∀ y ∈ T, o.batched s α h y = Q.eval y) :
    o.FamClose s h T := by
  set A := agreeSet (dom h) (curve (o.m h) (o.fam s h) α) Q.eval
  have hTA : T ⊆ A := fun y hy =>
    mem_filter.2 ⟨hTD hy, by rw [← batched_eq_curve]; exact hagree y hy⟩
  have key : (dom h : Finset K).card + 2 ^ h / 2 < 2 * A.card := by
    have h1 : (dom h : Finset K).card ≤ 2 ^ h := card_dom_le h
    have h2 := card_le_card hTA
    omega
  obtain ⟨S, hAS, -, hS⟩ :=
    jointAgree_of_not_curveBad (fun hb => hα (mem_curveBadSet.2 hb)) hQ key
  intro k hk
  obtain ⟨Q', hQ', hS'⟩ := hS k (le_of_lt hk)
  refine ⟨Q', hQ', fun y hy => ?_⟩
  have := hS' y (hAS (hTA hy))
  rwa [fam, ite_eq_left hk] at this

/-! ## The DEEP consequences -/

omit [DecidableEq K] in
/-- Rescaling the variable keeps the degree bound. -/
theorem degree_comp_smul_lt {Q : K[X]} {k : ℕ} (hQ : Q.degree < k) (c : K) :
    (Q.comp (C c * X)).degree < k := by
  by_cases h0 : Q.comp (C c * X) = 0
  · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
  have hQ0 : Q ≠ 0 := by rintro rfl; exact h0 (zero_comp)
  rw [← natDegree_lt_iff_degree_lt h0]
  rw [← natDegree_lt_iff_degree_lt hQ0] at hQ
  calc (Q.comp (C c * X)).natDegree ≤ Q.natDegree * (C c * X).natDegree := natDegree_comp_le
    _ ≤ Q.natDegree * 1 :=
        Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    _ < k := by rwa [mul_one]

/-- **The DEEP consequence.**  If the quotient of term `k` agrees with `Q` (degree `< n`) on
`T` (unshifted), and no point of `s·T` is the opening point, then
`G = v − (z − X)·Q(X/s)` has degree `≤ n`, `G(z) = v`, and the column agrees with `G` on
`s·T`. -/
theorem deep_open {s : K} (hs : s ≠ 0) {h k n : ℕ} {T : Finset K}
    (havoid : ∀ y ∈ T, o.z h k ≠ s * y) {Q : K[X]} (hQ : Q.degree < n)
    (hq : ∀ y ∈ T, o.quot h k (s * y) = Q.eval y) :
    ∃ G : K[X], G.degree ≤ n ∧ G.eval (o.z h k) = o.v h k ∧
      ∀ y ∈ T, o.col h k (s * y) = G.eval (s * y) := by
  have hf : ∀ x ∈ T.image (s * ·), o.col h k x = o.v h k - (o.z h k - x) * o.quot h k x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have hne : o.z h k - s * y ≠ 0 := sub_ne_zero.2 (havoid y hy)
    rw [quot, mul_left_comm, mul_inv_cancel₀ hne, mul_one]; ring
  have hpq : ∀ x ∈ T.image (s * ·), o.quot h k x = (Q.comp (C s⁻¹ * X)).eval x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [eval_comp, eval_mul, eval_C, eval_X, inv_mul_cancel_left₀ hs, hq y hy]
  obtain ⟨h1, h2, h3⟩ := deep_quotient (subset_refl _) hf (degree_comp_smul_lt hQ s⁻¹) hpq
  exact ⟨_, h1, h2, fun y hy => h3 _ (mem_image_of_mem _ hy)⟩

omit [DecidableEq K] in
/-- **Uniqueness**: two polynomials of degree `≤ n` that agree with the same column on `s·T`,
`|T| > n`, are equal (so the two opening points of a column give the same `G`). -/
theorem deep_unique {s : K} (hs : s ≠ 0) {f : K → K} {n : ℕ} {T : Finset K}
    (hT : n < T.card) {G₁ G₂ : K[X]} (h₁ : G₁.degree ≤ n) (h₂ : G₂.degree ≤ n)
    (hG₁ : ∀ y ∈ T, f (s * y) = G₁.eval (s * y)) (hG₂ : ∀ y ∈ T, f (s * y) = G₂.eval (s * y)) :
    G₁ = G₂ := by
  classical
  have hcard : (T.image (s * ·)).card = T.card :=
    card_image_of_injective _ (mul_right_injective₀ hs)
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (T.image (s * ·)) ?_ ?_
  · calc (G₁ - G₂).degree ≤ max G₁.degree G₂.degree := degree_sub_le _ _
      _ ≤ n := max_le h₁ h₂
      _ < (T.image (s * ·)).card := by rw [hcard]; exact_mod_cast hT
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [← hG₁ y hy, ← hG₂ y hy]

omit [DecidableEq K] in
/-- **Descent**: if the points of `s·T` and the column's values there lie in the base field
`F`, and `|T| > n`, then `G` (degree `≤ n`, agreeing with the column on `s·T`) has its
coefficients in `F`. -/
theorem deep_descend {F : Type*} [Field F] [Algebra F K] {s : K} (hs : s ≠ 0) {f : K → K}
    {n : ℕ} {T : Finset K} (hT : n < T.card) {G : K[X]} (hG : G.degree ≤ n)
    (hGf : ∀ y ∈ T, f (s * y) = G.eval (s * y))
    (hbase : ∀ y ∈ T, ∃ a b : F, s * y = algebraMap F K a ∧ f (s * y) = algebraMap F K b) :
    ∃ G' : F[X], G = G'.map (algebraMap F K) ∧ G'.degree ≤ n := by
  classical
  set U := T.image (s * ·)
  have hinj : Function.Injective (algebraMap F K) := (algebraMap F K).injective
  set SF := U.preimage (algebraMap F K) hinj.injOn
  have hcardU : U.card = T.card := card_image_of_injective _ (mul_right_injective₀ hs)
  have hU : SF.image (algebraMap F K) = U := by
    rw [image_preimage]
    refine filter_true_of_mem fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨a, -, ha, -⟩ := hbase y hy
    exact ⟨a, ha.symm⟩
  have hcard : n < SF.card := by
    have := card_image_le (s := SF) (f := algebraMap F K)
    rw [hU, hcardU] at this; omega
  refine descend hG SF hcard fun x hx => ?_
  have hxU : algebraMap F K x ∈ U := by rw [← hU]; exact mem_image_of_mem _ hx
  obtain ⟨y, hy, hxy⟩ := mem_image.1 hxU
  obtain ⟨-, b, -, hb⟩ := hbase y hy
  refine ⟨b, ?_⟩
  rw [← hxy, ← hGf y hy, hb]

end Openings

end Verifier.Fri
