import Verifier.Proof.Algebra
import Mathlib.Data.Fintype.Prod

/-!
# Counting lemmas for `Verifier/Proof/Counting.lean`

* Counting in finite products by fibers, and the union bound over indexed families.
* A nonzero polynomial over a finite field has at most `natDegree` roots.
* Degree bounds: a syntactic degree multiple `Expr.degMul` of a constraint, checked to be
  `≤ 4` for every constraint of every AIR, bounds the degree of the constraint polynomial;
  hence `natDegree (idPoly …) ≤ 4 · 2^db` when every committed polynomial has degree
  `≤ 2^db` (the bound FRI establishes).
-/

namespace Verifier

open Polynomial Soundness.Model

/-! ## Counting in products -/

section Products

variable {α β : Type*} [Fintype α] [Fintype β]

theorem card_filter_prod_fst (P : α × β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ a, (Finset.univ.filter fun b => P (a, b)).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

theorem card_filter_prod_snd (P : α × β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ b, (Finset.univ.filter fun a => P (a, b)).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem card_filter_fst (Q : α → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun x : α × β => Q x.1).card =
      (Finset.univ.filter Q).card * Fintype.card β := by
  rw [← Finset.card_univ (α := β), ← Finset.card_product]
  congr 1
  ext x
  simp

theorem card_filter_le_fst (P : α × β → Prop) [DecidablePred P] (Q : α → Prop) [DecidablePred Q]
    (h : ∀ x, P x → Q x.1) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card * Fintype.card β := by
  rw [← card_filter_fst]
  exact Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact h x hx

/-- A predicate on `α × (β × γ)` implied by one on the first two coordinates. -/
theorem card_filter_le_of_pair {γ : Type*} [Fintype γ] (Q : α × β → Prop) [DecidablePred Q]
    (R : α × (β × γ) → Prop) [DecidablePred R] (hR : ∀ x, R x → Q (x.1, x.2.1)) :
    (Finset.univ.filter R).card ≤ (Finset.univ.filter Q).card * Fintype.card γ := by
  rw [card_filter_prod_fst R, card_filter_prod_fst Q, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ =>
    card_filter_le_fst _ (fun b => Q (a, b)) fun r hr => hR (a, r) hr

/-- A predicate on a product whose fibers are uniformly small. -/
theorem card_filter_prod_le (P : α × β → Prop) [DecidablePred P] (c : ℕ)
    (h : ∀ a, (Finset.univ.filter fun b => P (a, b)).card ≤ c) :
    (Finset.univ.filter P).card ≤ Fintype.card α * c := by
  rw [card_filter_prod_fst]
  calc ∑ a, (Finset.univ.filter fun b => P (a, b)).card ≤ ∑ _a : α, c :=
        Finset.sum_le_sum fun a _ => h a
    _ = Fintype.card α * c := by simp

end Products

/-- The union bound over a two-level indexed family. -/
theorem card_filter_le_of_exists {F : Type*} [Fintype F] (n : ℕ) (m c : ℕ → ℕ)
    (Q : ℕ → ℕ → F → Prop) [∀ i j, DecidablePred (Q i j)]
    (hQ : ∀ i < n, ∀ j < m i, (Finset.univ.filter (Q i j)).card ≤ c i)
    (R : F → Prop) [DecidablePred R] (hR : ∀ x, R x → ∃ i < n, ∃ j < m i, Q i j x) :
    (Finset.univ.filter R).card ≤ ∑ i ∈ Finset.range n, m i * c i := by
  classical
  have hsub : Finset.univ.filter R ⊆ (Finset.range n).biUnion fun i =>
      (Finset.range (m i)).biUnion fun j => Finset.univ.filter (Q i j) := by
    intro x hx
    obtain ⟨i, hi, j, hj, hq⟩ := hR x (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi, j, hj, hq⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun i hi => (Finset.card_biUnion_le).trans ?_
  have hi' := Finset.mem_range.mp hi
  calc ∑ j ∈ Finset.range (m i), (Finset.univ.filter (Q i j)).card
      ≤ ∑ _j ∈ Finset.range (m i), c i :=
        Finset.sum_le_sum fun j hj => hQ i hi' j (Finset.mem_range.mp hj)
    _ = m i * c i := by simp

/-! ## Roots -/

/-- A nonzero polynomial over a finite domain vanishes at no more than `natDegree` points. -/
theorem card_filter_le_natDegree {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    (p : F[X]) (hp : p ≠ 0) (Q : F → Prop) [DecidablePred Q]
    (h : ∀ x, Q x → p.eval x = 0) : (Finset.univ.filter Q).card ≤ p.natDegree := by
  classical
  have hsub : Finset.univ.filter Q ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact h x (Finset.mem_filter.mp hx).2
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' p))

/-- The α-fold of a row with a nonzero value vanishes for fewer than `#values` points. -/
theorem card_bad_fold_le {F : Type*} [Field F] [Fintype F] (vals : List F)
    [DecidablePred fun a : F => hornerFold a vals = 0 ∧ ¬ ∀ v ∈ vals, v = 0] :
    (Finset.univ.filter fun a : F => hornerFold a vals = 0 ∧ ¬ ∀ v ∈ vals, v = 0).card ≤
      vals.length := by
  by_cases hz : ∀ v ∈ vals, v = 0
  · exact (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ h => h.2 hz)).le.trans
      (Nat.zero_le _)
  · have hne : hornerPoly vals ≠ 0 := fun h => hz ((hornerPoly_eq_zero_iff vals).mp h)
    have hlen : 1 ≤ vals.length := by
      rcases vals with _ | ⟨v, vs⟩
      · exact absurd (fun v h => by simp at h) hz
      · simp
    refine (card_filter_le_natDegree _ hne _ fun a ha => ?_).trans ?_
    · rw [← hornerFold_eq_eval]; exact ha.1
    · have := hornerPoly_natDegree_lt vals
      rw [max_eq_left hlen] at this
      exact this.le

/-! ## Degree of a constraint polynomial -/

/-- The variables whose polynomials carry degree (columns and selectors). -/
def Var.heavy : Var → Bool
  | .main _ _ => true
  | .pre _ _ => true
  | .perm _ _ => true
  | .isFirst => true
  | .isLast => true
  | .isTrans => true
  | _ => false

/-- A syntactic bound on the degree, in units of the largest variable degree. -/
def Expr.degMul : Expr → ℕ
  | .var v => if v.heavy then 1 else 0
  | .const _ => 0
  | .add a b => max a.degMul b.degMul
  | .sub a b => max a.degMul b.degMul
  | .mul a b => a.degMul + b.degMul
  | .neg a => a.degMul

theorem Expr.natDegree_eval_le {F : Type} [CommRing F] (ρ : Var → F[X]) (d : ℕ)
    (hρ : ∀ v, (ρ v).natDegree ≤ (if v.heavy then 1 else 0) * d) (e : Expr) :
    (e.eval ρ).natDegree ≤ e.degMul * d := by
  induction e with
  | var v => simpa [Expr.eval, Expr.degMul] using hρ v
  | const c => simp [Expr.eval]
  | add a b iha ihb =>
    simp only [Expr.eval, Expr.degMul]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact iha.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact ihb.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  | sub a b iha ihb =>
    simp only [Expr.eval, Expr.degMul]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact iha.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact ihb.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  | mul a b iha ihb =>
    simp only [Expr.eval, Expr.degMul, add_mul]
    exact (natDegree_mul_le).trans (add_le_add iha ihb)
  | neg a iha => simpa [Expr.eval, Expr.degMul] using iha

/-- Every constraint of every AIR has degree multiple at most `4`. -/
theorem degMul_le_four (i : ℕ) (hi : i < 5) :
    ∀ e ∈ (airs.getD i default).constraints, e.degMul ≤ 4 := by
  interval_cases i <;> decide

theorem logChunks_le_one (i : ℕ) (hi : i < 5) : (airs.getD i default).logChunks ≤ 1 := by
  interval_cases i <;> decide

theorem natDegree_hornerFold_le {F : Type*} [CommRing F] (a : F) (D : ℕ) (ps : List F[X])
    (h : ∀ p ∈ ps, p.natDegree ≤ D) : (hornerFold (C a) ps).natDegree ≤ D := by
  unfold hornerFold
  suffices ∀ acc : F[X], acc.natDegree ≤ D →
      (ps.foldl (fun acc v => acc * C a + v) acc).natDegree ≤ D from this 0 (by simp)
  induction ps with
  | nil => intro acc h; exact h
  | cons p ps ih =>
    intro acc hacc
    rw [List.foldl_cons]
    refine ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _ ?_
    exact (natDegree_add_le _ _).trans
      (max_le ((natDegree_mul_C_le _ _).trans hacc) (h p List.mem_cons_self))

/-! ## Degrees of the AIR variables -/

theorem natDegree_liftK_le (p : Fp[X]) : (liftK p).natDegree ≤ p.natDegree :=
  natDegree_map_le

theorem natDegree_shiftK_le (db : ℕ) (p : K[X]) : (shiftK db p).natDegree ≤ p.natDegree := by
  unfold shiftK
  refine natDegree_comp_le.trans ?_
  have : (C (ι (ωF db)) * X : K[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  calc p.natDegree * (C (ι (ωF db)) * X : K[X]).natDegree ≤ p.natDegree * 1 :=
        Nat.mul_le_mul_left _ this
    _ = p.natDegree := mul_one _

theorem natDegree_lagSel_le (r : K) (n : ℕ) : (lagSel r n).natDegree ≤ n := by
  unfold lagSel
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.mp hk).le

theorem natDegree_extK_le (p q : Fp[X]) (d : ℕ) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (liftK p + C ωK * liftK q).natDegree ≤ d :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_liftK_le p).trans hp)
    ((natDegree_C_mul_le _ _).trans ((natDegree_liftK_le q).trans hq)))

theorem natDegree_polyAssign_le (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK) (i : ℕ)
    (hmain : ∀ c, (O.main i c).natDegree ≤ 2 ^ S.db i)
    (hpre : ∀ c, (O.pre i c).natDegree ≤ 2 ^ S.db i)
    (hperm : ∀ k, (O.perm i k).natDegree ≤ 2 ^ S.db i) (v : Var) :
    (polyAssign O S τ ch i v).natDegree ≤ (if v.heavy then 1 else 0) * 2 ^ S.db i := by
  have hpc : ∀ c, (permColK O i c).natDegree ≤ 2 ^ S.db i := fun c =>
    natDegree_extK_le _ _ _ (hperm _) (hperm _)
  cases v with
  | main nx c =>
    cases nx
    · simpa [polyAssign, Var.heavy] using (natDegree_liftK_le _).trans (hmain c)
    · simpa [polyAssign, Var.heavy] using
        (natDegree_shiftK_le _ _).trans ((natDegree_liftK_le _).trans (hmain c))
  | pre nx c =>
    cases nx
    · simpa [polyAssign, Var.heavy] using (natDegree_liftK_le _).trans (hpre c)
    · simpa [polyAssign, Var.heavy] using
        (natDegree_shiftK_le _ _).trans ((natDegree_liftK_le _).trans (hpre c))
  | perm nx c =>
    cases nx
    · simpa [polyAssign, Var.heavy] using hpc c
    · simpa [polyAssign, Var.heavy] using (natDegree_shiftK_le _ _).trans (hpc c)
  | pub k => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | isFirst => simpa [polyAssign, Var.heavy] using natDegree_lagSel_le _ _
  | isLast => simpa [polyAssign, Var.heavy] using natDegree_lagSel_le _ _
  | isTrans =>
    exact (natDegree_X_sub_C_le (R := K) _).trans (by simpa [Var.heavy] using Nat.one_le_two_pow)
  | beta => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | busPrefix b => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | terminal => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | mask => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | gamma => exact (natDegree_C _).le.trans (Nat.zero_le _)

/-! ## Degree of the identity polynomial -/

theorem natDegree_numPoly_le (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK) (i : ℕ)
    (hi : i < 5)
    (hmain : ∀ c, (O.main i c).natDegree ≤ 2 ^ S.db i)
    (hpre : ∀ c, (O.pre i c).natDegree ≤ 2 ^ S.db i)
    (hperm : ∀ k, (O.perm i k).natDegree ≤ 2 ^ S.db i) :
    (numPoly O S τ ch i).natDegree ≤ 4 * 2 ^ S.db i := by
  unfold numPoly
  refine natDegree_hornerFold_le _ _ _ fun p hp => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact (Expr.natDegree_eval_le _ _
    (natDegree_polyAssign_le O S τ ch i hmain hpre hperm) e).trans
    (Nat.mul_le_mul_right _ (degMul_le_four i hi e he))

theorem natDegree_vanPoly_le (s : Fp) (db : ℕ) : (vanPoly s db).natDegree ≤ 2 ^ db := by
  unfold vanPoly
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  refine natDegree_pow_le.trans ?_
  have : (C (ι s⁻¹) * X : K[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  calc 2 ^ db * (C (ι s⁻¹) * X : K[X]).natDegree ≤ 2 ^ db * 1 := Nat.mul_le_mul_left _ this
    _ = 2 ^ db := mul_one _

theorem natDegree_zpPoly_le (db lc c : ℕ) (hlc : lc ≤ 1) :
    (zpPoly db lc c).natDegree ≤ 2 * 2 ^ db := by
  unfold zpPoly
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ (Finset.range (2 ^ lc)).erase c, (vanPoly (chunkShift db lc j) db *
        C ((vanPoly (chunkShift db lc j) db).eval (ι (chunkShift db lc c)))⁻¹).natDegree
      ≤ ∑ _j ∈ (Finset.range (2 ^ lc)).erase c, 2 ^ db :=
        Finset.sum_le_sum fun j _ => (natDegree_mul_C_le _ _).trans (natDegree_vanPoly_le _ _)
    _ = ((Finset.range (2 ^ lc)).erase c).card * 2 ^ db := by simp
    _ ≤ 2 * 2 ^ db := by
        refine Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans ?_)
        rw [Finset.card_range]
        calc 2 ^ lc ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hlc
          _ = 2 := by norm_num

theorem natDegree_quotPoly_le (O : Oracles) (S : Shape) (i : ℕ) (hi : i < 5)
    (hquot : ∀ c k, (O.quot i c k).natDegree ≤ 2 ^ S.db i) :
    (quotPoly O S i).natDegree ≤ 3 * 2 ^ S.db i := by
  unfold quotPoly
  refine natDegree_sum_le_of_forall_le _ _ fun c _ => ?_
  refine natDegree_mul_le.trans ?_
  have h1 := natDegree_zpPoly_le (S.db i) _ c (logChunks_le_one i hi)
  have h2 := natDegree_extK_le _ _ _ (hquot c 0) (hquot c 1)
  omega

theorem natDegree_idPoly_le (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK) (i : ℕ)
    (hi : i < 5)
    (hmain : ∀ c, (O.main i c).natDegree ≤ 2 ^ S.db i)
    (hpre : ∀ c, (O.pre i c).natDegree ≤ 2 ^ S.db i)
    (hperm : ∀ k, (O.perm i k).natDegree ≤ 2 ^ S.db i)
    (hquot : ∀ c k, (O.quot i c k).natDegree ≤ 2 ^ S.db i) :
    (idPoly O S τ ch i).natDegree ≤ 4 * 2 ^ S.db i := by
  unfold idPoly
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_numPoly_le O S τ ch i hi hmain hpre hperm) ?_)
  refine natDegree_mul_le.trans ?_
  have h1 : (X ^ 2 ^ S.db i - 1 : K[X]).natDegree ≤ 2 ^ S.db i :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have h2 := natDegree_quotPoly_le O S i hi hquot
  omega

end Verifier
