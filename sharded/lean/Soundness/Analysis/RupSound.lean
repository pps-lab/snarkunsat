import Soundness.Analysis.LiteralSemantics
import Mathlib.Data.List.Basic

/-!
# Soundness of a RUP chain

The classical half of the paper's inner induction, in the form `RupChain` pins it down
(the all-but-one-falsified condition an LRAT/LRUP checker verifies), and with no trace
anywhere in sight: **if `σ` satisfies every clause of the chain, then `σ` satisfies the
target clause `C`.**

The argument is the paper's, contraposed.  Suppose `σ` falsifies `C`.  Then every
literal *falsified* in the sense of `Falsified` — a literal of `C`, or the negation of an
earlier designated unit — is σ-false, provided the earlier units are σ-true; that is
`not_satLit_of_falsified`, and it is where `not_satLit_neg_of_satLit` (hence
`2 * m < goldilocks`) is spent.  An induction on the chain index then makes every
designated unit `u i` σ-true: `σ` satisfies `D i`, and every entry of `D i` other than
the occurrence at `upos i` is falsified, so the σ-true entry must be that occurrence,
which is `u i`.  Finally the conflict clause `D (k+1)` has *all* of its entries
falsified, hence all σ-false, contradicting `σ ⊨ D (k+1)`.
-/

namespace Soundness.Analysis

open Soundness.Model

/-- A literal falsified at step `i` really is σ-false, once the earlier designated units
are known to be σ-true and `C` itself is σ-false. -/
theorem not_satLit_of_falsified {m i : ℕ} {σ : ℕ → Bool} {C : Clause} {u : ℕ → F} {ℓ : F}
    (hm : 2 * m < goldilocks) (hC : ∀ ℓ ∈ C, ¬ SatLit m σ ℓ)
    (hu : ∀ t, 1 ≤ t → t < i → SatLit m σ (u t)) (hf : Falsified C u i ℓ) :
    ¬ SatLit m σ ℓ := by
  rcases hf with hmem | ⟨t, ht1, hti, hℓ⟩
  · exact hC ℓ hmem
  · subst hℓ
    exact not_satLit_neg_of_satLit hm (hu t ht1 hti)

/-- **Soundness of a RUP chain.**  If the chain's clauses — the `k` hint copies and the
conflict copy at `k + 1` — are all satisfied by `σ`, then so is the derived clause `C`.
This is the only genuinely semantic step of the soundness theorem. -/
theorem satClause_of_rupChain {m k : ℕ} {σ : ℕ → Bool} {C : Clause} {D : ℕ → Clause}
    {u : ℕ → F} {upos : ℕ → ℕ} (hm : 2 * m < goldilocks) (h : RupChain C k D u upos)
    (hD : ∀ i, 1 ≤ i → i ≤ k + 1 → SatClause m σ (D i)) : SatClause m σ C := by
  by_contra hC0
  have hC : ∀ ℓ ∈ C, ¬ SatLit m σ ℓ := fun ℓ hℓ hs => hC0 ⟨ℓ, hℓ, hs⟩
  -- Every designated unit of the chain is σ-true, by induction on the hint index.
  have key : ∀ i, 1 ≤ i → i ≤ k → SatLit m σ (u i) := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro h1 hk
      obtain ⟨ℓ, hℓmem, hℓsat⟩ := hD i h1 (Nat.le_succ_of_le hk)
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hℓmem
      by_cases hqu : q = upos i
      · -- the σ-true entry is the designated occurrence, so it *is* `u i`
        subst hqu
        have := h.unit_mem i h1 hk
        rw [hq] at this
        exact (Option.some_inj.1 this) ▸ hℓsat
      · -- any other entry is falsified, hence σ-false: impossible
        exact absurd hℓsat
          (not_satLit_of_falsified hm hC (fun t ht1 hti => ih t hti ht1 (le_of_lt (lt_of_lt_of_le hti hk)))
            (h.others i h1 hk q ℓ hqu hq))
  -- The conflict clause has every entry falsified, so `σ` cannot satisfy it.
  obtain ⟨ℓ, hℓmem, hℓsat⟩ := hD (k + 1) (Nat.le_add_left 1 k) (le_refl _)
  exact absurd hℓsat
    (not_satLit_of_falsified hm hC (fun t ht1 hti => key t ht1 (Nat.lt_succ_iff.1 hti))
      (h.conflict ℓ hℓmem))

/-- **`LRUPValid.entails` is not a separate obligation.**  A certificate whose citations
all name earlier clauses and form RUP chains entails each of its lines from the clauses
below it.  One application of `satClause_of_rupChain`: the chain's clauses are the
`clauseOf` of indices `< j`, and those are satisfied by hypothesis. -/
theorem entails_of_rup {m n L : ℕ} {κ : Certificate} (hm : 2 * m < goldilocks)
    (hrup : ∀ j, n ≤ j → j ≤ n + L →
      RupChain (κ.clause j) (κ.chainLen j) (fun i => κ.clauseOf (κ.citeNat j i))
        (κ.unit j) (κ.unitPos j))
    (hlt : ∀ j i, n ≤ j → j ≤ n + L → 1 ≤ i → i ≤ κ.chainLen j + 1 → κ.citeNat j i < j) :
    ∀ j (σ : ℕ → Bool), n ≤ j → j ≤ n + L →
      (∀ a, a < j → SatClause m σ (κ.clauseOf a)) → SatClause m σ (κ.clause j) := by
  intro j σ hj hj' hbelow
  exact satClause_of_rupChain hm (hrup j hj hj')
    fun i hi hi' => hbelow _ (hlt j i hj hj' hi hi')

end Soundness.Analysis
