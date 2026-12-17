import Soundness.Model.Prelude
import Std.Sat.CNF

/-!
# The encoding is faithful: `Unsat m (encodeCNF Ψ)` ↔ `Std.Sat.CNF.Unsat Ψ`

The argument behind `Soundness.Model.unsat_iff_cnf_unsat`.  It is not the paper's
argument — the paper states the literal encoding (`x_v ↦ v`, `¬x_v ↦ -v`, with
`2m < p` so that nothing wraps) and takes the correspondence with ordinary CNF as
read.  What has to be checked in Lean is exactly what "nothing wraps" means:

* `natCast_inj_of_lt` — `ℕ → F` is injective below the modulus.  This is where
  `ZMod` enters, and the only place it does.
* `natCast_ne_neg_natCast` — for `1 ≤ a, b ≤ m` with `2m < p`, `(a : F) ≠ -(b : F)`:
  a positive literal never collides with a negative one.  This is the sole use of
  the factor `2` in `2 * m < goldilocks`, since it needs `a + b ≤ 2m < p`.

Above those two the proof is list plumbing: literal → clause → formula → `Unsat`.
The assignment type is `ℕ → Bool` on both sides, so no translation of `σ` occurs
anywhere; the variable bounds `hvars` are carried only so that the pointwise literal
lemma applies to each literal of each clause.

## Why this module does not import the audit surface

`Soundness.Model.ProblemSetting` defines `SatFormula`, `Unsat`, `encodeLit` and
`encodeCNF` *and* states the cross-check about them.  A proof module that mentioned
those names would have to import that file, and then the surface could not import the
proof back.  So the statements below are phrased over `Soundness.Model.Prelude`
(`SatLit`, `SatClause`, `F`, `goldilocks`) with the encoding written out — `encLit`
below is `encodeLit`'s body verbatim, and `Ψ.clauses.toList.map (·.literals.map encLit)` is
`encodeCNF`'s.  The surface closes its goal by `exact`, which is a defeq check against
those four definitions and nothing more.  The structural alternative is to move the four
definitions out of the surface into a module below it.
-/

namespace Soundness.Analysis

open Soundness.Model

/-- `Soundness.Model.encodeLit`'s body, repeated here so that this module can sit below
the audit surface: `x_v ↦ (v : F)` and `¬x_v ↦ -(v : F)`. -/
def encLit (l : Std.Sat.Literal ℕ) : F := if l.2 then (l.1 : F) else -(l.1 : F)

/-! ## The two field facts -/

/-- Below the modulus the map `ℕ → F` is injective: this is what `2 * m < goldilocks`
buys, and the only genuinely field-theoretic fact the cross-check needs. -/
theorem natCast_inj_of_lt {a b : ℕ} (ha : a < goldilocks) (hb : b < goldilocks)
    (h : (a : F) = (b : F)) : a = b := by
  have h' := congrArg ZMod.val h
  rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at h'

/-- A positive literal never equals a negative one: for variables in `[1, m]` with
`2 * m < goldilocks`, `(a : F) = -(b : F)` would force `a + b ≡ 0` with
`0 < a + b ≤ 2 * m < goldilocks`. -/
theorem natCast_ne_neg_natCast {m a b : ℕ} (hm : 2 * m < goldilocks)
    (ha1 : 1 ≤ a) (ha2 : a ≤ m) (hb1 : 1 ≤ b) (hb2 : b ≤ m) : (a : F) ≠ -(b : F) := by
  intro h
  have h0 : ((a + b : ℕ) : F) = ((0 : ℕ) : F) := by
    push_cast
    rw [h]
    simp
  have := natCast_inj_of_lt (a := a + b) (b := 0) (by omega) (by omega) h0
  omega

/-! ## Literal, clause, formula -/

/-- The heart of the cross-check: on a literal of a variable in `[1, m]`, the field
encoding is σ-true exactly when `σ` assigns the variable the literal's polarity. -/
theorem satLit_encLit (m : ℕ) (σ : ℕ → Bool) (l : Std.Sat.Literal ℕ)
    (hm : 2 * m < goldilocks) (hl1 : 1 ≤ l.1) (hl2 : l.1 ≤ m) :
    SatLit m σ (encLit l) ↔ (σ l.1 == l.2) = true := by
  have hlt : l.1 < goldilocks := by omega
  simp only [encLit, SatLit, beq_iff_eq]
  constructor
  · rintro ⟨v, hv1, hv2, (⟨he, hσ⟩ | ⟨he, hσ⟩)⟩ <;>
      have hvlt : v < goldilocks := by omega
    · by_cases hb : l.2 = true
      · rw [ite_eq_left hb] at he
        rw [hb, natCast_inj_of_lt hlt hvlt he]
        exact hσ
      · rw [ite_eq_right hb] at he
        exact absurd he.symm (natCast_ne_neg_natCast hm hv1 hv2 hl1 hl2)
    · by_cases hb : l.2 = true
      · rw [ite_eq_left hb] at he
        exact absurd he (natCast_ne_neg_natCast hm hl1 hl2 hv1 hv2)
      · rw [ite_eq_right hb] at he
        rw [Bool.not_eq_true] at hb
        rw [hb, natCast_inj_of_lt hlt hvlt (neg_inj.mp he)]
        exact hσ
  · intro hσ
    refine ⟨l.1, hl1, hl2, ?_⟩
    by_cases hb : l.2 = true
    · exact Or.inl ⟨ite_eq_left hb, by rw [hσ, hb]⟩
    · rw [Bool.not_eq_true] at hb
      exact Or.inr ⟨ite_eq_right (by simp [hb]), by rw [hσ, hb]⟩

/-- Clause level: a mapped clause is σ-satisfied iff core's `Clause.eval` says so. -/
theorem satClause_map_encLit (m : ℕ) (σ : ℕ → Bool) (C : Std.Sat.CNF.Clause ℕ)
    (hm : 2 * m < goldilocks) (hC : ∀ l ∈ C, 1 ≤ l.1 ∧ l.1 ≤ m) :
    SatClause m σ (C.literals.map encLit) ↔ Std.Sat.CNF.Clause.eval σ C = true := by
  simp only [SatClause, List.mem_map, Std.Sat.CNF.Clause.eval, List.any_eq_true]
  constructor
  · rintro ⟨ℓ, ⟨l, hlC, rfl⟩, hsat⟩
    obtain ⟨h1, h2⟩ := hC l hlC
    exact ⟨l, hlC, (satLit_encLit m σ l hm h1 h2).mp hsat⟩
  · rintro ⟨l, hlC, hev⟩
    obtain ⟨h1, h2⟩ := hC l hlC
    exact ⟨encLit l, ⟨l, hlC, rfl⟩, (satLit_encLit m σ l hm h1 h2).mpr hev⟩

/-- Formula level, one assignment at a time.  The left-hand side is
`SatFormula m σ (encodeCNF Ψ)` with both definitions unfolded. -/
theorem satFormula_encodeCNF (m : ℕ) (σ : ℕ → Bool) (Ψ : Std.Sat.CNF ℕ)
    (hm : 2 * m < goldilocks)
    (hvars : ∀ C ∈ Ψ.clauses, ∀ l ∈ C, 1 ≤ l.1 ∧ l.1 ≤ m) :
    (∀ C ∈ Ψ.clauses.toList.map (fun C => C.literals.map encLit), SatClause m σ C) ↔
      Std.Sat.CNF.eval σ Ψ = true := by
  simp only [List.forall_mem_map, Std.Sat.CNF.eval, Array.all_eq_true',
    Array.mem_toList_iff]
  exact forall_congr' fun C => forall_congr' fun hC =>
    satClause_map_encLit m σ C hm (hvars C hC)

/-! ## The cross-check -/

/-- The statement `Soundness.Model.unsat_iff_cnf_unsat` is closed with: it is that
statement with `Unsat`, `SatFormula`, `encodeCNF` and `encodeLit` unfolded. -/
theorem unsat_iff_cnf_unsat (m : ℕ) (Ψ : Std.Sat.CNF ℕ) (hm : 2 * m < goldilocks)
    (hvars : ∀ C ∈ Ψ.clauses, ∀ l ∈ C, 1 ≤ l.1 ∧ l.1 ≤ m) :
    (∀ σ : ℕ → Bool,
        ¬ ∀ C ∈ Ψ.clauses.toList.map (fun C => C.literals.map encLit), SatClause m σ C) ↔
      Std.Sat.CNF.Unsat Ψ := by
  constructor
  · intro h σ
    rw [Bool.eq_false_iff, ne_eq, ← satFormula_encodeCNF m σ Ψ hm hvars]
    exact h σ
  · intro h σ hsat
    rw [satFormula_encodeCNF m σ Ψ hm hvars, h σ] at hsat
    exact Bool.noConfusion hsat

end Soundness.Analysis
