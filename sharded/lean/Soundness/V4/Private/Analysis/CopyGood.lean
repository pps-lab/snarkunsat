import Soundness.V4.Private.Analysis.Shards
import Soundness.V4.Analysis.CopyTuple
import Soundness.Model.ProblemSetting

/-!
# A complete copy of a satisfied clause contains a satisfied literal

`CopyGood m σ tr c`: every sequence of COPY tuples `(c, q + 1, x_q, e_q)`, `q = 0 … d`, each
provided by some row, with `e_d = 1` (a complete copy: a consumer block's rows, closed by
its last row), contains a σ-true `x_q`.  The provided tuples of id `c` are the positions of
one clause — `Φ[c]` for an input id (`EncodesFormula`), one `T_derived` block for a derived
id (D1/D2/D6, and the disjoint shard ranges) — whose end-of-clause flag is set only at its
last position, so the copy is the whole clause:

* `copyGood_input`: input ids are `CopyGood` under a satisfying `σ`;
* `copyGood_derived`: a derived id is `CopyGood` as soon as some real `T_derived` row of that
  id (if any) is σ-true.
-/

namespace Soundness.V4.Private.Analysis

open Soundness.Model (F goldilocks Formula SatLit SatClause SatFormula)
open Soundness.V4.Model
open Soundness.V4.Private
open Soundness.V4.Analysis (goldilocks_gt natCast_inj natCast_ne_zero input_row_decomp
  getD_eq_get)

variable {m n : ℕ} {Φ : Formula} {tr : PrivTrace}

/-- A complete copy of `c` contains a σ-true literal. -/
def CopyGood (m : ℕ) (σ : ℕ → Bool) (tr : PrivTrace) (c : ℕ) : Prop :=
  ∀ (d : ℕ) (x e : ℕ → F), d < 2 ^ 32 →
    (∀ q, q ≤ d → CopyProv tr ((c : F), ((q + 1 : ℕ) : F), x q, e q)) → e d = 1 →
    ∃ q, q ≤ d ∧ SatLit m σ (x q)

/-- **The two kinds of COPY provider of a position `q + 1`.** -/
theorem copyProv_split (hv : ValidPrivTrace m n Φ tr) {h0 x e : F} {q : ℕ}
    (hq : q < 2 ^ 32) (hp : CopyProv tr (h0, ((q + 1 : ℕ) : F), x, e)) :
    (∃ c, c < n ∧ h0 = (c : F) ∧ q < (Φ.getD c []).length ∧
      x = (Φ.getD c []).getD q 0 ∧ e = if q + 1 = (Φ.getD c []).length then 1 else 0) ∨
    (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).derived.height ∧
      (tr.seg k).derived.isReal i = 1 ∧ (tr.seg k).derived.id i = h0 ∧
      (tr.seg k).derived.pos i = ((q + 1 : ℕ) : F) ∧ (tr.seg k).derived.lit i = x ∧
      (tr.seg k).derived.isLast i = e ∧
      ∃ d, d < step (tr.seg k) ∧ h0 = ((tr.starts k + d : ℕ) : F)) := by
  have hp' := goldilocks_gt
  rcases hp with ⟨k, hk, T, hT, i, hi, ht⟩ | ⟨k, hk, i, hi, hreal, ht⟩
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨h1, h2, h3, h4⟩ := ht
    obtain ⟨off, hoff0, hoff, -, hpad, henc⟩ := hv.encodes k hk T hT
    rcases Nat.lt_or_ge i (off Φ.length) with h | h
    · obtain ⟨c, q', hc, hq', rfl⟩ := input_row_decomp hoff0 hoff Φ.length le_rfl i h
      obtain ⟨e1, e2, e3, e4⟩ := henc c hc q' hq'
      have hlen : (Φ.getD c []).length < goldilocks := hv.formulaBound _ (by
        rw [getD_eq_get _ _ hc]; exact List.getElem_mem hc)
      rw [e2] at h2
      have hqq := natCast_inj (by omega) (by omega) h2
      have hqq' : q' = q := by omega
      subst hqq'
      left
      refine ⟨c, by rw [← hv.clauseCount]; exact hc, by rw [← h1, e1], hq', by rw [← h3, e3],
        by rw [← h4, e4]⟩
    · rw [hpad i h hi] at h2
      exact absurd h2.symm (natCast_ne_zero (by omega) (by omega))
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨h1, h2, h3, h4⟩ := ht
    obtain ⟨d, hd, hdid⟩ := derived_off hv hk hi
    right
    exact ⟨k, hk, i, hi, hreal, h1, h2, h3, h4, d, hd, by rw [← h1, hdid]⟩

/-- A copied id is a natural below `2^40`. -/
theorem copyProv_id (hv : ValidPrivTrace m n Φ tr) {h0 x e : F} {q : ℕ}
    (hq : q < 2 ^ 32) (hp : CopyProv tr (h0, ((q + 1 : ℕ) : F), x, e)) :
    ∃ c : ℕ, c ≤ 2 ^ 40 ∧ h0 = (c : F) := by
  rcases copyProv_split hv hq hp with ⟨c, hc, hc0, -⟩ | ⟨k, hk, i, -, -, -, -, -, -, d, hd, hd0⟩
  · exact ⟨c, by have := n_le_pow40 hv; omega, hc0⟩
  · exact ⟨_, by have := range_le hv hk; omega, hd0⟩

/-- **Input clauses are `CopyGood`.** -/
theorem copyGood_input (hv : ValidPrivTrace m n Φ tr) {σ : ℕ → Bool} (hσ : SatFormula m σ Φ)
    {c : ℕ} (hc : c < n) : CopyGood m σ tr c := by
  intro d x e hd hprov hed
  have hn := n_le_pow40 hv
  have key : ∀ q, q ≤ d → q < (Φ.getD c []).length ∧ x q = (Φ.getD c []).getD q 0 ∧
      e q = if q + 1 = (Φ.getD c []).length then 1 else 0 := by
    intro q hq
    rcases copyProv_split hv (by omega) (hprov q hq) with
      ⟨c', hc', hcc, h1, h2, h3⟩ | ⟨k, hk, i, -, -, -, -, -, -, d', hd', hcd⟩
    · have := cast_inj40 (by omega) (by omega) hcc
      subst this
      exact ⟨h1, h2, h3⟩
    · have := range_le hv hk
      have := cast_inj40 (by omega) (by omega) hcd
      have := n_le_starts hv hk
      omega
  obtain ⟨hdl, -, hde⟩ := key d le_rfl
  have hlen : d + 1 = (Φ.getD c []).length := by
    by_contra h
    rw [hed, ite_eq_right h] at hde
    exact one_ne_zero hde
  have hcn : c < Φ.length := by rw [hv.clauseCount]; exact hc
  obtain ⟨ℓ, hℓ, hsat⟩ := hσ (Φ.getD c []) (by rw [getD_eq_get _ _ hcn]; exact List.getElem_mem hcn)
  obtain ⟨q, hq, hqℓ⟩ := List.getElem_of_mem hℓ
  refine ⟨q, by omega, ?_⟩
  rw [(key q (by omega)).2.1, getD_eq_get _ _ hq, hqℓ]
  exact hsat

/-- **Derived clauses with a σ-true row are `CopyGood`.** -/
theorem copyGood_derived (hv : ValidPrivTrace m n Φ tr) {σ : ℕ → Bool} {c : ℕ}
    (hnc : n ≤ c) (hc : c ≤ 2 ^ 40)
    (hG : (∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).derived.height ∧
        (tr.seg k).derived.isReal i = 1 ∧ (tr.seg k).derived.id i = (c : F)) →
      ∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).derived.height ∧
        (tr.seg k).derived.isReal i = 1 ∧ (tr.seg k).derived.id i = (c : F) ∧
        SatLit m σ ((tr.seg k).derived.lit i)) :
    CopyGood m σ tr c := by
  intro d x e hd hprov hed
  have hp := goldilocks_gt
  have hder : ∀ q, q ≤ d → ∃ k, k < tr.numSegs ∧ ∃ i, i < (tr.seg k).derived.height ∧
      (tr.seg k).derived.isReal i = 1 ∧ (tr.seg k).derived.id i = (c : F) ∧
      (tr.seg k).derived.pos i = ((q + 1 : ℕ) : F) ∧ (tr.seg k).derived.lit i = x q ∧
      (tr.seg k).derived.isLast i = e q ∧
      ∃ d', d' < step (tr.seg k) ∧ (c : F) = ((tr.starts k + d' : ℕ) : F) := by
    intro q hq
    rcases copyProv_split hv (by omega) (hprov q hq) with
      ⟨c', hc', hcc, -⟩ | h
    · have := cast_inj40 (by have := n_le_pow40 hv; omega) (by omega) hcc
      omega
    · exact h
  obtain ⟨k0, hk0, i0, hi0, hre0, hid0, -, -, -, d0, hd0, hcd0⟩ := hder 0 (Nat.zero_le _)
  obtain ⟨k, hk, i1, hi1, hre1, hid1, hsat⟩ := hG ⟨k0, hk0, i0, hi0, hre0, hid0⟩
  have hkk := derived_shard hv hk0 hd0 hk hi1 (by rw [hid1, hcd0])
  subst hkk
  obtain ⟨⟨hD1, hD⟩, -, -⟩ := hv.heightBound k hk
  have hrng := range_le hv hk
  have hst := derived_le_step (tr.seg k)
  obtain ⟨s, t, hs, ht, htN, hin, hrows⟩ := derived_copy (seg_derivedOKp hv hk) hD1
    (by omega) hi1 hre1
  have hrow : ∀ q, q ≤ d → q ≤ t - s ∧ x q = (tr.seg k).derived.lit (s + q) ∧
      e q = if q = t - s then 1 else 0 := by
    intro q hq
    obtain ⟨kq, hkq, iq, hiq, hreq, hidq, hposq, hlitq, hlastq, -⟩ := hder q hq
    have hkk := derived_shard hv hk0 hd0 hkq hiq (by rw [hidq, hcd0])
    subst hkk
    obtain ⟨h1, h2⟩ := hin iq hiq hreq (by rw [hidq, hid1])
    obtain ⟨-, hpos', hlast'⟩ := hrows (iq - s) (by omega)
    rw [show s + (iq - s) = iq by omega] at hpos' hlast'
    rw [hposq] at hpos'
    have := natCast_inj (by omega) (by omega) hpos'
    have hqq : iq - s = q := by omega
    rw [hqq] at hlast'
    refine ⟨by omega, ?_, by rw [← hlastq, hlast']⟩
    rw [← hlitq, show iq = s + q by omega]
  have hdt : d = t - s := by
    obtain ⟨-, -, he⟩ := hrow d le_rfl
    by_contra h
    rw [hed, ite_eq_right h] at he
    exact one_ne_zero he
  obtain ⟨-, hx, -⟩ := hrow (i1 - s) (by omega)
  refine ⟨i1 - s, by omega, ?_⟩
  rw [hx, show s + (i1 - s) = i1 by omega]
  exact hsat

end Soundness.V4.Private.Analysis
