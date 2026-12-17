import Soundness.V4.Analysis.CopyTuple

/-!
# A copy whose tuples are all provided is an exact replica (COPY with `is_last`)

Copy completeness rides COPY's fourth slot (spec v4.1 §4).  A consumer copy has rows
`q = 0, …, P - 1` at positions `q + 1`, all citing the same `h`, with `last = 1` on row `P - 1`
only.  If each row's tuple `(h, q + 1, lit_q, last_q)` is a clause position of `D_c`
(`ClauseTuple`), then:

* all rows name the same `c` (ids are `< 2^29`, so `h = (c : F)` fixes `c`);
* row `q` reads position `q` (positions are `< p`), so `lit_q = D_c[q]` and `q < |D_c|`;
* the last row has `last = 1`, so it matched a provider with `is_last = 1`, i.e. `P = |D_c|` —
  a prefix copy ends on an `is_last = 0` position and an overlong copy reaches a position
  that does not exist.

Hence the copy is `D_c` exactly, in order.
-/

namespace Soundness.V4.Analysis

open Soundness.Model (F Formula goldilocks)
open Soundness.V4.Model

/-- **The list form.** -/
theorem copy_eq_clause {C : List F} {P : ℕ} {f lastF : ℕ → F} (hP : 1 ≤ P) (hPp : P ≤ 2 ^ 32)
    (hC : C.length ≤ goldilocks - 1)
    (hlast : ∀ q, q < P → lastF q = if q = P - 1 then 1 else 0)
    (h : ∀ q, q < P → ∃ q', q' < C.length ∧ ((q' + 1 : ℕ) : F) = ((q + 1 : ℕ) : F) ∧
      f q = C.getD q' 0 ∧ lastF q = if q' + 1 = C.length then 1 else 0) :
    (List.range P).map f = C := by
  have hp := goldilocks_gt
  -- each row reads its own position
  have hrow : ∀ q, q < P → q < C.length ∧ f q = C.getD q 0 ∧
      lastF q = if q + 1 = C.length then 1 else 0 := by
    intro q hq
    obtain ⟨q', hq', hcast, hf, hl⟩ := h q hq
    have := natCast_inj (by omega) (by omega) hcast
    obtain rfl : q' = q := by omega
    exact ⟨hq', hf, hl⟩
  have hlen : P = C.length := by
    obtain ⟨hq, -, hl⟩ := hrow (P - 1) (by omega)
    rw [hlast (P - 1) (by omega), ite_eq_left rfl] at hl
    by_contra hne
    rw [ite_eq_right (by omega)] at hl
    exact one_ne_zero hl
  apply List.ext_getElem (by rw [List.length_map, List.length_range, hlen])
  intro q h1 h2
  rw [List.getElem_map, List.getElem_range, (hrow q (by simpa using h1)).2.1, getD_eq_get _ _ h2]

variable {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}

/-- The terminal line is below `2^29`. -/
theorem nL_lt (hv : ValidShardedTrace m n L Φ tr) : n + L < 2 ^ 29 := by
  have := hv.idEnds_lt (tr.numSegs - 1) (by have := hv.numSegs_pos; omega)
  rw [hv.idEnds_last] at this; exact this

/-- **Replica.**  A copy all of whose tuples are clause positions replicates the clause its
citation names, and that citation is a natural id below `n + L`. -/
theorem replica_of_tuples (hv : ValidShardedTrace m n L Φ tr) {P : ℕ} {hc : F}
    {lit lastF : ℕ → F} (hP : 1 ≤ P) (hPp : P ≤ 2 ^ 32)
    (hlast : ∀ q, q < P → lastF q = if q = P - 1 then 1 else 0)
    (htup : ∀ q, q < P → ClauseTuple tr Φ n L (hc, ((q + 1 : ℕ) : F), lit q, lastF q)) :
    ∃ c : ℕ, c < n + L ∧ hc = (c : F) ∧ (List.range P).map lit = clauseAt tr Φ c := by
  have hnL := nL_lt hv
  obtain ⟨c, hcL, -, hc0, -⟩ := htup 0 (by omega)
  refine ⟨c, hcL, hc0, ?_⟩
  have hsame : ∀ q, q < P → ∃ q', q' < (clauseAt tr Φ c).length ∧
      ((q' + 1 : ℕ) : F) = ((q + 1 : ℕ) : F) ∧ lit q = (clauseAt tr Φ c).getD q' 0 ∧
      lastF q = if q' + 1 = (clauseAt tr Φ c).length then 1 else 0 := by
    intro q hq
    obtain ⟨c', hc'L, -, hc', q', hq', hpos, hlit, hl⟩ := htup q hq
    have : c' = c := id_cast_inj (by omega) (by omega) (hc'.symm.trans hc0)
    subst this
    exact ⟨q', hq', hpos.symm, hlit, hl⟩
  have hlen' : (clauseAt tr Φ c).length ≤ goldilocks - 1 := by
    obtain ⟨c', hc'L, hl', hc', -⟩ := htup 0 (by omega)
    have : c' = c := id_cast_inj (by omega) (by omega) (hc'.symm.trans hc0)
    subst this; exact hl'
  exact copy_eq_clause hP hPp hlen' hlast hsame

end Soundness.V4.Analysis
