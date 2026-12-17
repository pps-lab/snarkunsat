import Mathlib.Data.List.Range

/-!
# A filter that selects an interval is that interval

`conflictRows` (and its hint twin) are defined by filtering `List.range height` on a
predicate.  The block analysis produces the *characterisation* of that predicate — row
`r` passes iff `s ≤ r < s + k` — and this lemma turns the characterisation into the list
identity `List.range' s k`, from which the length, the `getElem`s and the head all follow
by library lemmas rather than by fighting `List.filter` in situ.

Nothing here is about traces, fields or the AIR: it is pure list combinatorics, and it is
stated so that the hint side can reuse it unchanged.
-/

namespace Soundness.Analysis

/-- **A filter selecting an interval.**  If a decidable predicate holds on exactly the
rows `s, …, s + k - 1` of `[0, N)`, filtering `List.range N` by it yields
`List.range' s k`. -/
theorem filter_range_eq_range' {p : ℕ → Bool} {s k N : ℕ} (hN : s + k ≤ N)
    (h : ∀ r, r < N → (p r = true ↔ s ≤ r ∧ r < s + k)) :
    (List.range N).filter p = List.range' s k := by
  induction N generalizing k with
  | zero =>
      have hk : k = 0 := by omega
      subst hk
      simp
  | succ N ih =>
      rw [List.range_succ, List.filter_append]
      by_cases hle : s + k ≤ N
      · -- The new top row is outside the interval, so it contributes nothing.
        have hpN : p N = false := by
          by_contra hc
          have := (h N (by omega)).mp (by simpa using hc)
          omega
        rw [ih hle (fun r hr => h r (by omega))]
        simp [hpN]
      · -- The interval ends exactly at the new top row.
        have hk1 : s + k = N + 1 := by omega
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · subst hk0
          have hnil : (List.range N).filter p = [] := by
            rw [List.filter_eq_nil_iff]
            intro a ha
            have haN : a < N := by simpa using ha
            intro hpa
            have := (h a (by omega)).mp hpa
            omega
          have hpN : p N = false := by
            by_contra hc
            have := (h N (by omega)).mp (by simpa using hc)
            omega
          simp [hnil, hpN]
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hpN : p N = true := (h N (by omega)).mpr ⟨by omega, by omega⟩
          have hih : (List.range N).filter p = List.range' s k' := by
            refine ih (by omega) (fun r hr => ?_)
            rw [h r (by omega)]
            omega
          rw [hih]
          simp only [hpN, List.filter_cons_of_pos, List.filter_nil]
          rw [List.range'_concat]
          have hN' : N = s + 1 * k' := by omega
          rw [hN']

end Soundness.Analysis
