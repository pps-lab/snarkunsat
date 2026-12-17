import Verifier.Proof.Fri.Deep
import Verifier.Exec.Verify

/-!
# The FRI round bad sets and the per-round budget

* `betaBadSet gOf input L`: the bad folding challenges of one commit-phase round.  The
  log-arity of every round is chosen by the prover and absorbed only at the end of the commit
  phase, so when `β_r` is sampled neither the arity of round `r` nor the earlier ones (hence
  the log-size `n` of round `r`'s domain) are fixed: the set is the union, over every
  `n ≤ L` and `la ∈ {1, 2, 3}` (`la < n`), of the bad set of the folding curve of the function
  `gOf n la` that the round's commitment holds under that shape, with the reduced opening of
  height `n − la` rolled in.  At most `12·2^L` challenges (`card_betaBadSet_le`), within the
  budget numerator `64·2^{dmax+2}` (`betaBadSet_budget`).
* `betaGood_of_not_mem`: a challenge outside it is good for the round, whatever shape the
  prover claims later.
* `alphaBadSet_budget`: the bound `Σ_h 2·m_h·2^h` of `card_alphaBadSet_le` is within the
  budget numerator `Σ_i friTerms_i·2^{db_i+2}` when the terms of each height are at most the
  `friTerms` of the tables of that height.
-/

namespace Verifier.Fri

open Polynomial Finset Verifier.RS

variable {K : Type*} [Field K] [DecidableEq K]

/-- The bad folding challenges of one round, over every shape `(n, la)` the prover may claim
for it: `gOf n la` is the function the round's commitment holds when read as a layer of
log-size `n` folded with log-arity `la`; `input h` is the reduced opening of height `h`. -/
noncomputable def betaBadSet [Fintype K] (gOf : ℕ → ℕ → K → K) (input : ℕ → K → K) (L : ℕ) :
    Finset K :=
  (range (L + 1)).biUnion fun n => (Icc 1 3).biUnion fun la =>
    if la < n then
      curveBadSet (dom (n - la)) (2 ^ (n - la) / 2) (2 ^ la)
        (foldComps (gOf n la) n la (input (n - la)))
    else ∅

omit [Field K] [DecidableEq K] in
theorem sum_range_two_pow_lt (m : ℕ) : ∑ n ∈ range m, 2 ^ n < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, pow_succ]; omega

/-- **At most `12·2^L` bad folding challenges per round.** -/
theorem card_betaBadSet_le [Fintype K] (gOf : ℕ → ℕ → K → K) (input : ℕ → K → K) (L : ℕ) :
    (betaBadSet gOf input L).card ≤ 12 * 2 ^ L := by
  have hinner : ∀ n, ((Icc 1 3).biUnion fun la =>
      if la < n then
        curveBadSet (dom (n - la)) (2 ^ (n - la) / 2) (2 ^ la)
          (foldComps (gOf n la) n la (input (n - la)))
      else (∅ : Finset K)).card ≤ 6 * 2 ^ n := by
    intro n
    refine card_biUnion_le.trans ?_
    calc ∑ la ∈ Icc 1 3, (if la < n then
            curveBadSet (dom (n - la)) (2 ^ (n - la) / 2) (2 ^ la)
              (foldComps (gOf n la) n la (input (n - la)))
          else (∅ : Finset K)).card
        ≤ ∑ _la ∈ Icc 1 3, 2 * 2 ^ n := sum_le_sum fun la _ => by
          split_ifs with h
          · refine (card_curveBadSet_le _ _ _ _).trans ?_
            calc 2 * 2 ^ la * (dom (n - la) : Finset K).card ≤ 2 * 2 ^ la * 2 ^ (n - la) :=
                  Nat.mul_le_mul_left _ (card_dom_le _)
              _ = 2 * 2 ^ n := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' h.le]
          · simp
      _ = 6 * 2 ^ n := by simp; ring
  refine card_biUnion_le.trans ((sum_le_sum fun n _ => hinner n).trans ?_)
  rw [← mul_sum]
  have := sum_range_two_pow_lt (L + 1)
  rw [pow_succ] at this
  omega

/-- **A challenge outside `betaBadSet` is good for the round**, whatever log-arity
`la r ∈ {1, 2, 3}` the prover claims for it (and whatever the earlier ones were), provided
the committed function is the one the commitment holds under the claimed shape. -/
theorem betaGood_of_not_mem [Fintype K] {d : Run K} (hv : d.Valid) {r : ℕ} (hr : r < d.R)
    {gOf : ℕ → ℕ → K → K} (hg : d.g r = gOf (d.height r) (d.la r))
    (hla : 1 ≤ d.la r ∧ d.la r ≤ 3) (hβ : d.beta r ∉ betaBadSet gOf d.input d.L) :
    d.BetaGood r := by
  intro hbad
  apply hβ
  have h1 := d.height_succ hv hr
  have h2 := (d.e_add_height hv (by omega : r + 1 ≤ d.R)).2
  have hlt : d.la r < d.height r := by omega
  have hsub : d.height (r + 1) = d.height r - d.la r := by omega
  refine mem_biUnion.2 ⟨d.height r, mem_range.2 (by unfold Run.height; omega), ?_⟩
  refine mem_biUnion.2 ⟨d.la r, mem_Icc.2 hla, ?_⟩
  rw [ite_eq_left hlt, mem_curveBadSet, ← hsub, ← hg]
  exact hbad

/-! ## The budget -/

/-- The second FRI budget numerator. -/
theorem friRoundNumerators_one (db : ℕ → ℕ) :
    (friRoundNumerators db).getD 1 0 = 64 * 2 ^ (maxDb db + 2) := by
  simp only [friRoundNumerators, List.getD_cons_succ, List.getD_cons_zero]

/-- The folding bad sets are within the budget (`logMax = dmax + 1`). -/
theorem betaBadSet_budget [Fintype K] (gOf : ℕ → ℕ → K → K) (input : ℕ → K → K)
    {L : ℕ} (db : ℕ → ℕ) (hL : L ≤ maxDb db + 1) :
    (betaBadSet gOf input L).card ≤ (friRoundNumerators db).getD 1 0 := by
  rw [friRoundNumerators_one]
  refine (card_betaBadSet_le gOf input L).trans ?_
  have : 2 ^ L ≤ 2 ^ (maxDb db + 2) := Nat.pow_le_pow_right two_pos (by omega)
  omega

omit [Field K] [DecidableEq K] in
theorem foldl_range_add (f : ℕ → ℕ) (n a : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) a = a + ∑ i ∈ range n, f i := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; simp [add_assoc]

/-- The first FRI budget numerator, as a sum over the five tables. -/
theorem friRoundNumerators_zero (db : ℕ → ℕ) :
    (friRoundNumerators db).getD 0 0 =
      ∑ i ∈ range 5, (airs.getD i default).friTerms * 2 ^ (db i + 2) := by
  simp only [friRoundNumerators, List.getD_cons_zero, sumTables]
  rw [foldl_range_add (fun i => (airs.getD i default).friTerms * 2 ^ (db i + 2)), zero_add]

/-- **The batching bad set is within the budget**, when the number of terms of each opened
height `h` is at most the `friTerms` of the tables of height `h = db_i + 1`. -/
theorem alphaBadSet_budget [Fintype K] (o : Openings K) (s : K) (H : Finset ℕ)
    (db : ℕ → ℕ)
    (hm : ∀ h ∈ H, o.m h ≤ ∑ i ∈ (range 5).filter (fun i => db i + 1 = h),
      (airs.getD i default).friTerms) :
    (o.alphaBadSet s H).card ≤ (friRoundNumerators db).getD 0 0 := by
  rw [friRoundNumerators_zero]
  refine (o.card_alphaBadSet_le s H).trans ?_
  set t : ℕ → ℕ := fun i => (airs.getD i default).friTerms * 2 ^ (db i + 2)
  set s5 := (range 5).filter fun i => db i + 1 ∈ H
  calc ∑ h ∈ H, 2 * o.m h * 2 ^ h
      ≤ ∑ h ∈ H, ∑ i ∈ s5.filter (fun i => db i + 1 = h), t i := by
        refine sum_le_sum fun h hh => ?_
        have hfil : s5.filter (fun i => db i + 1 = h) =
            (range 5).filter (fun i => db i + 1 = h) := by
          rw [filter_filter]
          refine filter_congr fun i _ => ⟨fun h' => h'.2, fun h' => ⟨h' ▸ hh, h'⟩⟩
        rw [hfil]
        calc 2 * o.m h * 2 ^ h = (2 * 2 ^ h) * o.m h := by ring
          _ ≤ (2 * 2 ^ h) * ∑ i ∈ (range 5).filter (fun i => db i + 1 = h),
                (airs.getD i default).friTerms := Nat.mul_le_mul_left _ (hm h hh)
          _ = ∑ i ∈ (range 5).filter (fun i => db i + 1 = h), t i := by
                rw [mul_sum]
                refine sum_congr rfl fun i hi => ?_
                rw [(mem_filter.1 hi).2.symm]
                simp only [t, pow_succ]; ring
    _ = ∑ i ∈ s5, t i := sum_fiberwise_of_maps_to (fun i hi => (mem_filter.1 hi).2) t
    _ ≤ ∑ i ∈ range 5, t i := sum_le_sum_of_subset (filter_subset _ _)

end Verifier.Fri
