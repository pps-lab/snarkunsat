import Verifier.V4.Proof.Counting

/-!
# The mask round of the ZK LogUp argument

In the ZK AIRs every instance's LogUp accumulator starts at a **mask** `d` (a hidden value the
prover commits in the main trace) instead of `0`, and the last-row constraint subtracts the
mask again after scaling by the shared challenge `γ` (the third extension element of the shared
squeeze, sampled together with `(α_L, β_L)`):

* first row: `acc[0] = d`;
* transition: `acc[i+1] = acc[i] + f(i)` (unchanged);
* last row: `terminal = acc[n−1] + f(n−1) + (γ − 1)·acc′`, where `acc′` is the accumulator on
  the next row, which wraps to row `0`, so `acc′ = acc[0] = d`.

So every terminal is `Σ_rows f + γ·d` (`terminal_eq_sum_masked`), the terminals of all shards
add to `B + γ·D` with `B` the joint LogUp sum and `D` the sum of the masks, and the verifier's
check `Σ terminals = 0` gives `B = 0` — hence `NetZero` — when `γ` is good for `(B, D)`:
`GammaRoundGood B D γ := (B + γ·D = 0 → B = 0)` (`netZero_joint_masked`).  For fixed `B`, `D`
at most one `γ` is bad (`card_bad_gamma_round`); with the LogUp pair, at most
`L·|K3| + |K3|²` triples `(α_L, β_L, γ)` are bad (`card_bad_shared_round3`), i.e.
`(logupNumerator + 1)·|K3|²` (`card_bad_shared_round_zk`).

Everything is stated abstractly (no ZK `Var`, no ZK AIRs): the counting lemmas over an
arbitrary finite field, then instantiated at `K3` without evaluating `Fintype.card K3`.  The
triple is `K3 × K3 × K3 = K3 × (K3 × K3)`, read `(α_L, β_L, γ) = (x.1, x.2.1, x.2.2)`.
-/

namespace Verifier.V4.Zk

open Finset Polynomial Soundness.Model Verifier

/-! ## The round predicate -/

/-- The mask challenge `γ` is good for the LogUp sum `B` and the mask sum `D`: `B + γ·D`
vanishes only if `B` does. -/
def GammaRoundGood {F : Type*} [Field F] (B D γ : F) : Prop := B + γ * D = 0 → B = 0

/-- `γ` is bad exactly when `B + γ·D = 0` although `B ≠ 0`. -/
theorem not_gammaRoundGood_iff {F : Type*} [Field F] (B D γ : F) :
    ¬ GammaRoundGood B D γ ↔ B + γ * D = 0 ∧ B ≠ 0 := by
  unfold GammaRoundGood; exact not_imp

/-! ## Counting, over any finite field -/

section Generic

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- For fixed `B`, `D`, at most one `γ` is bad: if `D = 0` none (`B + γ·0 = B ≠ 0`), else only
`γ = −B/D`. -/
theorem card_bad_gamma_round_field (B D : F) :
    (univ.filter fun γ : F => B + γ * D = 0 ∧ B ≠ 0).card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have hD : D ≠ 0 := by
    rintro rfl
    exact ha.2 (by simpa using ha.1)
  have h : (a - b) * D = 0 := by linear_combination ha.1 - hb.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hD)

/-- A predicate of the first two coordinates of a triple: `|{x | p (x.1, x.2.1)}| =
|{y | p y}| · |γ|`. -/
theorem card_filter_triple_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α × β → Prop) [DecidablePred p] :
    (univ.filter fun x : α × β × γ => p (x.1, x.2.1)).card =
      (univ.filter p).card * Fintype.card γ := by
  rw [← card_univ (α := γ), ← card_product]
  refine card_nbij' (fun x => ((x.1, x.2.1), x.2.2)) (fun y => (y.1.1, y.1.2, y.2))
    (fun x hx => ?_) (fun y hy => ?_) (fun x _ => rfl) (fun y _ => rfl)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
      Set.mem_ofPred_eq, Set.mem_univ, and_true]
    exact hx
  · simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
      Set.mem_ofPred_eq, Set.mem_univ, and_true] at hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact hy

/-- For any `B : F × F → F` and `D`, at most `|F|²` triples `(α, β, γ)` have
`B(α, β) + γ·D = 0 ≠ B(α, β)`: one `γ` per pair. -/
theorem card_filter_triple_gamma (B : F × F → F) (D : F) :
    (univ.filter fun x : F × F × F =>
      B (x.1, x.2.1) + x.2.2 * D = 0 ∧ B (x.1, x.2.1) ≠ 0).card ≤ Fintype.card F ^ 2 := by
  by_cases hD : D = 0
  · have h : (univ.filter fun x : F × F × F =>
        B (x.1, x.2.1) + x.2.2 * D = 0 ∧ B (x.1, x.2.1) ≠ 0) = ∅ := by
      refine filter_false_of_mem fun x _ => ?_
      rw [hD, mul_zero, add_zero]
      exact fun h => h.2 h.1
    rw [h, card_empty]; exact Nat.zero_le _
  · calc (univ.filter fun x : F × F × F =>
          B (x.1, x.2.1) + x.2.2 * D = 0 ∧ B (x.1, x.2.1) ≠ 0).card
        ≤ (univ.image fun y : F × F => (y.1, y.2, -B y / D)).card := by
          refine card_le_card fun x hx => ?_
          simp only [mem_filter, mem_univ, true_and] at hx
          refine mem_image.mpr ⟨(x.1, x.2.1), mem_univ _, ?_⟩
          have hg : x.2.2 = -B (x.1, x.2.1) / D := by
            rw [eq_div_iff hD]; linear_combination hx.1
          rw [← hg]
      _ ≤ (univ : Finset (F × F)).card := card_image_le
      _ = Fintype.card F ^ 2 := by rw [card_univ, Fintype.card_prod, sq]

/-- **The three-challenge bad set.**  If at most `L` pairs `(α, β)` are bad for LogUp, then for
any `B : F × F → F` (the LogUp sum as a function of the pair) and `D`, at most
`L·|F| + |F|²` triples `(α, β, γ)` are bad for LogUp or for the mask round. -/
theorem card_bad_shared_round3 (BadLogUp : F × F → Prop) [DecidablePred BadLogUp] {L : ℕ}
    (hL : (univ.filter BadLogUp).card ≤ L) (B : F × F → F) (D : F) :
    (univ.filter fun x : F × F × F => BadLogUp (x.1, x.2.1) ∨
      (B (x.1, x.2.1) + x.2.2 * D = 0 ∧ B (x.1, x.2.1) ≠ 0)).card ≤
      L * Fintype.card F + Fintype.card F ^ 2 := by
  rw [filter_or]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_filter_triple_gamma B D))
  rw [card_filter_triple_fst BadLogUp]
  exact Nat.mul_le_mul_right _ hL

end Generic

/-! ## At `K3` -/

/-- **The mask round** (`K3`): for fixed `B`, `D`, at most one `γ` is bad. -/
theorem card_bad_gamma_round (B D : K3) :
    (univ.filter fun γ : K3 => B + γ * D = 0 ∧ B ≠ 0).card ≤ 1 :=
  card_bad_gamma_round_field B D

open Classical in
/-- The mask round as the complement of `GammaRoundGood` (`K3`). -/
theorem card_not_gammaRoundGood (B D : K3) :
    (univ.filter fun γ : K3 => ¬ GammaRoundGood B D γ).card ≤ 1 := by
  refine (card_le_card fun γ hγ => ?_).trans (card_bad_gamma_round B D)
  simp only [mem_filter, mem_univ, true_and, not_gammaRoundGood_iff] at hγ ⊢
  exact hγ

open Classical in
/-- **The shared round of the ZK verifier** `(α_L, β_L, γ)` (`K3`).  For any shard shapes and
main/preprocessed polynomials of all `n` shards, any LogUp sum `B(α_L, β_L)` and any mask sum
`D` (all committed before the shared squeeze), at most
`logupNumerator n S · |K3| · |K3| + |K3|²` triples are bad: the LogUp pair is bad
(`card_bad_logup_round`, `≤ logupNumerator n S · |K3|` pairs) or `γ` is bad for `(B, D)`. -/
theorem card_bad_shared_round_zk (n : ℕ) (S : ℕ → ShardShape) (main pre : ℕ → ℕ → ℕ → Fp[X])
    (hairs : ∀ k < n, ∃ w, (S k).airs = shardAirs w) (B : K3 × K3 → K3) (D : K3) :
    (univ.filter fun x : K3 × K3 × K3 =>
      ¬ (LogUpRoundGood n S main pre x.1 x.2.1 ∧ GammaRoundGood (B (x.1, x.2.1)) D x.2.2)).card ≤
      logupNumerator n S * Fintype.card K3 * Fintype.card K3 + Fintype.card K3 ^ 2 := by
  have h := card_bad_shared_round3 (fun y : K3 × K3 => ¬ LogUpRoundGood n S main pre y.1 y.2)
    (card_bad_logup_round n S main pre hairs) B D
  refine (card_le_card fun x hx => ?_).trans h
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  rw [not_and_or, not_gammaRoundGood_iff] at hx
  exact hx

open Classical in
/-- `card_bad_shared_round_zk` with the numerator factored: `(logupNumerator n S + 1)·|K3|²`. -/
theorem card_bad_shared_round_zk' (n : ℕ) (S : ℕ → ShardShape) (main pre : ℕ → ℕ → ℕ → Fp[X])
    (hairs : ∀ k < n, ∃ w, (S k).airs = shardAirs w) (B : K3 × K3 → K3) (D : K3) :
    (univ.filter fun x : K3 × K3 × K3 =>
      ¬ (LogUpRoundGood n S main pre x.1 x.2.1 ∧ GammaRoundGood (B (x.1, x.2.1)) D x.2.2)).card ≤
      (logupNumerator n S + 1) * Fintype.card K3 ^ 2 := by
  refine (card_bad_shared_round_zk n S main pre hairs B D).trans (le_of_eq ?_)
  ring

/-! ## Masked telescoping -/

section Telescope

variable {M : Type*} [AddCommMonoid M]

/-- Telescoping from a mask: an accumulator that starts at `d` and grows by `R j` on each step
(the masked `telescope5`). -/
theorem telescope_masked {n : ℕ} (A R : ℕ → M) (d : M) (h0 : A 0 = d)
    (hstep : ∀ j, j + 1 < n → A (j + 1) = A j + R j) :
    ∀ j < n, A j = d + ∑ k ∈ Finset.range j, R k := by
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih => rw [hstep j hj, ih (by omega), Finset.sum_range_succ, add_assoc]

/-- The last row of a masked accumulator: `acc (n−1) + f (n−1) = d + Σ_{i<n} f i`. -/
theorem acc_last_masked {n : ℕ} (hn : 1 ≤ n) (acc f : ℕ → M) (d : M) (h0 : acc 0 = d)
    (hstep : ∀ i, i + 1 < n → acc (i + 1) = acc i + f i) :
    acc (n - 1) + f (n - 1) = d + ∑ i ∈ Finset.range n, f i := by
  rw [telescope_masked acc f d h0 hstep (n - 1) (by omega), add_assoc,
    ← Finset.sum_range_succ, Nat.sub_add_cancel hn]

end Telescope

/-- **The masked terminal.**  If the accumulator starts at the mask `d` (`acc 0 = d`), grows by
`f i` on every transition, and the last-row constraint reads `terminal = acc (n−1) + f (n−1) +
(γ − 1)·acc 0` (the next-row accumulator of the last row is row `0`'s), then
`terminal = Σ_{i<n} f i + γ·d`.  The unmasked `terminal_eq_sum` is the case `d = 0`. -/
theorem terminal_eq_sum_masked {n : ℕ} (hn : 1 ≤ n) (acc f : ℕ → K3) (d γ terminal : K3)
    (h0 : acc 0 = d) (hstep : ∀ i, i + 1 < n → acc (i + 1) = acc i + f i)
    (hlast : terminal = acc (n - 1) + f (n - 1) + (γ - 1) * acc 0) :
    terminal = (∑ i ∈ Finset.range n, f i) + γ * d := by
  rw [hlast, acc_last_masked hn acc f d h0 hstep, h0]
  ring

/-- `terminal_eq_sum_masked` with the last-row constraint in the form the accumulator proof
produces it: the next-row value of row `n − 1` is read at row `(n − 1 + 1) % n` (`hnext` of
`terminal_eq_sum`). -/
theorem terminal_eq_sum_masked_wrap {n : ℕ} (hn : 1 ≤ n) (acc f : ℕ → K3) (d γ terminal : K3)
    (h0 : acc 0 = d) (hstep : ∀ i, i + 1 < n → acc (i + 1) = acc i + f i)
    (hlast : terminal = acc (n - 1) + f (n - 1) + (γ - 1) * acc ((n - 1 + 1) % n)) :
    terminal = (∑ i ∈ Finset.range n, f i) + γ * d := by
  rw [Nat.sub_add_cancel hn, Nat.mod_self] at hlast
  exact terminal_eq_sum_masked hn acc f d γ terminal h0 hstep hlast

/-! ## Balanced buses from masked terminals -/

/-- **Masked bus sums** (finite index set): if the masked terminals `bus i + γ·d i` add to zero
and `γ` separates `Σ bus` from `Σ d`, then `Σ bus = 0`. -/
theorem sum_eq_zero_of_masked {ι : Type*} [Fintype ι] (bus d : ι → K3) (γ : K3)
    (hsum : ∑ i, (bus i + γ * d i) = 0)
    (hγ : ∑ i, bus i + γ * ∑ i, d i = 0 → ∑ i, bus i = 0) :
    ∑ i, bus i = 0 :=
  hγ (by rw [← hsum, Finset.sum_add_distrib, Finset.mul_sum])

/-- `sum_eq_zero_of_masked` with the hypothesis on `γ` as `GammaRoundGood`. -/
theorem sum_eq_zero_of_gammaRoundGood {ι : Type*} [Fintype ι] (bus d : ι → K3) (γ : K3)
    (hsum : ∑ i, (bus i + γ * d i) = 0) (hγ : GammaRoundGood (∑ i, bus i) (∑ i, d i) γ) :
    ∑ i, bus i = 0 :=
  sum_eq_zero_of_masked bus d γ hsum hγ

/-- The double list sum over shards `k < n` and instances `i < m k`, in the shape of
`netZero_joint`'s terminal hypothesis. -/
noncomputable def dsum (n : ℕ) (m : ℕ → ℕ) (g : ℕ → ℕ → K3) : K3 :=
  ((List.range n).map fun k => ((List.range (m k)).map (g k)).sum).sum

/-- `dsum` reads only the entries `k < n`, `i < m k`. -/
theorem dsum_congr {n : ℕ} {m : ℕ → ℕ} {g g' : ℕ → ℕ → K3}
    (h : ∀ k < n, ∀ i < m k, g k i = g' k i) : dsum n m g = dsum n m g' := by
  unfold dsum
  congr 1
  refine List.map_congr_left fun k hk => ?_
  congr 1
  exact List.map_congr_left fun i hi => h k (List.mem_range.mp hk) i (List.mem_range.mp hi)

/-- The double sum of masked terminals splits: `Σ (f + γ·d) = Σ f + γ·Σ d`. -/
theorem dsum_masked (n : ℕ) (m : ℕ → ℕ) (f d : ℕ → ℕ → K3) (γ : K3) :
    dsum n m (fun k i => f k i + γ * d k i) = dsum n m f + γ * dsum n m d := by
  unfold dsum
  rw [← List.sum_map_mul_left, ← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [← List.sum_map_mul_left, ← List.sum_map_add]

/-- **LogUp across shards with masks.**  Let `occs` be the joint occurrence list (all shards)
with LogUp sum `B = Σ_o m_o/denom(o)`, split over shards `k < n` and instances `i < m k` as
`B = Σ_{k,i} frac k i` (`hfrac`), and let each terminal be `frac k i + γ·dm k i`
(`terminal_eq_sum_masked`).  If the terminals add to zero (the verifier's check), the pair is
good for `occs` and `γ` is good for `(B, Σ dm)`, then every bus balances. -/
theorem netZero_joint_masked (occs : List Occ) (aL bL γ : K3) (n : ℕ) (m : ℕ → ℕ)
    (τs frac dm : ℕ → ℕ → K3) (hL : GoodLogUp occs aL bL)
    (hfrac : dsum n m frac = (occs.map fun o => ι3 o.mult / denom aL bL o).sum)
    (hτ : ∀ k < n, ∀ i < m k, τs k i = frac k i + γ * dm k i)
    (hγ : GammaRoundGood ((occs.map fun o => ι3 o.mult / denom aL bL o).sum) (dsum n m dm) γ)
    (hsum : dsum n m τs = 0) :
    NetZero occs := by
  apply hL.2
  apply hγ
  rw [← hfrac, ← dsum_masked, ← hsum]
  exact (dsum_congr hτ).symm

end Verifier.V4.Zk
