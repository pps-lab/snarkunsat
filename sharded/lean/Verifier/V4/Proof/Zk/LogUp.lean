import Verifier.V4.Proof.Zk.Rowwise

/-!
# LogUp across ZK shards, with the terminal mask

The ZK copy of `V4/Proof/LogUp.lean`.  In each ZK shard, on every row the fraction pin of a
lookup column says `f = m / term` (the pins read no ZK variable, so the non-ZK `pin_solved`
applies), and the **masked** accumulator (`zkAccumulatorConstraints`: `acc₀ = d`,
`acc' = acc + Σ f`, `terminal = acc + Σ f + (γ − 1)·acc'` on the last row, whose next row is
row `0`) makes each instance's terminal `Σ_rows f + γ·d` with `d = maskPolyK3(1)`, the row-0
mask offset (`terminal_eq_sum_zk`, through `terminal_eq_sum_masked_wrap`).  The verifier checks
that the terminals of all shards add to zero; with the shared `(α_L, β_L)` good for the joint
occurrences and `γ` good for the joint LogUp sum against the sum of the masks
(`GammaRoundGood`), every bus balances (`netZero_joint_zk`, through `netZero_joint_masked`).
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Polynomial Soundness.Model Verifier Verifier.V4

/-! ## The fraction pins read no ZK variable -/

/-- Neither `mask` nor `γ`. -/
def noMaskGamma : Var → Bool
  | .mask => false
  | .gamma => false
  | _ => true

theorem iop_all_pins_noMaskGamma : ∀ a ∈ zkShardAirs true ++ zkShardAirs false,
    ∀ c < a.lookups.length, (fractionPin c (a.lookups.getD c default)).varsOK noMaskGamma = true := by
  decide

variable (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3Zk)

/-- The ZK AIR variables of instance `i` on row `j`, through the polynomials. -/
noncomputable def rowKZk (i j : ℕ) : Var → K3 := fun v =>
  (polyAssignZk O S τ ch i v).eval (ι3 (ωF (S.db i) ^ j))

theorem rowKZk_eq (i j : ℕ) (v : Var) (hv : noMaskGamma v = true) :
    rowKZk O S τ ch i j v = rowK O S τ ⟨ch.alphaL, ch.betaL, ch.alpha, ch.zeta⟩ i j v := by
  unfold rowKZk rowK
  rw [polyAssignZk_of_ne O S τ ch i v (by rintro rfl; exact Bool.noConfusion hv)
    (by rintro rfl; exact Bool.noConfusion hv)]

/-- **The masked terminal**: the terminal of a ZK instance is the LogUp sum of its table's
occurrences plus `γ` times its row-0 mask offset. -/
theorem terminal_eq_sum_zk {w : Bool} (hairs : S.airs = zkShardAirs w) (i : ℕ)
    (hi : i < S.airs.length) (hdb : S.db i ≤ 32)
    (hvan : ∀ j < 2 ^ S.db i, ∀ C ∈ zkConstraints (S.air i),
      (C.eval (polyAssignZk O S τ ch i)).eval (ι3 (ωF (S.db i) ^ j)) = 0)
    (hden : ∀ o ∈ tableOccs (S.air i) (2 ^ S.db i) (mainCell O S i) (preCell O S i) (S.pub i),
      denom ch.alphaL ch.betaL o ≠ 0) :
    τ i = ((tableOccs (S.air i) (2 ^ S.db i) (mainCell O S i) (preCell O S i)
      (S.pub i)).map fun o => ι3 o.mult / denom ch.alphaL ch.betaL o).sum +
      ch.gamma * (maskPolyK3 O S i).eval 1 := by
  have hi' : i < (zkShardAirs w).length := hairs ▸ hi
  have hSa : S.air i = (zkShardAirs w).getD i default := by simp only [ShardShape.air, hairs]
  have hls := iop_lookups_nonempty hi'
  have hpinsOK := iop_all_pins_noMaskGamma _ (iop_air_mem hi')
  rw [← hSa] at hls hpinsOK
  set ch' : ChallengesK3 := ⟨ch.alphaL, ch.betaL, ch.alpha, ch.zeta⟩ with hch'
  set a := S.air i with ha
  set ls := a.lookups with hls_def
  set n := 2 ^ S.db i with hn
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hlog : zkLogupConstraints ls = ((List.range ls.length).map fun c =>
      fractionPin c (ls.getD c default)) ++ zkAccumulatorConstraints ls := by
    rw [zkLogupConstraints, ite_eq_right]
    intro h; exact hls (List.isEmpty_iff.mp h)
  have hv : ∀ j < n, ∀ C ∈ zkLogupConstraints ls, C.eval (rowKZk O S τ ch i j) = 0 := by
    intro j hj C hC
    have := hvan j hj C (List.mem_append_right _ hC)
    rwa [Expr.eval_polyEval] at this
  set P : ℕ → ℕ → K3 := fun c j => rowKZk O S τ ch i j (.perm false c) with hP
  set R : ℕ → K3 := fun j => ∑ c ∈ Finset.range ls.length, P (c + 1) j with hR
  set f : Occ → K3 := fun o => ι3 o.mult / denom ch.alphaL ch.betaL o with hf_def
  have hfrac : ∀ j < n, ∀ c < ls.length,
      P (c + 1) j = ((lookupOccs O S i j (ls.getD c default)).map f).sum := by
    intro j hj c hc
    have hl : ls.getD c default ∈ ls := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
      exact List.getElem_mem hc
    have hl' : ls.getD c default ∈ ((zkShardAirs w).getD i default).lookups := by
      rw [← hSa]; exact hl
    obtain ⟨h1, h2, h3⟩ := iop_lookups_wf hi' _ hl'
    have hpinZ : (fractionPin c (ls.getD c default)).eval (rowKZk O S τ ch i j) = 0 :=
      hv j hj _ (by
        rw [hlog]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))
    have hpin : (fractionPin c (ls.getD c default)).eval (rowK O S τ ch' i j) = 0 := by
      rw [← Expr.eval_congr noMaskGamma _ _ (fun v hv => rowKZk_eq O S τ ch i j v hv) _
        (hpinsOK c hc)]
      exact hpinZ
    have := pin_solved O S τ ch' hdb c _ h1 h2 h3 (Or.inl (iop_lookups_small hi' _ hl'))
      (fun o ho => by
        apply hden
        simp only [tableOccs, List.mem_flatMap, List.mem_range]
        exact ⟨j, hj, by rw [rowOccs_eq]; exact List.mem_flatMap.mpr ⟨_, hl, ho⟩⟩) hpin
    exact this
  have hrow : ∀ j < n,
      R j = ((rowOccs a n (mainCell O S i) (preCell O S i) (S.pub i) j).map f).sum := by
    intro j hj
    rw [rowOccs_eq, List.flatMap, List.map_flatten, List.sum_flatten]
    simp only [List.map_map]
    rw [list_map_sum_eq_range5 _ default]
    refine Finset.sum_congr rfl fun c hc => ?_
    exact hfrac j hj c (Finset.mem_range.mp hc)
  have hsum_eval : ∀ j, (Expr.sum ((List.range ls.length).map fun c =>
      Expr.var (.perm false (c + 1)))).eval (rowKZk O S τ ch i j) = R j := by
    intro j
    rw [Expr.eval_sum, List.map_map]
    exact list_map_range_sum _ _
  have hacc_mem : ∀ C ∈ zkAccumulatorConstraints ls, C ∈ zkLogupConstraints ls := fun C hC => by
    rw [hlog]; exact List.mem_append_right _ hC
  set rowSumE := Expr.sum ((List.range ls.length).map fun c => Expr.var (.perm false (c + 1)))
  have hA : zkAccumulatorConstraints ls =
      [isFirst * (Expr.var (.perm false 0) - Expr.var .mask),
       isTrans * (Expr.var (.perm true 0) - Expr.var (.perm false 0) - rowSumE),
       isLastRow * (Expr.var .terminal - Expr.var (.perm false 0) - rowSumE -
         (Expr.var .gamma - 1) * Expr.var (.perm true 0))] := rfl
  have hnext : ∀ j c, rowKZk O S τ ch i j (.perm true c) = P c ((j + 1) % n) := by
    intro j c
    simp only [hP, rowKZk, polyAssignZk, polyAssign, shiftK3_eval, shift_row3 hdb]
    rfl
  have h0 : P 0 0 = (maskPolyK3 O S i).eval 1 := by
    have := hv 0 (by omega) _ (hacc_mem (isFirst * (Expr.var (.perm false 0) - Expr.var .mask))
      (by simp [hA]))
    simp only [isFirst, Expr.eval_hmul, Expr.eval_hsub, Expr.eval_var] at this
    have hsel : rowKZk O S τ ch i 0 .isFirst = ((2 ^ S.db i : ℕ) : K3) := by
      simp only [rowKZk, polyAssignZk, polyAssign]
      rw [isFirst_row3 hdb (by omega)]; simp
    have hm : rowKZk O S τ ch i 0 .mask = (maskPolyK3 O S i).eval 1 := by
      simp [rowKZk, polyAssignZk]
    rw [hsel, hm] at this
    have := (mul_eq_zero.mp this).resolve_left (two_pow_ne_zero_K3 hdb)
    simp only [hP]; linear_combination this
  have hstep : ∀ j, j + 1 < n → P 0 (j + 1) = P 0 j + R j := by
    intro j hj
    have := hv j (by omega) _ (hacc_mem
      (isTrans * (Expr.var (.perm true 0) - Expr.var (.perm false 0) - rowSumE)) (by simp [hA]))
    simp only [isTrans, Expr.eval_hmul, Expr.eval_hsub, Expr.eval_var, hsum_eval, hnext,
      Nat.mod_eq_of_lt hj] at this
    have hsel : rowKZk O S τ ch i j .isTrans ≠ 0 := by
      simp only [rowKZk, polyAssignZk, polyAssign, eval_sub, eval_X, eval_C]
      rw [Ne, isTrans_row3 hdb (by omega)]; omega
    have := (mul_eq_zero.mp this).resolve_left hsel
    simp only [hP]; linear_combination this
  have hlast : τ i = P 0 (n - 1) + R (n - 1) + (ch.gamma - 1) * P 0 ((n - 1 + 1) % n) := by
    have := hv (n - 1) (by omega) _ (hacc_mem
      (isLastRow * (Expr.var .terminal - Expr.var (.perm false 0) - rowSumE -
        (Expr.var .gamma - 1) * Expr.var (.perm true 0))) (by simp [hA]))
    simp only [isLastRow, Expr.eval_hmul, Expr.eval_hsub, Expr.eval_var, Expr.eval_one,
      hsum_eval, hnext] at this
    have hsel : rowKZk O S τ ch i (n - 1) .isLast ≠ 0 := by
      simp only [rowKZk, polyAssignZk, polyAssign]
      rw [Ne, isLast_row3 hdb (by omega)]; omega
    have := (mul_eq_zero.mp this).resolve_left hsel
    have ht : rowKZk O S τ ch i (n - 1) .terminal = τ i := by simp [rowKZk, polyAssignZk, polyAssign]
    have hg : rowKZk O S τ ch i (n - 1) .gamma = ch.gamma := by simp [rowKZk, polyAssignZk]
    rw [ht, hg] at this
    simp only [hP]; linear_combination this
  have hτ : τ i = (∑ j ∈ Finset.range n, R j) + ch.gamma * (maskPolyK3 O S i).eval 1 :=
    terminal_eq_sum_masked_wrap hn1 (P 0) R _ ch.gamma (τ i) h0 hstep hlast
  rw [hτ, tableOccs, List.flatMap, List.map_flatten, List.sum_flatten]
  simp only [List.map_map]
  rw [list_map_range_sum]
  congr 1
  exact Finset.sum_congr rfl fun j hj => hrow j (Finset.mem_range.mp hj)

/-- A double list sum over `k < n`, `i < m k`, as a double finset sum. -/
theorem dsum_eq_sum (n : ℕ) (m : ℕ → ℕ) (g : ℕ → ℕ → K3) :
    dsum n m g = ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (m k), g k i := by
  unfold dsum
  rw [list_map_range_sum]
  exact Finset.sum_congr rfl fun k _ => list_map_range_sum _ _

/-- **LogUp across ZK shards, masked.**  If in every ZK shard every ZK constraint vanishes on
every row, every shard uses the shared `(α_L, β_L, γ)`, the terminals of all shards add to
zero, the shared pair is good for the joint occurrences and `γ` is good for the joint LogUp sum
against the sum of the row-0 masks, then every bus balances over all shards. -/
theorem netZero_joint_zk (n : ℕ) (Sh : ℕ → ShardShape) (Ob : ℕ → Oracles) (τs : ℕ → ℕ → K3)
    (chs : ℕ → ChallengesK3Zk) (aL bL γ : K3) (w : ℕ → Bool)
    (hairs : ∀ k < n, (Sh k).airs = zkShardAirs (w k))
    (hdb : ∀ k < n, ∀ i < (Sh k).airs.length, (Sh k).db i ≤ 32)
    (hch : ∀ k < n, (chs k).alphaL = aL ∧ (chs k).betaL = bL ∧ (chs k).gamma = γ)
    (hvan : ∀ k < n, ∀ i < (Sh k).airs.length, ∀ j < 2 ^ (Sh k).db i,
      ∀ C ∈ zkConstraints ((Sh k).air i),
      (C.eval (polyAssignZk (Ob k) (Sh k) (τs k) (chs k) i)).eval
        (ι3 (ωF ((Sh k).db i) ^ j)) = 0)
    (hL : GoodLogUp (jointOccs n Sh Ob) aL bL)
    (hγ : GammaRoundGood (logupSum (jointOccs n Sh Ob) aL bL)
      (maskSum n Sh fun k => (Ob k).main) γ)
    (hsum : dsum n (fun k => (Sh k).airs.length) τs = 0) :
    NetZero (jointOccs n Sh Ob) := by
  set m : ℕ → ℕ := fun k => (Sh k).airs.length
  set f : Occ → K3 := fun o => ι3 o.mult / denom aL bL o
  set frac : ℕ → ℕ → K3 := fun k i => ((tableOccs ((Sh k).air i) (2 ^ (Sh k).db i)
    (mainCell (Ob k) (Sh k) i) (preCell (Ob k) (Sh k) i) ((Sh k).pub i)).map f).sum
  set dm : ℕ → ℕ → K3 := fun k i => (maskPolyK3 (Ob k) (Sh k) i).eval 1
  have hfrac : dsum n m frac = ((jointOccs n Sh Ob).map f).sum := by
    unfold dsum
    rw [jointOccs, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
      List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply]
    rw [shardOccs, shardOccsOf, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
      List.map_map]
    rfl
  have hτ : ∀ k < n, ∀ i < m k, τs k i = frac k i + γ * dm k i := by
    intro k hk i hi
    obtain ⟨ha, hb, hg⟩ := hch k hk
    have := terminal_eq_sum_zk (Ob k) (Sh k) (τs k) (chs k) (hairs k hk) i hi (hdb k hk i hi)
      (hvan k hk i hi) (fun o ho => by
        rw [ha, hb]
        exact hL.1 o (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
          List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ho⟩⟩))
    rw [this, ha, hb, hg]
  have hD : dsum n m dm = maskSum n Sh fun k => (Ob k).main := by
    rw [dsum_eq_sum]
    rfl
  refine netZero_joint_masked (jointOccs n Sh Ob) aL bL γ n m τs frac dm hL hfrac hτ ?_ hsum
  rw [hD]
  exact hγ

end Verifier.V4.Zk
