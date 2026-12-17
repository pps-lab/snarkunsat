import Mathlib.Tactic

/-!
# The constant arithmetic of the sharded v4 soundness bound

Over `ℚ`, with `p` (the field size) abstract, `p ≥ 15·2^60`, and every large power of two
kept symbolic (no large numeral is evaluated by the kernel).

* `queryDensity p = (2^-22 + 1/p) · ((3/4)·(1 + 2^32/p))^256`: the fraction of chains that
  pass the query phase of a far FRI instance (proof of work `22` bits; `256` indices each in a
  set of at most `3/4·2^L` residues, `L ≤ 32`, with the `≤ 2^L/p` bias of `sample_bits`).
* `queryDensity_le`: `queryDensity p ≤ (57/64) / 2^128`.  (The exact value is
  `≈ 2^-22 · (3/4)^256 = 2^-128.2496 ≈ 0.8411 / 2^128`.)
* `final_arith`: for `T < 2^128` and `N = p^12`,
  `T/2^240 + T·((2^-134 + queryDensity p)·N^43/(N − L)^43 + 42·L/(N − L)) ≤ T / 2^128`,
  `L = T + 42`: collisions, then the chain union bound (`prob_chain_sharp` with `k = 42`).
  Per query: `(57/64 + 1/64)·(17/16) + 1/64 + 1/64 = 1018/1024 ≈ 0.9941 ≤ 1` (in units of
  `2^-128`; the round term is the per-round guard `2^-134 = 2^-6 · 2^-128` of `Ipm/Bad.lean`).
-/

namespace Verifier.V4.Ipm

/-- The fraction of `43`-state chains whose `257` samples pass the proof of work and land
`256` times in a set of at most `3/4` of the residues mod `2^L` (`L ≤ 32`). -/
noncomputable def queryDensity (p : ℚ) : ℚ :=
  (1 / 2 ^ 22 + 1 / p) * (3 / 4 * (1 + 2 ^ 32 / p)) ^ 256

/-- `(3/4 + 2^-20)^256 ≤ (7/8) / 2^106`, by repeated squaring with small rationals. -/
theorem pow256_le (x : ℚ) (hx0 : 0 ≤ x) (hx : x ≤ 3 / 4 + 1 / 2 ^ 20) :
    x ^ 256 ≤ 7 / 8 / 2 ^ 106 := by
  have h2 : x ^ 2 ≤ 5625015 / 10 ^ 7 := by
    calc x ^ 2 ≤ (3 / 4 + 1 / 2 ^ 20) ^ 2 := pow_le_pow_left₀ hx0 hx 2
      _ ≤ 5625015 / 10 ^ 7 := by norm_num
  have h4 : x ^ 4 ≤ 3164080 / 10 ^ 7 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ ≤ (5625015 / 10 ^ 7) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ ≤ 3164080 / 10 ^ 7 := by norm_num
  have h8 : x ^ 8 * 2 ^ 3 ≤ 801 / 1000 := by
    calc x ^ 8 * 2 ^ 3 = (x ^ 4) ^ 2 * 2 ^ 3 := by ring
      _ ≤ (3164080 / 10 ^ 7) ^ 2 * 2 ^ 3 := by
          gcongr
      _ ≤ 801 / 1000 := by norm_num
  set s := x ^ 8 * 2 ^ 3 with hs
  have hs0 : 0 ≤ s := by positivity
  have s2 : s ^ 2 ≤ 6417 / 10000 := by
    calc s ^ 2 ≤ (801 / 1000) ^ 2 := pow_le_pow_left₀ hs0 h8 2
      _ ≤ 6417 / 10000 := by norm_num
  have s4 : s ^ 4 ≤ 4118 / 10000 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ (6417 / 10000) ^ 2 := pow_le_pow_left₀ (by positivity) s2 2
      _ ≤ 4118 / 10000 := by norm_num
  have s8 : s ^ 8 ≤ 1696 / 10000 := by
    calc s ^ 8 = (s ^ 4) ^ 2 := by ring
      _ ≤ (4118 / 10000) ^ 2 := pow_le_pow_left₀ (by positivity) s4 2
      _ ≤ 1696 / 10000 := by norm_num
  have s16 : s ^ 16 ≤ 2877 / 100000 := by
    calc s ^ 16 = (s ^ 8) ^ 2 := by ring
      _ ≤ (1696 / 10000) ^ 2 := pow_le_pow_left₀ (by positivity) s8 2
      _ ≤ 2877 / 100000 := by norm_num
  have s32 : s ^ 32 ≤ 7 / 8 / 2 ^ 10 := by
    calc s ^ 32 = (s ^ 16) ^ 2 := by ring
      _ ≤ (2877 / 100000) ^ 2 := pow_le_pow_left₀ (by positivity) s16 2
      _ ≤ 7 / 8 / 2 ^ 10 := by norm_num
  have e : x ^ 256 = s ^ 32 / 2 ^ 96 := by
    rw [hs, mul_pow, ← pow_mul, ← pow_mul, eq_div_iff (by positivity)]
  rw [e, div_le_iff₀ (by positivity)]
  calc s ^ 32 ≤ 7 / 8 / 2 ^ 10 := s32
    _ = 7 / 8 / 2 ^ 106 * 2 ^ 96 := by
      rw [show (106 : ℕ) = 10 + 96 from rfl, pow_add]
      field_simp

/-- **The query-phase density** is at most `(57/64) / 2^128` for `p ≥ 15·2^60`. -/
theorem queryDensity_le (p : ℚ) (hp : 15 * 2 ^ 60 ≤ p) :
    queryDensity p ≤ 57 / 64 / 2 ^ 128 := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have h63 : (2 : ℚ) ^ 63 ≤ p := le_trans (by
    rw [show (63 : ℕ) = 3 + 60 from rfl, pow_add]; gcongr; norm_num) hp
  have hi : 1 / p ≤ 1 / 2 ^ 63 := one_div_le_one_div_of_le (by positivity) h63
  have hb : 2 ^ 32 / p ≤ 1 / 2 ^ 31 := by
    rw [div_le_div_iff₀ hp0 (by positivity)]
    calc (2 : ℚ) ^ 32 * 2 ^ 31 = 2 ^ 63 := by rw [← pow_add]
      _ ≤ 1 * p := by linarith
  have ha0 : 0 ≤ 3 / 4 * (1 + 2 ^ 32 / p) := by positivity
  have ha : 3 / 4 * (1 + 2 ^ 32 / p) ≤ 3 / 4 + 1 / 2 ^ 20 := by
    have : (3 : ℚ) / 4 * (1 / 2 ^ 31) ≤ 1 / 2 ^ 20 := by norm_num
    nlinarith
  have hpow := pow256_le _ ha0 ha
  have hf : 1 / 2 ^ 22 + 1 / p ≤ 1 / 2 ^ 22 * (1 + 1 / 2 ^ 41) := by
    have : (1 : ℚ) / 2 ^ 22 * (1 + 1 / 2 ^ 41) = 1 / 2 ^ 22 + 1 / 2 ^ 63 := by
      rw [mul_add, mul_one, one_div_mul_one_div, ← pow_add]
    rw [this]; linarith
  unfold queryDensity
  calc (1 / 2 ^ 22 + 1 / p) * (3 / 4 * (1 + 2 ^ 32 / p)) ^ 256
      ≤ (1 / 2 ^ 22 * (1 + 1 / 2 ^ 41)) * (7 / 8 / 2 ^ 106) :=
        mul_le_mul hf hpow (pow_nonneg ha0 _) (by positivity)
    _ = 7 / 8 * (1 + 1 / 2 ^ 41) / 2 ^ 128 := by
        rw [show (128 : ℕ) = 22 + 106 from rfl, pow_add]
        field_simp
    _ ≤ 57 / 64 / 2 ^ 128 := by
        gcongr
        norm_num

/-- Bernoulli: `(1 − u)^n ≥ 1 − n·u` for `0 ≤ u ≤ 1`. -/
theorem one_sub_pow_ge (u : ℚ) (hu1 : u ≤ 1) (n : ℕ) : 1 - n * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ (1 - u) ^ n := pow_nonneg (by linarith) n
    rw [pow_succ]
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℚ) ≤ 1 - u)
    have h2 : 0 ≤ (n : ℚ) * u ^ 2 := by positivity
    calc 1 - ((n : ℚ) + 1) * u ≤ (1 - n * u) * (1 - u) := by nlinarith
      _ ≤ (1 - u) ^ n * (1 - u) := h1

/-- `N^43 / (N − L)^43 ≤ 17/16` when `731·L ≤ N`. -/
theorem ratio_pow_le (N L : ℚ) (_hL : 0 ≤ L) (hNL : 731 * L ≤ N) (hN : 0 < N) :
    N ^ 43 / (N - L) ^ 43 ≤ 17 / 16 := by
  have hu : L / N ≤ 1 / 731 := by
    rw [div_le_div_iff₀ hN (by norm_num)]; linarith
  have hb := one_sub_pow_ge (L / N) (by linarith) 43
  have h17 : (16 : ℚ) / 17 ≤ (1 - L / N) ^ 43 := by push_cast at hb; linarith
  have heq : (N - L) ^ 43 = N ^ 43 * (1 - L / N) ^ 43 := by
    rw [← mul_pow]; congr 1; field_simp
  have hNL0 : 0 < (N - L) ^ 43 := by
    rw [heq]; exact mul_pos (pow_pos hN _) (lt_of_lt_of_le (by norm_num) h17)
  rw [div_le_iff₀ hNL0, heq]
  have hN43 : 0 ≤ N ^ 43 := by positivity
  nlinarith

/-- **The constant arithmetic, abstractly** (`x = 2^128`, `y = 2^240`, `N = p^12`,
`L = T + 42`). -/
theorem arith_core (N L T x y q : ℚ) (hx : 1 ≤ x) (hT0 : 0 ≤ T) (hL0 : 0 < L)
    (hN : 2 ^ 13 * x * L ≤ N) (hy : 64 * x ≤ y) (_hq0 : 0 ≤ q) (hq : q ≤ 57 / 64 / x) :
    T / y + T * ((1 / (2 ^ 6 * x) + q) * N ^ 43 / (N - L) ^ (42 + 1) +
      42 * L / (N - L)) ≤ T / x := by
  have hx0 : 0 < x := by linarith
  have hxL : 0 < x * L := mul_pos hx0 hL0
  have hNL : 0 < N - L := by nlinarith
  have hN0 : 0 < N := by linarith
  have hratio := ratio_pow_le N L hL0.le (by nlinarith) hN0
  have e1 : (1 / (2 ^ 6 * x) + q) * N ^ 43 / (N - L) ^ (42 + 1) ≤
      (1 / (2 ^ 6 * x) + 57 / 64 / x) * (17 / 16) := by
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith) hratio (by positivity) (by positivity)
  have e2 : 42 * L / (N - L) ≤ 1 / 64 / x := by
    rw [div_div, div_le_div_iff₀ hNL (by positivity)]
    nlinarith
  have e3 : T / y ≤ T * (1 / 64 / x) := by
    rw [mul_div_assoc', mul_one_div, div_div]
    exact div_le_div_of_nonneg_left hT0 (by positivity) hy
  have key : (1 / (2 ^ 6 * x) + 57 / 64 / x) * (17 / 16) + 1 / 64 / x + 1 / 64 / x ≤ 1 / x := by
    have e : (1 / (2 ^ 6 * x) + 57 / 64 / x) * (17 / 16) + 1 / 64 / x + 1 / 64 / x =
        ((1 / 2 ^ 6 + 57 / 64) * (17 / 16) + 1 / 64 + 1 / 64) / x := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by norm_num) hx0.le
  calc T / y + T * ((1 / (2 ^ 6 * x) + q) * N ^ 43 / (N - L) ^ (42 + 1) + 42 * L / (N - L))
      ≤ T * (1 / 64 / x) + T * ((1 / (2 ^ 6 * x) + 57 / 64 / x) * (17 / 16) + 1 / 64 / x) := by
        gcongr
    _ = T * ((1 / (2 ^ 6 * x) + 57 / 64 / x) * (17 / 16) + 1 / 64 / x + 1 / 64 / x) := by ring
    _ ≤ T * (1 / x) := by gcongr
    _ = T / x := by ring

/-- **The constant arithmetic.** -/
theorem final_arith (p T : ℕ) (hp : 15 * 2 ^ 60 ≤ p) (hT : T < 2 ^ 128) :
    (T : ℚ) / 2 ^ 240 +
      (T : ℚ) * ((1 / 2 ^ 134 + queryDensity p) * ((p : ℚ) ^ 12) ^ 43 /
          ((p : ℚ) ^ 12 - ((T + 42 : ℕ) : ℚ)) ^ (42 + 1) +
        ((42 : ℕ) : ℚ) * ((T + 42 : ℕ) : ℚ) / ((p : ℚ) ^ 12 - ((T + 42 : ℕ) : ℚ))) ≤
      (T : ℚ) / 2 ^ 128 := by
  have hpq : (15 * 2 ^ 60 : ℚ) ≤ p := by exact_mod_cast hp
  have hp63 : (2 : ℚ) ^ 63 ≤ p := le_trans (by
    rw [show (63 : ℕ) = 3 + 60 from rfl, pow_add]; gcongr; norm_num) hpq
  have hTq : (T : ℚ) ≤ 2 ^ 128 := by exact_mod_cast hT.le
  have hL : ((T + 42 : ℕ) : ℚ) ≤ 2 ^ 129 := by
    push_cast
    have h42 : (42 : ℚ) ≤ 2 ^ 128 :=
      le_trans (by norm_num : (42 : ℚ) ≤ 2 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    calc (T : ℚ) + 42 ≤ 2 ^ 128 + 2 ^ 128 := by linarith
      _ = 2 ^ 129 := by rw [pow_succ]; ring
  have hN756 : (2 : ℚ) ^ 756 ≤ (p : ℚ) ^ 12 := by
    rw [show (756 : ℕ) = 63 * 12 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hp63 12
  have hN : 2 ^ 13 * 2 ^ 128 * ((T + 42 : ℕ) : ℚ) ≤ (p : ℚ) ^ 12 := by
    calc 2 ^ 13 * 2 ^ 128 * ((T + 42 : ℕ) : ℚ) ≤ 2 ^ 13 * 2 ^ 128 * 2 ^ 129 := by gcongr
      _ = 2 ^ 270 := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ 756 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ (p : ℚ) ^ 12 := hN756
  have hy : 64 * (2 : ℚ) ^ 128 ≤ 2 ^ 240 := by
    calc (64 : ℚ) * 2 ^ 128 = 2 ^ 134 := by
          rw [show (134 : ℕ) = 6 + 128 from rfl, pow_add]; norm_num
      _ ≤ 2 ^ 240 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hq0 : 0 ≤ queryDensity p := by unfold queryDensity; positivity
  have h134 : (2 : ℚ) ^ 134 = 2 ^ 6 * 2 ^ 128 := by rw [← pow_add]
  rw [h134]
  exact arith_core _ _ _ _ _ _ (one_le_pow₀ (by norm_num)) (Nat.cast_nonneg _)
    (by positivity) hN hy hq0 (queryDensity_le p hpq)

end Verifier.V4.Ipm
