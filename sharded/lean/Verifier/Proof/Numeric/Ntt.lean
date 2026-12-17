import Mathlib.Algebra.BigOperators.Ring.Finset
import Verifier.Proof.Numeric.TwoAdic
import Verifier.Proof.Numeric.BitRev
import Verifier.Proof.Numeric.Loops

/-!
# The radix-2 transform computes the discrete Fourier transform

`ntt a logN ω` (`Verifier/Exec/Dft.lean`) is an in-place iterative decimation-in-time
transform: bit-reverse the input, then `logN` stages of butterflies.  We prove (`ntt_spec`)
that whenever `ω^(2^(logN-1)) = -1` in `Fp` (e.g. `ω` a primitive `2^logN`-th root of unity)
it returns, entry by entry,

  `out[i] = Σ_{j < 2^logN} a[j] · ω^(i·j)`,

and that `intt` (`intt_spec`) returns `(1/n) Σ_j a[j] · ω_logN^(-i·j)`.

The proof reads the three loops through the invariant rules of `Numeric/Loops.lean`:

* one block of butterflies (`bfly_spec`), the inner `for k in [0:half]`;
* one stage (`stage_spec`), the `while start < n` loop over the blocks of length `len`;
* the stage loop: after stage `s` every block of length `2^s` holds the length-`2^s` DFT, in
  natural order, of the bit-reversed subsequence it started with (`dftBlock`), and one more
  stage of butterflies is exactly the even/odd split of that DFT (`dftBlock_succ`).

All values are read in `Fp` through `val v i = (v.getD i 0).toF`.
-/

namespace Verifier

open Soundness.Model Finset

namespace Numeric

/-! ## Reading word arrays in `Fp` -/

/-- The field element denoted by entry `i` of a word array (`0` out of range). -/
def val (v : Array FE) (i : ℕ) : Fp := (v.getD i FE.zero).toF

theorem getElem!_eq_getD (v : Array FE) (i : ℕ) : v[i]! = v.getD i FE.zero := by
  rw [Array.getElem!_eq_getD]; rfl

theorem val_getElem! (v : Array FE) (i : ℕ) : (v[i]!).toF = val v i := by
  rw [getElem!_eq_getD]; rfl

theorem val_set! (v : Array FE) {j : ℕ} (hj : j < v.size) (x : FE) (i : ℕ) :
    val (v.set! j x) i = if i = j then x.toF else val v i := by
  unfold val
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; simp [hj]
  · simp [Ne.symm h, h]

theorem size_set! (v : Array FE) (j : ℕ) (x : FE) : (v.set! j x).size = v.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

/-! ## One block of butterflies -/

/-- The body of `ntt`'s innermost loop: the butterfly at offset `k` of the block at `start`. -/
def bflyStep (start half : ℕ) (wLen : FE) (k : ℕ) (s : Array FE × FE) : Array FE × FE :=
  let v := s.1
  let w := s.2
  let u := v[start + k]!
  let t := w * v[start + k + half]!
  ((v.set! (start + k) (u + t)).set! (start + k + half) (u - t), w * wLen)

/-- The values after the first `k` butterflies of the block `[start, start + 2·half)`, in
terms of the values `V` before it. -/
def innerVal (V : ℕ → Fp) (start half : ℕ) (r : Fp) (k i : ℕ) : Fp :=
  if start ≤ i ∧ i < start + k then V i + r ^ (i - start) * V (i + half)
  else if start + half ≤ i ∧ i < start + half + k then V (i - half) - r ^ (i - start - half) * V i
  else V i

/-- The inner loop performs the `half` butterflies of one block. -/
theorem bfly_spec {n start half : ℕ} (wLen : FE) (v : Array FE) (hv : v.size = n)
    (hb : start + 2 * half ≤ n) :
    (Id.run (forIn [:half] (v, FE.one) fun k b =>
        pure (ForInStep.yield (bflyStep start half wLen k b)))).1.size = n ∧
    ∀ i < n, val (Id.run (forIn [:half] (v, FE.one) fun k b =>
        pure (ForInStep.yield (bflyStep start half wLen k b)))).1 i =
      innerVal (val v) start half wLen.toF half i := by
  obtain ⟨h1, -, h3⟩ := forIn_range_inv (n := half) (init := (v, FE.one))
    (f := fun k b => pure (ForInStep.yield (bflyStep start half wLen k b)))
    (fun k (b : Array FE × FE) => b.1.size = n ∧ b.2.toF = wLen.toF ^ k ∧
      ∀ i < n, val b.1 i = innerVal (val v) start half wLen.toF k i)
    ⟨hv, by simp [FE.toF_one], fun i _ => by
      simp only [innerVal]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
    (by
      rintro k hk ⟨v', w⟩ ⟨hs, hw, hval⟩
      dsimp only at hs hw hval
      refine ⟨_, rfl, ?_⟩
      simp only [bflyStep]
      have hp : start + k < v'.size := by omega
      have hq : start + k + half < v'.size := by omega
      have hu : (v'[start + k]!).toF = val v (start + k) := by
        rw [val_getElem!, hval _ (by omega)]
        simp only [innerVal]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have ht : (v'[start + k + half]!).toF = val v (start + k + half) := by
        rw [val_getElem!, hval _ (by omega)]
        simp only [innerVal]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨?_, ?_, ?_⟩
      · rw [size_set!, size_set!, hs]
      · rw [FE.toF_mul, hw, pow_succ]
      · intro i hi
        rw [val_set! _ (by rw [size_set!]; exact hq), val_set! _ hp]
        by_cases hiq : i = start + k + half
        · subst hiq
          rw [ite_eq_left rfl, FE.toF_sub, FE.toF_mul, hu, ht, hw]
          simp only [innerVal]
          rw [ite_eq_right (by omega), ite_eq_left (by omega),
            show start + k + half - half = start + k by omega,
            show start + k + half - start - half = k by omega]
        rw [ite_eq_right hiq]
        by_cases hip : i = start + k
        · subst hip
          rw [ite_eq_left rfl, FE.toF_add, FE.toF_mul, hu, ht, hw]
          simp only [innerVal]
          rw [ite_eq_left (by omega), show start + k - start = k by omega]
        rw [ite_eq_right hip, hval i hi]
        simp only [innerVal]
        split_ifs <;> first | rfl | (exfalso; omega))
  exact ⟨h1, h3⟩

/-! ## One stage -/

/-- The body of `ntt`'s `while start < n` loop: one block of butterflies, then advance. -/
def stageBody (n len half : ℕ) (wLen : FE) (_ : Unit) (s : Array FE × ℕ) :
    Id (ForInStep (Array FE × ℕ)) :=
  if s.2 < n then
    pure (.yield ((Id.run (forIn [:half] (s.1, FE.one) fun k b =>
      pure (ForInStep.yield (bflyStep s.2 half wLen k b)))).1, s.2 + len))
  else pure (.done s)

/-- Block `q` (of length `len = 2·half`) of `r` holds the butterflies of block `q` of `V` with
twiddle `x^k` at offset `k`. -/
def blockOK (V : ℕ → Fp) (r : Array FE) (len half : ℕ) (x : Fp) (q k : ℕ) : Prop :=
  val r (q * len + k) = V (q * len + k) + x ^ k * V (q * len + k + half) ∧
  val r (q * len + k + half) = V (q * len + k) - x ^ k * V (q * len + k + half)

theorem add_le_of_dvd {c len n : ℕ} (h : c * len < n) (hd : len ∣ n) : c * len + len ≤ n := by
  obtain ⟨d, rfl⟩ := hd
  rw [mul_comm] at h
  have hc : c < d := Nat.lt_of_mul_lt_mul_left h
  calc c * len + len = (c + 1) * len := by ring
    _ ≤ d * len := Nat.mul_le_mul_right _ hc
    _ = len * d := by ring

/-- The `while` loop performs the butterflies of every block of length `len`. -/
theorem stage_spec {n len half : ℕ} (wLen : FE) (hlen : len = 2 * half) (hhalf : 0 < half)
    (hdvd : len ∣ n) (v : Array FE) (hv : v.size = n) :
    (Id.run (forIn Lean.Loop.mk (v, 0) (stageBody n len half wLen))).1.size = n ∧
    ∀ q k, k < half → q * len + len ≤ n →
      blockOK (val v) (Id.run (forIn Lean.Loop.mk (v, 0) (stageBody n len half wLen))).1
        len half wLen.toF q k := by
  refine loop_inv (init := (v, 0)) (f := stageBody n len half wLen)
    (fun b => b.1.size = n ∧ ∃ c, b.2 = c * len ∧ b.2 ≤ n ∧
      (∀ q k, k < half → q < c → blockOK (val v) b.1 len half wLen.toF q k) ∧
      (∀ i, b.2 ≤ i → i < n → val b.1 i = val v i))
    (fun b => b.1.size = n ∧ ∀ q k, k < half → q * len + len ≤ n →
      blockOK (val v) b.1 len half wLen.toF q k)
    (fun b => n - b.2)
    ⟨hv, 0, by simp, by omega, fun q k _ hq => absurd hq (by omega), fun i _ _ => rfl⟩ ?_
  rintro ⟨v', start⟩ ⟨hs, c, hc, hle, hdone, hrest⟩
  dsimp only at hs hc hle hdone hrest
  by_cases hlt : start < n
  · left
    refine ⟨_, ite_eq_left hlt, ?_⟩
    have hend : start + len ≤ n := by rw [hc] at hlt ⊢; exact add_le_of_dvd hlt hdvd
    obtain ⟨hs', hval'⟩ := bfly_spec (n := n) (start := start) (half := half) wLen v' hs
      (by omega)
    refine ⟨⟨hs', c + 1, by rw [hc]; ring, hend, ?_, ?_⟩, by omega⟩
    · intro q k hk hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
      · have hql : q * len + len ≤ start := by
          rw [hc]; have := Nat.mul_le_mul_right len (show q + 1 ≤ c by omega)
          rw [add_mul, one_mul] at this; exact this
        obtain ⟨e1, e2⟩ := hdone q k hk hq
        refine ⟨?_, ?_⟩
        · rw [hval' _ (by omega), ← e1]; simp only [innerVal]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [hval' _ (by omega), ← e2]; simp only [innerVal]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · dsimp only; unfold blockOK; rw [← hc]
        refine ⟨?_, ?_⟩
        · rw [hval' _ (by omega)]; simp only [innerVal]
          rw [ite_eq_left (by omega), show start + k - start = k by omega,
            hrest _ (by omega) (by omega), hrest _ (by omega) (by omega)]
        · rw [hval' _ (by omega)]; simp only [innerVal]
          rw [ite_eq_right (by omega), ite_eq_left (by omega), show start + k + half - half = start + k by omega,
            show start + k + half - start - half = k by omega,
            hrest _ (by omega) (by omega), hrest _ (by omega) (by omega)]
    · intro i hi hin
      dsimp only at hi
      rw [hval' _ hin]; simp only [innerVal]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), hrest _ (by omega) hin]
  · right
    refine ⟨_, ite_eq_right hlt, hs, fun q k hk hq => hdone q k hk ?_⟩
    have : q * len < c * len := by rw [← hc]; omega
    exact Nat.lt_of_mul_lt_mul_right this

/-! ## The DFT of a bit-reversed block -/

/-- The length-`2^s` DFT with root `r`, at frequency `k`, of the block of `X` starting at `B`
read in bit-reversed order. -/
def dftBlock (X : ℕ → Fp) (s : ℕ) (r : Fp) (B k : ℕ) : Fp :=
  ∑ m ∈ range (2 ^ s), X (B + reverseBits m s) * r ^ (m * k)

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ m ∈ range (2 * N), f m = ∑ j ∈ range N, f (2 * j) + ∑ j ∈ range N, f (2 * j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    abel

/-- The even/odd split of a DFT: one stage of butterflies. -/
theorem dftBlock_succ (X : ℕ → Fp) (s : ℕ) (r : Fp) (B k : ℕ) :
    dftBlock X (s + 1) r B k =
      dftBlock X s (r ^ 2) B k + r ^ k * dftBlock X s (r ^ 2) (B + 2 ^ s) k := by
  unfold dftBlock
  rw [show 2 ^ (s + 1) = 2 * 2 ^ s by ring, sum_range_two_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [reverseBits_two_mul, ← pow_mul]; congr 2; ring
  · refine sum_congr rfl fun j _ => ?_
    rw [reverseBits_two_mul_add_one, ← pow_mul, ← add_assoc,
      show (2 * j + 1) * k = k + 2 * (j * k) by ring, pow_add]
    ring

theorem dftBlock_periodic (X : ℕ → Fp) (s : ℕ) {r : Fp} (hr : r ^ 2 ^ s = 1) (B k : ℕ) :
    dftBlock X s r B (k + 2 ^ s) = dftBlock X s r B k := by
  unfold dftBlock
  refine sum_congr rfl fun m _ => ?_
  rw [mul_add, pow_add, mul_comm m (2 ^ s), pow_mul r (2 ^ s) m, hr, one_pow, mul_one]

theorem dftBlock_succ_hi (X : ℕ → Fp) (s : ℕ) {r : Fp} (hr : r ^ 2 ^ s = -1) (B k : ℕ) :
    dftBlock X (s + 1) r B (k + 2 ^ s) =
      dftBlock X s (r ^ 2) B k - r ^ k * dftBlock X s (r ^ 2) (B + 2 ^ s) k := by
  have hr2 : (r ^ 2) ^ 2 ^ s = 1 := by rw [← pow_mul, mul_comm, pow_mul, hr]; norm_num
  rw [dftBlock_succ, dftBlock_periodic X s hr2, dftBlock_periodic X s hr2, pow_add, hr]
  ring

/-! ## `ntt` -/

/-- The bit-reversed input of `ntt`. -/
def nttInput (a : Array FE) (logN : ℕ) : Array FE :=
  (Array.range (2 ^ logN)).map fun i => a.getD (reverseBits i logN) FE.zero

/-- One stage of `ntt`, the body of its `for s in [0:logN]` loop. -/
def nttStage (logN : ℕ) (ω : FE) (s : ℕ) (st : Array FE × ℕ) : Array FE × ℕ :=
  ((Id.run (forIn Lean.Loop.mk (st.1, 0)
    (stageBody (2 ^ logN) st.2 (st.2 / 2) (FE.powTwo (logN - s - 1) ω)))).1, st.2 * 2)

theorem ntt_eq (a : Array FE) (logN : ℕ) (ω : FE) :
    ntt a logN ω = (Id.run (forIn [:logN] (nttInput a logN, 2)
      fun s st => pure (ForInStep.yield (nttStage logN ω s st)))).1 := rfl

theorem getD_map_of_lt {α β : Type} (f : α → β) (v : Array α) {i : ℕ} (hi : i < v.size)
    (d : α) (d' : β) : (v.map f).getD i d' = f (v.getD i d) := by
  simp [Array.getD_eq_getD_getElem?, hi]

theorem val_nttInput (a : Array FE) {logN j : ℕ} (hj : j < 2 ^ logN) :
    val (nttInput a logN) j = val a (reverseBits j logN) := by
  unfold val nttInput
  rw [getD_map_of_lt _ _ (by simpa using hj) 0]
  simp [Array.getD_eq_getD_getElem?, hj]

theorem size_nttInput (a : Array FE) (logN : ℕ) : (nttInput a logN).size = 2 ^ logN := by
  simp [nttInput]

/-- **`ntt` computes the DFT**: if `ω^(2^(logN-1)) = -1` then
`out[i] = Σ_{j < 2^logN} a[j] · ω^(i·j)` (entries of `a` past its end read as `0`). -/
theorem ntt_spec (a : Array FE) (logN : ℕ) (ω : FE)
    (hω : 0 < logN → ω.toF ^ 2 ^ (logN - 1) = -1) :
    (ntt a logN ω).size = 2 ^ logN ∧ ∀ i < 2 ^ logN,
      val (ntt a logN ω) i = ∑ j ∈ range (2 ^ logN), val a j * ω.toF ^ (i * j) := by
  set X := val (nttInput a logN) with hX
  obtain ⟨h1, -, h3⟩ := forIn_range_inv (n := logN) (init := (nttInput a logN, 2))
    (f := fun s st => pure (ForInStep.yield (nttStage logN ω s st)))
    (fun s (b : Array FE × ℕ) => b.1.size = 2 ^ logN ∧ b.2 = 2 ^ (s + 1) ∧
      ∀ q k, k < 2 ^ s → q * 2 ^ s + 2 ^ s ≤ 2 ^ logN →
        val b.1 (q * 2 ^ s + k) = dftBlock X s (ω.toF ^ 2 ^ (logN - s)) (q * 2 ^ s) k)
    ⟨size_nttInput a logN, by norm_num, fun q k hk _ => by
      simp only [pow_zero, Nat.lt_one_iff] at hk; subst hk
      simp [dftBlock, reverseBits_zero, hX]⟩
    (by
      rintro s hs ⟨v, len⟩ ⟨hsz, hlen, hval⟩
      dsimp only at hsz hlen hval
      refine ⟨_, rfl, ?_⟩
      subst hlen
      have hhalf : 2 ^ (s + 1) / 2 = 2 ^ s := by
        rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      obtain ⟨hs1, hs2⟩ := stage_spec (n := 2 ^ logN) (len := 2 ^ (s + 1)) (half := 2 ^ s)
        (FE.powTwo (logN - s - 1) ω) (by ring) (by positivity)
        (pow_dvd_pow 2 (by omega)) v hsz
      simp only [nttStage, hhalf]
      refine ⟨hs1, by ring, ?_⟩
      intro q k hk hq
      set r := ω.toF ^ 2 ^ (logN - (s + 1)) with hr_def
      have hr : (FE.powTwo (logN - s - 1) ω).toF = r := by
        rw [FE.toF_powTwo, hr_def, Nat.sub_sub]
      have hr2 : r ^ 2 = ω.toF ^ 2 ^ (logN - s) := by
        rw [hr_def, ← pow_mul, ← pow_succ, show logN - (s + 1) + 1 = logN - s by omega]
      have hrh : r ^ 2 ^ s = -1 := by
        rw [hr_def, ← pow_mul, ← pow_add, show logN - (s + 1) + s = logN - 1 by omega]
        exact hω (by omega)
      have e2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
      have e1 : q * 2 ^ (s + 1) = 2 * (q * 2 ^ s) := by ring
      have e1' : q * 2 ^ (s + 1) = 2 * q * 2 ^ s := by ring
      have hq' : 2 * (q * 2 ^ s) + 2 * 2 ^ s ≤ 2 ^ logN := by rw [← e1, ← e2]; exact hq
      have hlo : (2 * q) * 2 ^ s + 2 ^ s ≤ 2 ^ logN := by
        rw [show 2 * q * 2 ^ s = 2 * (q * 2 ^ s) by ring]; omega
      have hhi : (2 * q + 1) * 2 ^ s + 2 ^ s ≤ 2 ^ logN := by
        rw [show (2 * q + 1) * 2 ^ s = 2 * (q * 2 ^ s) + 2 ^ s by ring]; omega
      by_cases hks : k < 2 ^ s
      · obtain ⟨b1, -⟩ := hs2 q k hks hq
        rw [b1, hr, e1', show 2 * q * 2 ^ s + k + 2 ^ s = (2 * q + 1) * 2 ^ s + k by ring,
          hval (2 * q) k hks hlo, hval (2 * q + 1) k hks hhi, dftBlock_succ, hr2,
          show 2 * q * 2 ^ s + 2 ^ s = (2 * q + 1) * 2 ^ s by ring]
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 ^ s := ⟨k - 2 ^ s, by omega⟩
        have hk' : k' < 2 ^ s := by rw [e2] at hk; omega
        obtain ⟨-, b2⟩ := hs2 q k' hk' hq
        rw [← add_assoc, b2, hr, e1',
          show 2 * q * 2 ^ s + k' + 2 ^ s = (2 * q + 1) * 2 ^ s + k' by ring,
          hval (2 * q) k' hk' hlo, hval (2 * q + 1) k' hk' hhi, dftBlock_succ_hi X s hrh, hr2,
          show 2 * q * 2 ^ s + 2 ^ s = (2 * q + 1) * 2 ^ s by ring])
  rw [ntt_eq]
  refine ⟨h1, fun i hi => ?_⟩
  have := h3 0 i hi (by simp)
  simp only [zero_mul, zero_add, Nat.sub_self, pow_zero, pow_one] at this
  rw [this, dftBlock]
  refine sum_congr rfl fun j hj => ?_
  rw [hX, zero_add, val_nttInput a (reverseBits_lt _ _),
    reverseBits_reverseBits (mem_range.mp hj), mul_comm i]

/-! ## `intt` -/

/-- `ntt` with the generator `twoAdicGen logN`. -/
theorem ntt_twoAdicGen_spec (a : Array FE) {logN : ℕ} (h : logN ≤ 32) :
    (ntt a logN (twoAdicGen logN)).size = 2 ^ logN ∧ ∀ i < 2 ^ logN,
      val (ntt a logN (twoAdicGen logN)) i =
        ∑ j ∈ range (2 ^ logN), val a j * ωF logN ^ (i * j) :=
  ntt_spec a logN _ fun h1 => ωF_pow_half h1 h

/-- **`intt` inverts the DFT on `⟨ω_logN⟩`**:
`out[i] = (1/2^logN) Σ_{j < 2^logN} a[j] · ω_logN^(-i·j)`. -/
theorem intt_spec (a : Array FE) {logN : ℕ} (h : logN ≤ 32) :
    (intt a logN).size = 2 ^ logN ∧ ∀ i < 2 ^ logN,
      val (intt a logN) i =
        ((2 ^ logN : ℕ) : Fp)⁻¹ * ∑ j ∈ range (2 ^ logN), val a j * (ωF logN)⁻¹ ^ (i * j) := by
  have hω : 0 < logN → (twoAdicGen logN).inv.toF ^ 2 ^ (logN - 1) = -1 := fun h1 => by
    rw [FE.toF_inv, inv_pow]
    rw [show (twoAdicGen logN).toF = ωF logN from rfl, ωF_pow_half h1 h, inv_neg, inv_one]
  obtain ⟨h1, h2⟩ := ntt_spec a logN _ hω
  unfold intt
  refine ⟨by simp [h1], fun i hi => ?_⟩
  unfold val
  rw [getD_map_of_lt _ _ (by rw [h1]; exact hi) FE.zero, FE.toF_mul]
  have := h2 i hi
  unfold val at this
  rw [this, FE.toF_inv, FE.toF_inv, FE.toF_ofNat, mul_comm]
  rfl

end Numeric

end Verifier
