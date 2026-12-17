import Soundness.Model.Prelude
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
# `goldilocks` is prime

Every AIR constraint of the shape `x * (1 - x) = 0` — `is_last`, `is_real`, `is_unit`,
`seen`, `last`, `chain_reset` — is read by the paper as "`x` is a bit", and every gated
constraint of the shape `(a - b) * c = 0` is read as "`a = b` or `c = 0`".  Both readings
are steps *out of* a product being zero, and in a commutative ring they are simply false:
`ZMod N` for composite `N` has zero divisors, and a prover who could exhibit one would
satisfy `DerivedOK` with an `is_real` column that is neither `0` nor `1`.

`Soundness/Model/Prelude.lean` deliberately attaches no `Fact (Nat.Prime goldilocks)`, so
that the *statement* of the theorem needs no primality certificate — and that is right:
the statement does not need one.  The *proof* does, at every use of booleanity, and this
file is where it is discharged.  Nothing in `Model/` changes: this is a fact about a
numeral, proved on the analysis side and used there.

## The route actually taken

Both automatic routes are out.  `norm_num`'s primality extension
(`Mathlib/Tactic/NormNum/Prime.lean`) is trial division by `Nat.minFac`, which for
`p ≈ 1.8 * 10^19` means dividing up to `2^32`; `decide` is worse; compiled evaluation
is not used.  Mathlib has no Pratt-certificate tactic — the file
`Mathlib/NumberTheory/LucasPrimality.lean` lists writing one as an open TODO — so the
certificate is written out by hand here:

`lucas_primality (p) (a) (ha : a ^ (p - 1) = 1) (hd : ∀ q, q.Prime → q ∣ p - 1 →
a ^ ((p - 1) / q) ≠ 1) : p.Prime`, with

* `p - 1 = 2^64 - 2^32 = 2^32 * (2^32 - 1) = 2^32 * 3 * 5 * 17 * 257 * 65537`
  (`goldilocks_factor`, a `rfl` on numerals — the cofactor `2^32 - 1` splits into the
  Fermat primes `3, 5, 17, 257, 65537`).  `q.Prime → q ∣ p - 1` is discharged into that
  six-element list by repeated `Nat.Prime.dvd_mul` / `Nat.Prime.dvd_of_dvd_pow` and
  `Nat.prime_dvd_prime_iff_eq` (`prime_divisors_of_goldilocks_sub_one`); we do *not*
  reach for `Nat.primeFactors` of the numeral, which would put the trial division back;
* `a = 7`, the standard Goldilocks generator (plonky2 / Miden / winterfell).  It has to
  be a quadratic non-residue, which rules out everything below it: `p ≡ 1 mod 3` and
  `p ≡ 1 mod 5`, so `3` and `5` are squares mod `p`, whereas `p ≡ 6 mod 7` and
  `p ≡ 1 mod 4` give `(7/p) = (6/7) = -1`.

The seven modular exponentiations are the work, and they are done in `ℕ`, not in
`ZMod p`: `Monoid.npow` there is `npowRec`, linear in the exponent, and `7 ^ (2^63)` as
a natural number is astronomically large, so neither `decide` nor `norm_num` can touch
the power directly.  What the kernel *can* do is binary powering with reduction at every
step, provided the recursion is structural — well-founded recursion (which is what
recursing on `e` via `e / 2` compiles to) is irreducible in the kernel and would kill
`rfl`.  Hence `mpow`, a square-and-multiply that recurses structurally on a *fuel*
argument, with `mpow_eq : e < 2 ^ f → mpow n f b e = b ^ e % n`.  Fuel `70` covers every
exponent here, since `p - 1 < 2 ^ 70`.  All seven residue checks are then a single `rfl`
or `decide` on ≤128-bit `Nat` literals, which the kernel does with GMP; the whole file
elaborates in about a second.

`pow_seven_eq_one_iff` is the only crossing between `ZMod goldilocks` and `ℕ`, and it is
crossed once, as an iff used seven times.

## How the consumers use it

```
haveI : Fact (Nat.Prime goldilocks) := ⟨goldilocks_prime⟩
-- then `mul_eq_zero`, `sub_eq_zero`, and hence
-- `h : x * (1 - x) = 0 ⊢ x = 0 ∨ x = 1`
```
-/

namespace Soundness.Analysis

open Soundness.Model

set_option maxRecDepth 10000

/-! ## Modular exponentiation the kernel can run -/

/-- Square-and-multiply modulo `n`, structurally recursive on the fuel `f` so that the
kernel reduces it.  Correct whenever `e < 2 ^ f` (`mpow_eq`); the `f = 0` case returns
`1 % n` rather than `1` so that no hypothesis on `n` is needed. -/
private def mpow (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % n
  | f + 1, b, e => if e % 2 = 1 then mpow n f (b * b % n) (e / 2) * b % n
                   else mpow n f (b * b % n) (e / 2)

/-- `mpow` computes `b ^ e % n`, as long as the fuel covers the exponent. -/
private theorem mpow_eq (n : ℕ) : ∀ (f b e : ℕ), e < 2 ^ f → mpow n f b e = b ^ e % n := by
  intro f
  induction f with
  | zero =>
      intro b e he
      have : e = 0 := Nat.lt_one_iff.mp (by simpa using he)
      subst this
      simp [mpow]
  | succ f ih =>
      intro b e he
      have hhalf : e / 2 < 2 ^ f := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact he)
      have key : mpow n f (b * b % n) (e / 2) = b ^ (2 * (e / 2)) % n := by
        rw [ih _ _ hhalf, ← Nat.pow_mod, ← sq, ← pow_mul]
      have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
      rw [mpow]
      by_cases h : e % 2 = 1
      · rw [ite_eq_left h, key, Nat.mod_mul_mod, ← pow_succ]
        rw [h] at hdm
        rw [hdm]
      · rw [ite_eq_right h, key]
        have h0 : e % 2 = 0 := Nat.eq_zero_of_not_pos fun hp => h (by omega)
        rw [h0] at hdm
        rw [Nat.add_zero] at hdm
        rw [hdm]

/-! ## The bridge to `ZMod goldilocks` -/

private theorem one_lt_goldilocks : 1 < goldilocks := by
  rw [goldilocks]; norm_num

/-- The single crossing between the field and `ℕ`: a power of `7` is `1` in
`ZMod goldilocks` exactly when its residue is `1`. -/
private theorem pow_seven_eq_one_iff (e : ℕ) :
    (7 : ZMod goldilocks) ^ e = 1 ↔ 7 ^ e % goldilocks = 1 := by
  have h1 : (1 : ℕ) % goldilocks = 1 := Nat.mod_eq_of_lt one_lt_goldilocks
  have hcast : ((7 ^ e : ℕ) : ZMod goldilocks) = (7 : ZMod goldilocks) ^ e := by push_cast; ring
  constructor
  · intro h
    have h2 : ((7 ^ e : ℕ) : ZMod goldilocks) = ((1 : ℕ) : ZMod goldilocks) := by
      rw [hcast, h, Nat.cast_one]
    have h4 : 7 ^ e % goldilocks = 1 % goldilocks :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
    rw [h1] at h4
    exact h4
  · intro h
    have h2 : ((7 ^ e : ℕ) : ZMod goldilocks) = ((1 : ℕ) : ZMod goldilocks) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (show 7 ^ e % goldilocks = 1 % goldilocks by rw [h1, h])
    rw [hcast, Nat.cast_one] at h2
    exact h2

/-! ## The certificate -/

private theorem goldilocks_sub_one_lt : goldilocks - 1 < 2 ^ 70 := by
  rw [goldilocks]; norm_num

/-- `7 ^ (p - 1) = 1 mod p`. -/
private theorem residue_full : mpow goldilocks 70 7 (goldilocks - 1) = 1 := by rfl

private theorem residue_2 : mpow goldilocks 70 7 ((goldilocks - 1) / 2) ≠ 1 := by decide
private theorem residue_3 : mpow goldilocks 70 7 ((goldilocks - 1) / 3) ≠ 1 := by decide
private theorem residue_5 : mpow goldilocks 70 7 ((goldilocks - 1) / 5) ≠ 1 := by decide
private theorem residue_17 : mpow goldilocks 70 7 ((goldilocks - 1) / 17) ≠ 1 := by decide
private theorem residue_257 : mpow goldilocks 70 7 ((goldilocks - 1) / 257) ≠ 1 := by decide
private theorem residue_65537 : mpow goldilocks 70 7 ((goldilocks - 1) / 65537) ≠ 1 := by decide

/-- `p - 1 = 2^32 * (2^32 - 1)`, with the cofactor split into Fermat primes. -/
private theorem goldilocks_factor :
    goldilocks - 1 = 2 ^ 32 * (3 * (5 * (17 * (257 * 65537)))) := by rfl

/-- The prime divisors of `p - 1`, without any trial division. -/
private theorem prime_divisors_of_goldilocks_sub_one (q : ℕ) (hq : q.Prime)
    (hdvd : q ∣ goldilocks - 1) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 17 ∨ q = 257 ∨ q = 65537 := by
  rw [goldilocks_factor] at hdvd
  rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))))

/-- The Goldilocks modulus `2^64 - 2^32 + 1` is prime.  This is what makes `F` a field,
which is what makes every booleanity and every gated constraint of the AIR say what the
paper reads it as saying; without it `x * (1 - x) = 0` does not give `x ∈ {0, 1}`. -/
theorem goldilocks_prime : Nat.Prime goldilocks := by
  have hdivlt : ∀ q : ℕ, (goldilocks - 1) / q < 2 ^ 70 := fun q =>
    lt_of_le_of_lt (Nat.div_le_self _ _) goldilocks_sub_one_lt
  refine lucas_primality goldilocks 7 ?_ ?_
  · rw [pow_seven_eq_one_iff, ← mpow_eq goldilocks 70 7 _ goldilocks_sub_one_lt]
    exact residue_full
  · intro q hq hdvd
    rw [Ne, pow_seven_eq_one_iff, ← mpow_eq goldilocks 70 7 _ (hdivlt q)]
    rcases prime_divisors_of_goldilocks_sub_one q hq hdvd with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact residue_2
    · exact residue_3
    · exact residue_5
    · exact residue_17
    · exact residue_257
    · exact residue_65537

end Soundness.Analysis
