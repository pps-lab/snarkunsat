/-!
# Goldilocks arithmetic on machine words

The executable verifier computes in the Goldilocks field `p = 2^64 - 2^32 + 1` with every
element stored as one `UInt64`.  A word `x` *denotes* the residue `x.toNat % p`; words are
not required to be canonical (`< p`), and every operation below is correct on arbitrary
words.  Canonical form is only forced where the protocol observes the representative:
equality tests, `sample_bits`, and serialization (`canon`).

That each operation computes the field operation it is named after is proved in
`Verifier/Proof/GoldilocksSpec.lean` (`toZMod_add`, `toZMod_mul`, …).  Nothing here is
trusted: the proof layer reasons about exactly these definitions.

This file imports nothing beyond core, so the verifier executable does not link Mathlib.
-/

namespace Verifier

/-- The Goldilocks prime, as a natural number. -/
def P : Nat := 18446744069414584321

/-- `p` as a word: `0xFFFF_FFFF_0000_0001`. -/
def P64 : UInt64 := 0xFFFFFFFF00000001

/-- `2^64 mod p = 2^32 - 1`. -/
def EPS : UInt64 := 0xFFFFFFFF

/-- A Goldilocks element: any 64-bit representative of a residue mod `p`. -/
structure FE where
  v : UInt64
  deriving Inhabited, Repr

namespace FE

/-- The canonical representative in `[0, p)`. A word is below `2^64 < 2p`, so one
conditional subtraction suffices. -/
@[inline] def canon (x : FE) : UInt64 := if x.v ≥ P64 then x.v - P64 else x.v

instance : BEq FE := ⟨fun a b => a.canon == b.canon⟩

@[inline] def zero : FE := ⟨0⟩
@[inline] def one : FE := ⟨1⟩
@[inline] def ofNat (n : Nat) : FE := ⟨(n % P).toUInt64⟩

instance : OfNat FE n := ⟨ofNat n⟩

/-- Addition. `a + b < 2^65`; on overflow the lost `2^64` is `EPS` mod `p`, and adding it
back can overflow at most once more. -/
@[inline] def add (a b : FE) : FE :=
  let s := a.v + b.v
  if s < a.v then
    let t := s + EPS
    if t < s then ⟨t + EPS⟩ else ⟨t⟩
  else ⟨s⟩

/-- Negation, via the canonical representative. -/
@[inline] def neg (a : FE) : FE :=
  let c := a.canon
  if c == 0 then ⟨0⟩ else ⟨P64 - c⟩

@[inline] def sub (a b : FE) : FE := add a (neg b)

/-- Reduce the 128-bit value `hi·2^64 + lo` mod `p`, using `2^64 ≡ 2^32 - 1` and
`2^96 ≡ -1`. -/
@[inline] def reduce128 (hi lo : UInt64) : FE :=
  let hhi := hi >>> 32
  let hlo := hi &&& EPS
  let t0 := if lo < hhi then (lo - hhi) - EPS else lo - hhi
  let t1 := hlo * EPS
  let s := t0 + t1
  if s < t0 then ⟨s + EPS⟩ else ⟨s⟩

/-- Full 64×64→128-bit product as `(hi, lo)`, by 32-bit limbs. -/
@[inline] def mul128 (a b : UInt64) : UInt64 × UInt64 :=
  let al := a &&& 0xFFFFFFFF
  let ah := a >>> 32
  let bl := b &&& 0xFFFFFFFF
  let bh := b >>> 32
  let ll := al * bl
  let lh := al * bh
  let hl := ah * bl
  let hh := ah * bh
  let mid := lh + hl
  let c1 : UInt64 := if mid < lh then 1 else 0
  let lo := ll + (mid <<< 32)
  let c2 : UInt64 := if lo < ll then 1 else 0
  let hi := hh + (mid >>> 32) + (c1 <<< 32) + c2
  (hi, lo)

@[inline] def mul (a b : FE) : FE :=
  let (hi, lo) := mul128 a.v b.v
  reduce128 hi lo

instance : Add FE := ⟨add⟩
instance : Sub FE := ⟨sub⟩
instance : Neg FE := ⟨neg⟩
instance : Mul FE := ⟨mul⟩

@[inline] def square (a : FE) : FE := a * a

/-- `a ^ e` by square-and-multiply over the bits of `e`; structural on a fuel of 64 bits. -/
def powAux : Nat → FE → UInt64 → FE → FE
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    if e == 0 then acc
    else
      let acc := if e &&& 1 == 1 then acc * b else acc
      powAux f (b * b) (e >>> 1) acc

@[inline] def pow (a : FE) (e : UInt64) : FE := powAux 64 a e 1

/-- `a ^ (2^k)`. -/
def powTwo : Nat → FE → FE
  | 0, a => a
  | k + 1, a => powTwo k (a * a)

/-- The inverse, by Fermat: `a^(p-2)`; it is `0` at `0`. -/
@[inline] def inv (a : FE) : FE := pow a (P64 - 2)

@[inline] def isZero (a : FE) : Bool := a.canon == 0

@[inline] def double (a : FE) : FE := a + a

/-- `1/2` in the field. -/
def half : FE := ⟨0x7FFFFFFF80000001⟩

end FE

/-- `GENERATOR = 7`, a generator of the multiplicative group, used as the coset shift. -/
def GEN : FE := ⟨7⟩

/-- `TWO_ADIC_GENERATORS[k]`: a generator of the subgroup of order `2^k`
(`p3-goldilocks goldilocks.rs:106`). -/
def twoAdicGenerators : Array FE := #[
  ⟨0x0000000000000001⟩, ⟨0xffffffff00000000⟩, ⟨0x0001000000000000⟩, ⟨0xfffffffeff000001⟩,
  ⟨0xefffffff00000001⟩, ⟨0x00003fffffffc000⟩, ⟨0x0000008000000000⟩, ⟨0xf80007ff08000001⟩,
  ⟨0xbf79143ce60ca966⟩, ⟨0x1905d02a5c411f4e⟩, ⟨0x9d8f2ad78bfed972⟩, ⟨0x0653b4801da1c8cf⟩,
  ⟨0xf2c35199959dfcb6⟩, ⟨0x1544ef2335d17997⟩, ⟨0xe0ee099310bba1e2⟩, ⟨0xf6b2cffe2306baac⟩,
  ⟨0x54df9630bf79450e⟩, ⟨0xabd0a6e8aa3d8a0e⟩, ⟨0x81281a7b05f9beac⟩, ⟨0xfbd41c6b8caa3302⟩,
  ⟨0x30ba2ecd5e93e76d⟩, ⟨0xf502aef532322654⟩, ⟨0x4b2a18ade67246b5⟩, ⟨0xea9d5a1336fbc98b⟩,
  ⟨0x86cdcc31c307e171⟩, ⟨0x4bbaf5976ecfefd8⟩, ⟨0xed41d05b78d6e286⟩, ⟨0x10d78dd8915a171d⟩,
  ⟨0x59049500004a4485⟩, ⟨0xdfa8c93ba46d2666⟩, ⟨0x7e9bd009b86a0845⟩, ⟨0x400a7f755588e659⟩,
  ⟨0x185629dcda58878c⟩]

/-- `two_adic_generator(k)`; callers guarantee `k ≤ 32`. -/
@[inline] def twoAdicGen (k : Nat) : FE := twoAdicGenerators.getD k ⟨1⟩

end Verifier
