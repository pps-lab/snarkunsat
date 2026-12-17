import Verifier.Exec.Goldilocks

/-!
# The v4.1 challenge field `F_p[x]/(x³ − x − 1)`

`CubicTrinomialExtensionField<Goldilocks>` (`p3-field 0.6.3 extension/cubic_extension.rs`,
`p3-goldilocks extension.rs`): an element `c0 + c1·x + c2·x²` is the record `(c0, c1, c2)`,
which is also its basis-coefficient order everywhere the protocol sees it: the transcript
observes and samples it coefficient by coefficient, `c0` first (`observe_algebra_element`,
`sample_algebra_element` = `from_basis_coefficients_fn(|_| sample())`), the certificate
stores the three coefficients as a fixed-size array, and the FRI codewords are committed with
each element flattened to its three coefficients (`ExtensionMmcs`).

Every operation is the field operation of `F_p[x]/(x³ − x − 1)` on the represented elements
(`x³ = x + 1`, so `x⁴ = x² + x`); the representative of an element is not canonical, and
equality (`BEq`) compares canonical coefficients.  The inverse uses the norm, as Plonky3's
`pseudo_inv`: with `φ` the Frobenius `a ↦ a^p`, which is `F_p`-linear and sends `x` to
`x^p = φx` (a constant, `frobX` below: Plonky3's `FROBENIUS_MATRIX`),
`f = φ(a)·φ²(a)` satisfies `a·f = N(a) ∈ F_p`, so `a⁻¹ = f · N(a)⁻¹`; it is `0` at `0`.

That `x³ − x − 1` is irreducible (so this is a field), and that `x^p` is `frobX`, are proved
in `Verifier/V4/Proof/FieldIrred.lean`; nothing here is trusted beyond being the function it
is.  Core Lean only.
-/

namespace Verifier.V4

/-- An element of the cubic extension, by its three basis coefficients. -/
structure EF3 where
  c0 : FE
  c1 : FE
  c2 : FE
  deriving Inhabited, Repr

namespace EF3

@[inline] def ofBase (a : FE) : EF3 := ⟨a, FE.zero, FE.zero⟩
@[inline] def zero : EF3 := ofBase FE.zero
@[inline] def one : EF3 := ofBase FE.one

/-- The basis element `x`. -/
def gen : EF3 := ⟨FE.zero, FE.one, FE.zero⟩

/-- Coefficients, `c0` first. -/
def toList (a : EF3) : List FE := [a.c0, a.c1, a.c2]

/-- From coefficients, `c0` first (missing ones are `0`). -/
def ofList (l : List FE) : EF3 :=
  ⟨l.getD 0 FE.zero, l.getD 1 FE.zero, l.getD 2 FE.zero⟩

instance : BEq EF3 := ⟨fun a b => a.c0 == b.c0 && a.c1 == b.c1 && a.c2 == b.c2⟩

@[inline] def add (a b : EF3) : EF3 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
@[inline] def sub (a b : EF3) : EF3 := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩
@[inline] def neg (a : EF3) : EF3 := ⟨-a.c0, -a.c1, -a.c2⟩

/-- Schoolbook product, reducing `x³ = x + 1` and `x⁴ = x² + x` (`trinomial_cubic_mul`):
with `d_k = Σ_{i+j=k} a_i b_j`, the result is `(d0 + d3, d1 + d3 + d4, d2 + d4)`. -/
@[inline] def mul (a b : EF3) : EF3 :=
  let d3 := a.c1 * b.c2 + a.c2 * b.c1
  let d4 := a.c2 * b.c2
  ⟨a.c0 * b.c0 + d3,
   a.c0 * b.c1 + a.c1 * b.c0 + d3 + d4,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + d4⟩

instance : Add EF3 := ⟨add⟩
instance : Sub EF3 := ⟨sub⟩
instance : Neg EF3 := ⟨neg⟩
instance : Mul EF3 := ⟨mul⟩
instance : OfNat EF3 n := ⟨ofBase (FE.ofNat n)⟩

/-- Scalar multiplication by a base element. -/
@[inline] def smul (s : FE) (b : EF3) : EF3 := ⟨s * b.c0, s * b.c1, s * b.c2⟩

@[inline] def isZero (a : EF3) : Bool := a.c0.isZero && a.c1.isZero && a.c2.isZero

/-- `x^p` in `F_p[x]/(x³ − x − 1)`: the column `m[·][1]` of Plonky3's `FROBENIUS_MATRIX`
(`p3-goldilocks extension.rs`, `CubicTrinomialExtendable for Goldilocks`; column `m[·][0]`
is `1` and column `m[·][2]` is `x^{2p}`). -/
def frobX : EF3 :=
  ⟨⟨10615703402128488253⟩, ⟨10050274602728160328⟩, ⟨11746561000929144102⟩⟩

/-- The Frobenius `φ(a) = a^p = c0 + c1·x^p + c2·(x^p)²`. -/
@[inline] def frob (a : EF3) : EF3 :=
  ofBase a.c0 + smul a.c1 frobX + smul a.c2 (frobX * frobX)

/-- The inverse via the norm `a · φ(a)·φ²(a) ∈ F_p` (Plonky3 `pseudo_inv`); it is `0` at
`0`. -/
def inv (a : EF3) : EF3 :=
  let f := frob (a * frob a)
  let n := (a * f).c0
  smul n.inv f

@[inline] def div (a b : EF3) : EF3 := a * b.inv

instance : Div EF3 := ⟨div⟩

/-- `a ^ (2^k)`. -/
def powTwo : Nat → EF3 → EF3
  | 0, a => a
  | k + 1, a => powTwo k (a * a)

/-- `a ^ e` for a natural exponent, square-and-multiply with fuel `64`. -/
def powAux : Nat → EF3 → Nat → EF3 → EF3
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    if e == 0 then acc
    else
      let acc := if e % 2 == 1 then acc * b else acc
      powAux f (b * b) (e / 2) acc

@[inline] def pow (a : EF3) (e : Nat) : EF3 := powAux 64 a e one

/-- `Σ` of a list. -/
@[inline] def sum (xs : List EF3) : EF3 := xs.foldl (· + ·) zero

/-- `from_basis_coefficients` over extension coefficients (`from_ext_basis_coefficients`):
`Σ_i a_i · x^i` for three extension elements `a_i`. -/
def ofExtCoeffs (cs : Array EF3) : EF3 :=
  (List.range 3).foldr (fun i acc => cs.getD i zero + acc * gen) zero

end EF3

instance : IntCast EF3 := ⟨fun c => match c with
  | .ofNat n => EF3.ofBase (FE.ofNat n)
  | .negSucc n => -(EF3.ofBase (FE.ofNat (n + 1)))⟩

end Verifier.V4
