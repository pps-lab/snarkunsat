import Verifier.Exec.Goldilocks

/-!
# The challenge field `F_p[x]/(x² − 7)`

`BinomialExtensionField<Goldilocks, 2>` with `W = 7` (`p3-goldilocks extension.rs:25`): an
element `c0 + c1·x` is the pair `(c0, c1)`, which is also its basis-coefficient order in the
transcript and on the wire.  `7` is a quadratic non-residue mod `p`, so this is a field; that
fact, and that these operations are the field operations, are proved in
`Verifier/Proof/FieldPrime.lean` and `Verifier/Proof/GoldilocksSpec.lean`.
-/

namespace Verifier

structure EF where
  c0 : FE
  c1 : FE
  deriving Inhabited, Repr

namespace EF

@[inline] def ofBase (a : FE) : EF := ⟨a, FE.zero⟩
@[inline] def zero : EF := ⟨FE.zero, FE.zero⟩
@[inline] def one : EF := ⟨FE.one, FE.zero⟩

instance : BEq EF := ⟨fun a b => a.c0 == b.c0 && a.c1 == b.c1⟩

@[inline] def add (a b : EF) : EF := ⟨a.c0 + b.c0, a.c1 + b.c1⟩
@[inline] def sub (a b : EF) : EF := ⟨a.c0 - b.c0, a.c1 - b.c1⟩
@[inline] def neg (a : EF) : EF := ⟨-a.c0, -a.c1⟩
@[inline] def mul (a b : EF) : EF :=
  ⟨a.c0 * b.c0 + GEN * (a.c1 * b.c1), a.c0 * b.c1 + a.c1 * b.c0⟩

instance : Add EF := ⟨add⟩
instance : Sub EF := ⟨sub⟩
instance : Neg EF := ⟨neg⟩
instance : Mul EF := ⟨mul⟩
instance : OfNat EF n := ⟨ofBase (FE.ofNat n)⟩

/-- Scalar multiplication by a base element. -/
@[inline] def smul (a : FE) (b : EF) : EF := ⟨a * b.c0, a * b.c1⟩

@[inline] def isZero (a : EF) : Bool := a.c0.isZero && a.c1.isZero

/-- The inverse: `(c0 − c1·x) / (c0² − 7·c1²)`; it is `0` at `0`. -/
@[inline] def inv (a : EF) : EF :=
  let n := a.c0 * a.c0 - GEN * (a.c1 * a.c1)
  let ni := n.inv
  ⟨a.c0 * ni, -(a.c1 * ni)⟩

@[inline] def div (a b : EF) : EF := a * b.inv

instance : Div EF := ⟨div⟩

/-- `a ^ (2^k)`. -/
def powTwo : Nat → EF → EF
  | 0, a => a
  | k + 1, a => powTwo k (a * a)

/-- `a ^ e` for a natural exponent, square-and-multiply with fuel `64`. -/
def powAux : Nat → EF → Nat → EF → EF
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    if e == 0 then acc
    else
      let acc := if e % 2 == 1 then acc * b else acc
      powAux f (b * b) (e / 2) acc

@[inline] def pow (a : EF) (e : Nat) : EF := powAux 64 a e one

/-- `Σ` of a list. -/
@[inline] def sum (xs : List EF) : EF := xs.foldl (· + ·) zero

end EF

end Verifier
