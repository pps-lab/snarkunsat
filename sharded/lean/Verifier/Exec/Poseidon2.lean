import Verifier.Exec.Goldilocks

/-!
# Poseidon2 over Goldilocks, width 8

The permutation `Poseidon2Goldilocks<8>` exactly as configured by
`lrup-backend-p3/src/config.rs:32`: `new_from_rng_128(SmallRng::seed_from_u64(0x4C525550))`,
i.e. `R_F = 8` external rounds (4 initial, 4 terminal), `R_P = 22` internal rounds, S-box
`x^7`, external linear layer `mds_light` built on `MDSMat4`, and internal layer
`x_i ↦ d_i·x_i + Σ x` with `MATRIX_DIAG_8_GOLDILOCKS` (`p3-poseidon2 external.rs`,
`internal.rs`, `p3-goldilocks poseidon2.rs:698`).

The round constants are the values that seeded RNG produces; they were dumped from the
pinned Rust crates and are fixed protocol parameters.  The soundness theorem makes no
claim about this function beyond its being a function — it is analysed in the ideal
permutation model (`Spec/Ideal.lean`) — so nothing about Poseidon2 is proved.

## Programs that call the permutation

Every hash-dependent part of the verifier is written as a `Prog`: a program whose only
effect is calling the permutation (`Prog.perm`), i.e. a tree of calls, each answer
selecting the rest of the program.  `Prog.runWith perm` runs it in any monad `m` against
any permutation `perm : S8 → m S8` — the concrete Poseidon2 (`m := Id`), a logging
wrapper, or an oracle (the ideal permutation model).  The program
text is the same in every case; only the answers to the calls differ.
-/

namespace Verifier

/-- A width-8 state, unboxed. -/
structure S8 where
  x0 : FE
  x1 : FE
  x2 : FE
  x3 : FE
  x4 : FE
  x5 : FE
  x6 : FE
  x7 : FE
  deriving Inhabited, Repr

namespace S8

def zero : S8 := ⟨FE.zero, FE.zero, FE.zero, FE.zero, FE.zero, FE.zero, FE.zero, FE.zero⟩

def toList (s : S8) : List FE := [s.x0, s.x1, s.x2, s.x3, s.x4, s.x5, s.x6, s.x7]

def ofList (l : List FE) : S8 :=
  ⟨l.getD 0 FE.zero, l.getD 1 FE.zero, l.getD 2 FE.zero, l.getD 3 FE.zero,
   l.getD 4 FE.zero, l.getD 5 FE.zero, l.getD 6 FE.zero, l.getD 7 FE.zero⟩

def get (s : S8) : Nat → FE
  | 0 => s.x0 | 1 => s.x1 | 2 => s.x2 | 3 => s.x3
  | 4 => s.x4 | 5 => s.x5 | 6 => s.x6 | _ => s.x7

def set (s : S8) (i : Nat) (v : FE) : S8 :=
  match i with
  | 0 => { s with x0 := v } | 1 => { s with x1 := v } | 2 => { s with x2 := v }
  | 3 => { s with x3 := v } | 4 => { s with x4 := v } | 5 => { s with x5 := v }
  | 6 => { s with x6 := v } | _ => { s with x7 := v }

end S8

namespace Poseidon2

def initialRC : Array (Array UInt64) := #[
  #[2260696610584618359, 14939521762220421796, 118039223534257075, 762262027754155324, 7370885614140532253, 912965214937594994, 11374761411811864597, 1267116743122102219],
  #[11723216500182551330, 13323460941411112810, 5469084501172483832, 10909556217211886094, 101387943271252437, 17936199634706462939, 6282659878856546926, 9335385051959956908],
  #[3509577521940715081, 17820504172497969115, 18137359560183832773, 16740978406659744036, 18172340463701113545, 8552962392607957716, 6979159755375104807, 3081001522158227896],
  #[7066135905475648057, 17863255541596933775, 13652483246306711153, 15890627192862091787, 6840180606670902925, 1548136638646177469, 8064790979798062907, 7046536397215004823]]

def terminalRC : Array (Array UInt64) := #[
  #[13256131602487072063, 10527023967577673874, 12295180238999645473, 3104294944459781939, 11728004002898379346, 17947769663024542263, 4078287708170862672, 10724377236170539156],
  #[12299021529915160831, 18218992795380407820, 18240841319554772334, 8708180281112043340, 8752419577338551445, 4279245842908903581, 10602595357393250590, 10086469188003542324],
  #[5749678690225535643, 7341089396711304861, 13015795523204945156, 13526143574251105274, 427378082161928853, 10439631101121330202, 239858368648348328, 3718874675418899502],
  #[15547419843828726524, 14830246763930382771, 9024532357068406143, 10770480910797540086, 18077366186088755855, 9733122916114690976, 13499492509417578113, 10218159941622820604]]

def internalRC : Array UInt64 :=
  #[10236170098966770572, 10712440860929365132, 8823042259241988616, 17055590505844024651, 11631403378675277595, 5593139609433144088, 8939126757671541754, 12874122760112919412, 12095663778603084605, 13359030384598034579, 14392212980527189929, 940419425252788489, 11518702532785669615, 15920082468037968106, 1584676675744661428, 7821283492671516162, 14338808097063435652, 14880937797553889039, 220305209077152114, 12199478349592862964, 6967605720113636312, 5362659318198572149]

/-- `MATRIX_DIAG_8_GOLDILOCKS = [−2, 1, 2, 1/2, 3, −1/2, −3, −4]`. -/
def diag : Array UInt64 :=
  #[0xfffffffeffffffff, 1, 2, 0x7fffffff80000001, 3, 0x7fffffff80000000, 0xfffffffefffffffe,
    0xfffffffefffffffd]

@[inline] def sbox (x : FE) : FE :=
  let x2 := x * x
  let x3 := x2 * x
  let x4 := x2 * x2
  x3 * x4

/-- `apply_mat4` (`external.rs`): the circulant-like 4×4 MDS matrix
`[[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]]`. -/
@[inline] def mat4 (a b c d : FE) : FE × FE × FE × FE :=
  let t01 := a + b
  let t23 := c + d
  let t0123 := t01 + t23
  let t01123 := t0123 + b
  let t01233 := t0123 + d
  (t01123 + t01, t01123 + c.double, t01233 + t23, t01233 + a.double)

/-- `mds_light_permutation` for width 8. -/
@[inline] def mdsLight (s : S8) : S8 :=
  let (y0, y1, y2, y3) := mat4 s.x0 s.x1 s.x2 s.x3
  let (y4, y5, y6, y7) := mat4 s.x4 s.x5 s.x6 s.x7
  let s0 := y0 + y4
  let s1 := y1 + y5
  let s2 := y2 + y6
  let s3 := y3 + y7
  ⟨y0 + s0, y1 + s1, y2 + s2, y3 + s3, y4 + s0, y5 + s1, y6 + s2, y7 + s3⟩

@[inline] def rc (row : Array UInt64) (i : Nat) : FE := ⟨row.getD i 0⟩

@[inline] def externalRound (row : Array UInt64) (s : S8) : S8 :=
  mdsLight ⟨sbox (s.x0 + rc row 0), sbox (s.x1 + rc row 1), sbox (s.x2 + rc row 2),
    sbox (s.x3 + rc row 3), sbox (s.x4 + rc row 4), sbox (s.x5 + rc row 5),
    sbox (s.x6 + rc row 6), sbox (s.x7 + rc row 7)⟩

@[inline] def internalRound (c : UInt64) (s : S8) : S8 :=
  let x0 := sbox (s.x0 + ⟨c⟩)
  let sum := x0 + s.x1 + s.x2 + s.x3 + s.x4 + s.x5 + s.x6 + s.x7
  ⟨x0 * rc diag 0 + sum, s.x1 * rc diag 1 + sum, s.x2 * rc diag 2 + sum,
   s.x3 * rc diag 3 + sum, s.x4 * rc diag 4 + sum, s.x5 * rc diag 5 + sum,
   s.x6 * rc diag 6 + sum, s.x7 * rc diag 7 + sum⟩

/-- The permutation. -/
def permute (s : S8) : S8 :=
  let s := mdsLight s
  let s := initialRC.foldl (fun s row => externalRound row s) s
  let s := internalRC.foldl (fun s c => internalRound c s) s
  terminalRC.foldl (fun s row => externalRound row s) s

end Poseidon2

/-- A program that may call the permutation of `S8`: either done with a result, or a call
on a state `s` whose answer selects the rest of the program.  The free monad of the
permutation-call effect. -/
inductive Prog (α : Type) where
  | pure (a : α)
  | call (s : S8) (k : S8 → Prog α)

namespace Prog

/-- Sequencing: run `p`, then `f` on its result. -/
def bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .pure a, f => f a
  | .call s k, f => .call s fun y => bind (k y) f

instance : Monad Prog where
  pure := Prog.pure
  bind := Prog.bind

/-- Call the permutation on `s`. -/
@[inline] def perm (s : S8) : Prog S8 := .call s Prog.pure

/-- Run a program in the monad `m`, answering each call with `perm`. -/
@[specialize] def runWith {m : Type → Type} [Monad m] (perm : S8 → m S8) {α : Type} :
    Prog α → m α
  | .pure a => Pure.pure a
  | .call s k => do
    let y ← perm s
    runWith perm (k y)

end Prog

/-- A digest: 4 field elements. -/
abbrev Digest := FE × FE × FE × FE

def Digest.toList (d : Digest) : List FE := [d.1, d.2.1, d.2.2.1, d.2.2.2]

def Digest.beq (a b : Digest) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 && a.2.2.2 == b.2.2.2

/-- `PaddingFreeSponge<Perm, 8, 4, 4>::hash_iter`: overwrite the rate (first 4 cells) with
each block of input, permute after each full block, and after a trailing partial block iff
it absorbed at least one element; output the first 4 cells. -/
def hashList (xs : List FE) : Prog Digest := do
  let rec go (s : S8) : List FE → Prog S8
    | [] => pure s
    | [a] => Prog.perm { s with x0 := a }
    | [a, b] => Prog.perm { s with x0 := a, x1 := b }
    | [a, b, c] => Prog.perm { s with x0 := a, x1 := b, x2 := c }
    | a :: b :: c :: d :: rest => do
      go (← Prog.perm { s with x0 := a, x1 := b, x2 := c, x3 := d }) rest
  let s ← go S8.zero xs
  pure (s.x0, s.x1, s.x2, s.x3)

/-- `TruncatedPermutation<Perm, 2, 4, 8>::compress`: permute `left ‖ right`, keep 4. -/
def compress (l r : Digest) : Prog Digest := do
  let s ← Prog.perm ⟨l.1, l.2.1, l.2.2.1, l.2.2.2, r.1, r.2.1, r.2.2.1, r.2.2.2⟩
  pure (s.x0, s.x1, s.x2, s.x3)

end Verifier
