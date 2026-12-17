import Verifier.Exec.Goldilocks

/-!
# Poseidon2 over Goldilocks, width 12, and programs that call it

The permutation `Poseidon2Goldilocks<12>` exactly as configured by
`lrup-backend-p3/src/config.rs`: `new_from_rng_128(SmallRng::seed_from_u64(
0x4C525550))`, i.e. (`poseidon2_round_numbers_128(12, 7)`) `R_F = 8` external rounds (4
initial, 4 terminal) and `R_P = 22` internal rounds, S-box `x^7`, external linear layer
`mds_light_permutation` (the 4×4 matrix `MDSMat4` on each block of four, then each cell adds
the sum of the cells congruent to it mod 4), applied once before the initial rounds, and
internal layer `x_i ↦ d_i·x_i + Σ x` with `MATRIX_DIAG_12_GOLDILOCKS = [−2, 1, 2, 1/2, 3, 4,
−1/2, −3, −4, 1/4, −1/4, 1/8]` (`p3-poseidon2 external.rs`, `internal.rs`, `p3-goldilocks
poseidon2.rs`).

## The round constants

They are what the seeded RNG produces, and are fixed protocol parameters.  Procedure used
to obtain them (a standalone crate depending on `p3-goldilocks`,
`p3-poseidon2` 0.6.3 and `rand` 0.10.2, the versions locked by `lrup/Cargo.lock`):

```rust
let mut rng = SmallRng::seed_from_u64(0x4C525550);
let ext: ExternalLayerConstants<Goldilocks, 12> = ExternalLayerConstants::new_from_rng(8, &mut rng);
let internal: Vec<Goldilocks> = (&mut rng).sample_iter(StandardUniform).take(22).collect();
// print ext.get_initial_constants(), ext.get_terminal_constants(), internal
```

which is the body of `Poseidon2::new_from_rng_128` for these parameters; the dump asserted
that `Poseidon2Goldilocks::<12>::new(ext, internal)` agrees with `new_from_rng_128` on six
states, and the outputs on those states are the test vectors of `Verifier/V4/Test.lean`
(which also checks the sponge, the compression and the challenger against Rust).  The
initial constants begin with the same 32 words as the width-8 ones of `Exec/Poseidon2.lean`
— one RNG stream, read 12 at a time instead of 8.

The soundness theorem treats this function as an ideal permutation; nothing about it is
proved.

## Programs that call the permutation

As in `Exec/Poseidon2.lean`: every hash-dependent part of the v4 verifier is a `Prog`, a
tree of permutation calls each of whose answers selects the rest of the program, run against
any `perm : S12 → m S12` by `Prog.runWith`.
-/

namespace Verifier.V4

/-- A width-12 state, unboxed. -/
structure S12 where
  x0 : FE
  x1 : FE
  x2 : FE
  x3 : FE
  x4 : FE
  x5 : FE
  x6 : FE
  x7 : FE
  x8 : FE
  x9 : FE
  x10 : FE
  x11 : FE
  deriving Inhabited, Repr

namespace S12

def zero : S12 := ⟨FE.zero, FE.zero, FE.zero, FE.zero, FE.zero, FE.zero, FE.zero, FE.zero,
  FE.zero, FE.zero, FE.zero, FE.zero⟩

def toList (s : S12) : List FE :=
  [s.x0, s.x1, s.x2, s.x3, s.x4, s.x5, s.x6, s.x7, s.x8, s.x9, s.x10, s.x11]

def ofList (l : List FE) : S12 :=
  ⟨l.getD 0 FE.zero, l.getD 1 FE.zero, l.getD 2 FE.zero, l.getD 3 FE.zero,
   l.getD 4 FE.zero, l.getD 5 FE.zero, l.getD 6 FE.zero, l.getD 7 FE.zero,
   l.getD 8 FE.zero, l.getD 9 FE.zero, l.getD 10 FE.zero, l.getD 11 FE.zero⟩

def get (s : S12) : Nat → FE
  | 0 => s.x0 | 1 => s.x1 | 2 => s.x2 | 3 => s.x3 | 4 => s.x4 | 5 => s.x5
  | 6 => s.x6 | 7 => s.x7 | 8 => s.x8 | 9 => s.x9 | 10 => s.x10 | _ => s.x11

def set (s : S12) (i : Nat) (v : FE) : S12 :=
  match i with
  | 0 => { s with x0 := v } | 1 => { s with x1 := v } | 2 => { s with x2 := v }
  | 3 => { s with x3 := v } | 4 => { s with x4 := v } | 5 => { s with x5 := v }
  | 6 => { s with x6 := v } | 7 => { s with x7 := v } | 8 => { s with x8 := v }
  | 9 => { s with x9 := v } | 10 => { s with x10 := v } | _ => { s with x11 := v }

end S12

namespace Poseidon2W12

/-- The 4 initial external rounds' constants. -/
def initialRC : Array (Array UInt64) := #[
  #[2260696610584618359, 14939521762220421796, 118039223534257075, 762262027754155324, 7370885614140532253, 912965214937594994, 11374761411811864597, 1267116743122102219, 11723216500182551330, 13323460941411112810, 5469084501172483832, 10909556217211886094],
  #[101387943271252437, 17936199634706462939, 6282659878856546926, 9335385051959956908, 3509577521940715081, 17820504172497969115, 18137359560183832773, 16740978406659744036, 18172340463701113545, 8552962392607957716, 6979159755375104807, 3081001522158227896],
  #[7066135905475648057, 17863255541596933775, 13652483246306711153, 15890627192862091787, 6840180606670902925, 1548136638646177469, 8064790979798062907, 7046536397215004823, 13256131602487072063, 10527023967577673874, 12295180238999645473, 3104294944459781939],
  #[11728004002898379346, 17947769663024542263, 4078287708170862672, 10724377236170539156, 12299021529915160831, 18218992795380407820, 18240841319554772334, 8708180281112043340, 8752419577338551445, 4279245842908903581, 10602595357393250590, 10086469188003542324]
]

/-- The 4 terminal external rounds' constants. -/
def terminalRC : Array (Array UInt64) := #[
  #[5749678690225535643, 7341089396711304861, 13015795523204945156, 13526143574251105274, 427378082161928853, 10439631101121330202, 239858368648348328, 3718874675418899502, 15547419843828726524, 14830246763930382771, 9024532357068406143, 10770480910797540086],
  #[18077366186088755855, 9733122916114690976, 13499492509417578113, 10218159941622820604, 10236170098966770572, 10712440860929365132, 8823042259241988616, 17055590505844024651, 11631403378675277595, 5593139609433144088, 8939126757671541754, 12874122760112919412],
  #[12095663778603084605, 13359030384598034579, 14392212980527189929, 940419425252788489, 11518702532785669615, 15920082468037968106, 1584676675744661428, 7821283492671516162, 14338808097063435652, 14880937797553889039, 220305209077152114, 12199478349592862964],
  #[6967605720113636312, 5362659318198572149, 8377452244523196258, 6268831739894387323, 16066201916738299666, 7401696678616542502, 12786640919188771454, 8890645886957191158, 15139331531344118109, 8281027231846284172, 14297835695276501220, 3948798562610078265]
]

/-- The 22 internal rounds' constants. -/
def internalRC : Array UInt64 :=
  #[6184261477606197626, 7377965133538620351, 17247680796518350899, 14699515614287637214, 1310256060698467235, 16935184366744691911, 4759869607170246077, 135703830667537095, 5451481163525120221, 11491925224589113881, 3028184771958713806, 10766923330623383980, 12587061004631414447, 9965811148300926707, 8986508839803958975, 4177820210315177788, 4812134426750611684, 17251055938605141771, 4815239568098400078, 3185840107939608460, 5599197443164845866, 8226306320486234868]

/-- `MATRIX_DIAG_12_GOLDILOCKS = [−2, 1, 2, 1/2, 3, 4, −1/2, −3, −4, 1/4, −1/4, 1/8]`. -/
def diag : Array UInt64 :=
  #[0xfffffffeffffffff, 1, 2, 0x7fffffff80000001, 3, 4, 0x7fffffff80000000,
    0xfffffffefffffffe, 0xfffffffefffffffd, 0xbfffffff40000001, 0x3fffffffc0000000,
    0xdfffffff20000001]

@[inline] def sbox (x : FE) : FE :=
  let x2 := x * x
  let x3 := x2 * x
  let x4 := x2 * x2
  x3 * x4

/-- `apply_mat4`: the 4×4 MDS matrix `[[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]]`. -/
@[inline] def mat4 (a b c d : FE) : FE × FE × FE × FE :=
  let t01 := a + b
  let t23 := c + d
  let t0123 := t01 + t23
  let t01123 := t0123 + b
  let t01233 := t0123 + d
  (t01123 + t01, t01123 + c.double, t01233 + t23, t01233 + a.double)

/-- `mds_light_permutation` for width 12. -/
@[inline] def mdsLight (s : S12) : S12 :=
  let (y0, y1, y2, y3) := mat4 s.x0 s.x1 s.x2 s.x3
  let (y4, y5, y6, y7) := mat4 s.x4 s.x5 s.x6 s.x7
  let (y8, y9, y10, y11) := mat4 s.x8 s.x9 s.x10 s.x11
  let s0 := y0 + y4 + y8
  let s1 := y1 + y5 + y9
  let s2 := y2 + y6 + y10
  let s3 := y3 + y7 + y11
  ⟨y0 + s0, y1 + s1, y2 + s2, y3 + s3, y4 + s0, y5 + s1, y6 + s2, y7 + s3,
   y8 + s0, y9 + s1, y10 + s2, y11 + s3⟩

@[inline] def rc (row : Array UInt64) (i : Nat) : FE := ⟨row.getD i 0⟩

/-- One external round: add the constants, S-box every cell, `mds_light`. -/
@[inline] def externalRound (row : Array UInt64) (s : S12) : S12 :=
  mdsLight ⟨sbox (s.x0 + rc row 0), sbox (s.x1 + rc row 1), sbox (s.x2 + rc row 2),
    sbox (s.x3 + rc row 3), sbox (s.x4 + rc row 4), sbox (s.x5 + rc row 5),
    sbox (s.x6 + rc row 6), sbox (s.x7 + rc row 7), sbox (s.x8 + rc row 8),
    sbox (s.x9 + rc row 9), sbox (s.x10 + rc row 10), sbox (s.x11 + rc row 11)⟩

/-- One internal round: constant and S-box on cell 0, then `x_i ↦ d_i·x_i + Σ x`. -/
@[inline] def internalRound (c : UInt64) (s : S12) : S12 :=
  let x0 := sbox (s.x0 + ⟨c⟩)
  let sum := x0 + s.x1 + s.x2 + s.x3 + s.x4 + s.x5 + s.x6 + s.x7 + s.x8 + s.x9 + s.x10 + s.x11
  ⟨x0 * rc diag 0 + sum, s.x1 * rc diag 1 + sum, s.x2 * rc diag 2 + sum,
   s.x3 * rc diag 3 + sum, s.x4 * rc diag 4 + sum, s.x5 * rc diag 5 + sum,
   s.x6 * rc diag 6 + sum, s.x7 * rc diag 7 + sum, s.x8 * rc diag 8 + sum,
   s.x9 * rc diag 9 + sum, s.x10 * rc diag 10 + sum, s.x11 * rc diag 11 + sum⟩

/-- The permutation. -/
def permute (s : S12) : S12 :=
  let s := mdsLight s
  let s := initialRC.foldl (fun s row => externalRound row s) s
  let s := internalRC.foldl (fun s c => internalRound c s) s
  terminalRC.foldl (fun s row => externalRound row s) s

end Poseidon2W12

/-- A program that may call the width-12 permutation: done with a result, or a call on a
state `s` whose answer selects the rest of the program. -/
inductive Prog (α : Type) where
  | pure (a : α)
  | call (s : S12) (k : S12 → Prog α)

namespace Prog

/-- Sequencing: run `p`, then `f` on its result. -/
def bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .pure a, f => f a
  | .call s k, f => .call s fun y => bind (k y) f

instance : Monad Prog where
  pure := Prog.pure
  bind := Prog.bind

/-- Call the permutation on `s`. -/
@[inline] def perm (s : S12) : Prog S12 := .call s Prog.pure

/-- Run a program in the monad `m`, answering each call with `perm`. -/
@[specialize] def runWith {m : Type → Type} [Monad m] (perm : S12 → m S12) {α : Type} :
    Prog α → m α
  | .pure a => Pure.pure a
  | .call s k => do
    let y ← perm s
    runWith perm (k y)

end Prog

/-- A digest: 6 field elements (`DIGEST_ELEMS = 6`). -/
structure Digest where
  d0 : FE
  d1 : FE
  d2 : FE
  d3 : FE
  d4 : FE
  d5 : FE
  deriving Inhabited, Repr

def Digest.toList (d : Digest) : List FE := [d.d0, d.d1, d.d2, d.d3, d.d4, d.d5]

def Digest.beq (a b : Digest) : Bool :=
  a.d0 == b.d0 && a.d1 == b.d1 && a.d2 == b.d2 && a.d3 == b.d3 && a.d4 == b.d4 && a.d5 == b.d5

/-- The rate part of a state, as a digest. -/
def S12.digest (s : S12) : Digest := ⟨s.x0, s.x1, s.x2, s.x3, s.x4, s.x5⟩

set_option linter.unusedVariables false in
/-- Split a list into blocks of `n > 0` elements; the last block may be shorter. -/
def chunks (n : Nat) (l : List FE) : List (List FE) :=
  if h : n = 0 ∨ l = [] then [] else l.take n :: chunks n (l.drop n)
termination_by l.length
decreasing_by
  simp only [not_or] at h
  have : l.length ≠ 0 := by simpa using h.2
  simp only [List.length_drop]; omega

/-- Overwrite the first cells of the state with a block of input. -/
def absorb (s : S12) (blk : List FE) : S12 :=
  blk.zipIdx.foldl (fun s (x, i) => s.set i x) s

/-- `PaddingFreeSponge<Perm, 12, 6, 6>::hash_iter`: overwrite the rate (first 6 cells) with
each block of input and permute after it — after a trailing partial block too, since it
absorbed at least one element; output the first 6 cells.  The empty input hashes to the
zero digest without a call. -/
def hashList (xs : List FE) : Prog Digest := do
  let s ← (chunks 6 xs).foldlM (fun s blk => Prog.perm (absorb s blk)) S12.zero
  pure s.digest

/-- `TruncatedPermutation<Perm, 2, 6, 12>::compress`: permute `left ‖ right`, keep 6. -/
def compress (l r : Digest) : Prog Digest := do
  let s ← Prog.perm ⟨l.d0, l.d1, l.d2, l.d3, l.d4, l.d5, r.d0, r.d1, r.d2, r.d3, r.d4, r.d5⟩
  pure s.digest

end Verifier.V4
