import Verifier.Exec.Ext
import Verifier.Exec.Poseidon2

/-!
# The Fiat–Shamir transcript

`DuplexChallenger<Goldilocks, Poseidon2Goldilocks<8>, WIDTH = 8, RATE = 4>`
(`p3-challenger duplex_challenger.rs`):

* `observe(x)` invalidates buffered output, buffers `x`, and duplexes once 4 inputs are
  buffered;
* `duplexing` overwrites the first `k` rate cells with the `k` buffered inputs, zeroes the
  rest of the rate, adds `k` to `state[RATE]` (prefix-free absorption), permutes, and refills
  the output buffer with `state[0..4]`; with `k = 0` it only permutes;
* `sample()` duplexes if inputs are pending or no output is buffered, then **pops from the
  end** of the output buffer;
* an extension element is sampled / observed coefficient by coefficient, `c0` first;
* `sample_bits(b)` keeps the low `b` bits of the canonical `u64`;
* `check_witness(b, w)` is `true` for `b = 0` and otherwise observes `w` and requires
  `sample_bits(b) = 0`.
-/

namespace Verifier

structure Challenger where
  state : S8
  input : Array FE
  output : Array FE
  deriving Inhabited

namespace Challenger

def init : Challenger := ⟨S8.zero, #[], #[]⟩

/-- Absorb the buffered inputs and permute (one permutation call). -/
def duplexing (c : Challenger) : Prog Challenger := do
  let k := c.input.size
  let s := (List.range 4).foldl (fun s i =>
    if h : i < k then s.set i c.input[i] else if k > 0 then s.set i FE.zero else s) c.state
  let s := if k > 0 then s.set 4 (s.get 4 + FE.ofNat k) else s
  let s ← Prog.perm s
  pure ⟨s, #[], #[s.x0, s.x1, s.x2, s.x3]⟩

/-- The transcript monad: the challenger state over programs that call the permutation. -/
abbrev T := StateT Challenger Prog

def observe (x : FE) : T Unit := do
  let c ← get
  let c := { c with output := #[], input := c.input.push x }
  set (← if c.input.size == 4 then duplexing c else pure c)

def observeList (xs : List FE) : T Unit := xs.forM observe

def observeEF (x : EF) : T Unit := do observe x.c0; observe x.c1

def observeEFs (xs : Array EF) : T Unit := xs.forM observeEF

def observeDigest (d : Digest) : T Unit := observeList d.toList

def observeCommit (c : Array Digest) : T Unit := c.forM observeDigest

/-- `observe_base_as_algebra_element(Val::from_usize(v))`: two base elements `[v, 0]`. -/
def observeUsize (v : Nat) : T Unit := observeEF (EF.ofBase (FE.ofNat v))

def sample : T FE := do
  let c ← get
  let c ← if !c.input.isEmpty || c.output.isEmpty then duplexing c else pure c
  let x := c.output.back?.getD FE.zero
  set { c with output := c.output.pop }
  pure x

def sampleEF : T EF := do
  let a ← sample
  let b ← sample
  pure ⟨a, b⟩

def sampleBits (bits : Nat) : T Nat := do
  let x ← sample
  pure (x.canon.toNat % 2 ^ bits)

def checkWitness (bits : Nat) (w : FE) : T Bool := do
  if bits == 0 then pure true
  else do
    observe w
    let b ← sampleBits bits
    pure (b == 0)

end Challenger

end Verifier
