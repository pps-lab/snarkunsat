import Verifier.V4.Exec.Ext3
import Verifier.V4.Exec.Poseidon2

/-!
# The v4 Fiat–Shamir transcript

`DuplexChallenger<Goldilocks, Poseidon2Goldilocks<12>, WIDTH = 12, RATE = 6>`
(`p3-challenger duplex_challenger.rs`):

* `observe(x)` clears buffered output, buffers `x`, and duplexes once 6 inputs are buffered;
* `duplexing` overwrites the first `k` rate cells with the `k` buffered inputs, zeroes the
  rest of the rate, adds `k` to `state[RATE] = state[6]` (both only when `k > 0`), permutes,
  and refills the output buffer with `state[0..6]`; with `k = 0` it only permutes;
* `sample()` duplexes if inputs are pending or no output is buffered, then **pops from the
  end** of the output buffer;
* an extension element is observed / sampled coefficient by coefficient, `c0` first
  (`observe_algebra_element`, `sample_algebra_element`);
* `observe_base_as_algebra_element(v)` observes `v` as an extension element: `[v,0,0]`;
* a commitment (`MerkleCap`) is observed root by root, each root element by element;
* `sample_bits(b)` keeps the low `b` bits of the canonical `u64`;
* `check_witness(b, w)` is `true` for `b = 0` and otherwise observes `w` and requires
  `sample_bits(b) = 0`.
-/

namespace Verifier.V4

/-- The duplex challenger's state. -/
structure Challenger where
  state : S12
  input : Array FE
  output : Array FE
  deriving Inhabited

namespace Challenger

/-- `Challenger::new(perm)`: zero state, empty buffers. -/
def init : Challenger := ⟨S12.zero, #[], #[]⟩

/-- The rate. -/
def rate : Nat := 6

/-- Absorb the buffered inputs and permute (one permutation call). -/
def duplexing (c : Challenger) : Prog Challenger := do
  let k := c.input.size
  let s := (List.range rate).foldl (fun s i =>
    if h : i < k then s.set i c.input[i] else if k > 0 then s.set i FE.zero else s) c.state
  let s := if k > 0 then s.set rate (s.get rate + FE.ofNat k) else s
  let s ← Prog.perm s
  pure ⟨s, #[], #[s.x0, s.x1, s.x2, s.x3, s.x4, s.x5]⟩

/-- The transcript monad: the challenger state over programs that call the permutation. -/
abbrev T := StateT Challenger Prog

def observe (x : FE) : T Unit := do
  let c ← get
  let c := { c with output := #[], input := c.input.push x }
  set (← if c.input.size == rate then duplexing c else pure c)

def observeList (xs : List FE) : T Unit := xs.forM observe

def observeEF (x : EF3) : T Unit := observeList x.toList

def observeEFs (xs : Array EF3) : T Unit := xs.forM observeEF

def observeDigest (d : Digest) : T Unit := observeList d.toList

/-- Observe a commitment (a Merkle cap): every root, in order. -/
def observeCommit (c : Array Digest) : T Unit := c.forM observeDigest

/-- `observe_base_as_algebra_element(Val::from_usize(v))`: three base elements `[v,0,0]`. -/
def observeUsize (v : Nat) : T Unit := observeEF (EF3.ofBase (FE.ofNat v))

def sample : T FE := do
  let c ← get
  let c ← if !c.input.isEmpty || c.output.isEmpty then duplexing c else pure c
  let x := c.output.back?.getD FE.zero
  set { c with output := c.output.pop }
  pure x

def sampleEF : T EF3 := do
  let a ← sample
  let b ← sample
  let c ← sample
  pure ⟨a, b, c⟩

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

end Verifier.V4
