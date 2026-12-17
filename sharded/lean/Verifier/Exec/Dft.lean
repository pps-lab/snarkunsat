import Verifier.Exec.Goldilocks
import Verifier.Exec.Merkle

/-!
# The transparent preprocessed commitment

The verifier recomputes the preprocessed commitment from the CNF (`ProverData::
from_airs_and_degrees`, `p3-batch-stark common.rs`): each preprocessed matrix, read as
evaluations over the subgroup `H` of its height, is extended to the coset `7·K` with
`|K| = 2|H|` (`coset_lde_batch`, blowup 1), its rows are put in bit-reversed order, and all
such matrices are committed in one mixed-height Merkle tree (`TwoAdicFriPcs::commit`).

The extension is computed by a radix-2 NTT: inverse transform to coefficients, scale the
`j`-th coefficient by `7^j`, zero-pad, forward transform.  The result is determined by the
interpolating polynomial alone, so any correct transform reproduces Plonky3's values.
-/

namespace Verifier

/-- Reverse the low `bits` bits of `x`. -/
def reverseBits (x bits : Nat) : Nat :=
  (List.range bits).foldl (fun acc k => acc * 2 + (x / 2 ^ k) % 2) 0

/-- In-place iterative radix-2 DIT transform of a length-`2^logN` vector with root `ω`
(of order `2^logN`): `out[i] = Σ_j a[j] ω^{ij}`. -/
def ntt (a : Array FE) (logN : Nat) (ω : FE) : Array FE := Id.run do
  let n := 2 ^ logN
  let mut v : Array FE := (Array.range n).map fun i => a.getD (reverseBits i logN) FE.zero
  let mut len := 2
  for s in [0:logN] do
    -- the twiddle for blocks of length `len = 2^(s+1)` is `ω^(n / len)`
    let wLen := FE.powTwo (logN - s - 1) ω
    let half := len / 2
    let mut start := 0
    while start < n do
      let mut w := FE.one
      for k in [0:half] do
        let u := v[start + k]!
        let t := w * v[start + k + half]!
        v := v.set! (start + k) (u + t)
        v := v.set! (start + k + half) (u - t)
        w := w * wLen
      start := start + len
    len := len * 2
  return v

/-- Evaluations over `H = ⟨ω_logN⟩` (natural order) to coefficients. -/
def intt (a : Array FE) (logN : Nat) : Array FE :=
  let ω := twoAdicGen logN
  let v := ntt a logN ω.inv
  let nInv := (FE.ofNat (2 ^ logN)).inv
  v.map (· * nInv)

/-- `coset_lde_batch(col, 1, 7)` followed by `bit_reverse_rows`, for one column. -/
def ldeColumn (col : Array FE) (logN : Nat) : Array FE := Id.run do
  let coeffs := intt col logN
  let mut scaled : Array FE := Array.mkEmpty (2 ^ (logN + 1))
  let mut s := FE.one
  for c in coeffs do
    scaled := scaled.push (c * s)
    s := s * GEN
  for _ in [0:2 ^ logN] do
    scaled := scaled.push FE.zero
  let evals := ntt scaled (logN + 1) (twoAdicGen (logN + 1))
  return (Array.range (2 ^ (logN + 1))).map fun i => evals.getD (reverseBits i (logN + 1)) FE.zero

/-- The committed (bit-reversed LDE) form of a row-major matrix of height `2^logN`. -/
def ldeMatrix (rows : Array (Array FE)) (width logN : Nat) : Array (Array FE) :=
  let cols := (Array.range width).map fun c =>
    ldeColumn (rows.map fun r => r.getD c FE.zero) logN
  (Array.range (2 ^ (logN + 1))).map fun i => cols.map fun col => col.getD i FE.zero

end Verifier
