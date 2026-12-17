import Verifier.Proof.Numeric.TwoAdic
import Verifier.Proof.Numeric.BitRev
import Verifier.Proof.Numeric.Loops
import Verifier.Proof.Numeric.Ntt
import Verifier.Proof.Numeric.Lde
import Verifier.Proof.Numeric.Fri

/-!
# Functional correctness of the numeric verifier code

The numeric parts of the executable verifier compute exactly their mathematical
counterparts, read in `Fp` / `K` through `FE.toF` / `EF.toK`:

| executable | theorem | statement |
|---|---|---|
| `twoAdicGen n` | `ωF_isPrimitiveRoot`, `ωF_succ_sq`, `ωF_pow_two_pow`, `ωF_pow_half` | primitive `2^n`-th root, square-root chain |
| `reverseBits` | `reverseBits_reverseBits`, `reverseBits_bijOn`, `revPerm` | involution and bijection of `[0, 2^b)` |
| `ntt`, `intt` | `Numeric.ntt_spec`, `Numeric.intt_spec` | the DFT and its inverse |
| `ldeColumn`, `ldeMatrix` | `Numeric.ldeColumn_spec`, `Numeric.ldeMatrix_spec` | interpolant on `7·⟨ω_{logN+1}⟩`, bit-reversed |
| `queryPoint` | `Numeric.queryPoint_toF` | `7 · ω_lh^{rev(index >>> (logMax − lh))}` |
| `lagrangeAt` | `Numeric.lagrangeAt_spec` | `Lagrange.interpolate` evaluated at `z` |
| `foldRow` | `Numeric.foldRow_spec` (+ `foldPoint_*`) | interpolant through the fiber, at `β` |
| `vanishingAt`, `quotientAt` | `Numeric.vanishingAt_eq`, `Numeric.quotientAt_eq` | `(x/s)^{2^k} − 1`; chunk recombination |
-/
