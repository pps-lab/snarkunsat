import Verifier.V4.Proof.Core
import Verifier.V4.Proof.Zk.MaskRound
import Verifier.V4.Proof.Zk.BridgeRunZk

/-!
# The ZK sharded run and its good challenges (definitions only)

The ZK analogue of `V4/Proof/Model.lean` and `V4/Proof/Iop.lean` for `zkVerifyProg`
(`V4/Exec/ZkVerify.lean`), the interface between the deterministic core (`Zk/Ipm/`) and the
IOP and bridge proofs.  Reused unchanged from the non-ZK tree: `Oracles` (the random
round is never read by the constraint check, so it has no field), `ShardShape`, `polyAssign`
(for every variable but `mask` and `gamma`), `zpPoly3`, `quotColK3`, `jointOccs`, `denom`,
`GoodLogUp`, `LogUpRoundGood`, `AirRowsOK`, `mainCell`, `preCell`.  What changes:

* **heights.**  A ZK shard's `degree_bits` are extended (`2^db` committed rows); its row shape
  (`ZkShard.rowShape`, `Zk/BridgeRunZk.lean`) carries the **base** log-heights `db − 1`, the trace heights, so the
  selectors, `ω`, `Z_H` and the row predicates over `ShardShape` read the trace domain;
* **constraints** are `zkConstraints` (base, fraction pins, the masked accumulator);
  `polyAssignZk` adds `mask` (the offset `Σ_k ω3^k · main_{w−3+k}`) and `gamma`; the quotient
  has `4` chunks recomposed at `(db − 1, 2)` (`quotPolyZk`);
* **the shared round** draws `(α_L, β_L, γ)`: `SharedRoundGoodZk` is the non-ZK LogUp round
  and `GammaRoundGood` (`Zk/MaskRound.lean`) of the LogUp sum against the sum of the row-0
  mask offsets;
* **the formula** is not part of the run: the run carries the statement `com_F` (`fcom`), and
  `InputBound o O` says that T_input's preprocessed polynomials interpolate, on the trace
  domain, the skeleton of the exhibited opening `o` (`ZkOpening.skelRow`).  It replaces the
  non-ZK `PreHonest`; there is no range preprocessed column (T_range is a main-trace ramp).
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Polynomial Soundness.Model Verifier Verifier.V4

noncomputable section

/-! ## A ZK shard, as the proof reads it -/

/-- The opened values of instance `i`. -/
def _root_.Verifier.V4.ZkShard.inst (sh : ZkShard) (i : ℕ) : InstanceOpenings :=
  sh.proof.instances[i]!

/-- The LogUp terminal of instance `i`, in `K3`. -/
def _root_.Verifier.V4.ZkShard.terminalK3 (sh : ZkShard) (i : ℕ) : K3 :=
  ((sh.proof.lookupTerminals[i]!).getD EF3.zero).toK3

/-- The challenges of one ZK shard's transcript, in `K3`. -/
structure ChallengesK3Zk where
  alphaL : K3
  betaL : K3
  gamma : K3
  alpha : K3
  zeta : K3

/-- The challenges a ZK transcript sampled, in `K3`. -/
def _root_.Verifier.V4.ZkChallenges.toK3 (ch : ZkChallenges) : ChallengesK3Zk :=
  ⟨ch.shared.alphaL.toK3, ch.shared.betaL.toK3, ch.shared.gamma.toK3, ch.alpha.toK3,
    ch.zeta.toK3⟩

/-! ## The polynomial IOP of one ZK shard -/

/-- The terminal-mask offset of instance `i` as a polynomial: `Σ_{k<3} main_{w−3+k} · ω3^k`
(`maskOffset`, `Var.mask`). -/
def maskPolyK3 (O : Oracles) (S : ShardShape) (i : ℕ) : K3[X] :=
  ∑ k ∈ Finset.range 3, liftK3 (O.main i ((S.air i).mainWidth - 3 + k)) * C (ω3 ^ k)

/-- The AIR variables of instance `i` of a ZK shard: `polyAssign` at the shape's (base)
heights, plus the mask offset and `γ`. -/
def polyAssignZk (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3Zk) (i : ℕ) :
    Var → K3[X]
  | .mask => maskPolyK3 O S i
  | .gamma => C ch.gamma
  | v => polyAssign O S τ ⟨ch.alphaL, ch.betaL, ch.alpha, ch.zeta⟩ i v

/-- The folded ZK constraint numerator of instance `i`. -/
def numPolyZk (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3Zk) (i : ℕ) :
    K3[X] :=
  hornerFold (C ch.alpha) ((zkConstraints (S.air i)).map (Expr.eval (polyAssignZk O S τ ch i)))

/-- The quotient recomposed from its `4` chunks over the unrandomized chunk domains
(`quotientAt (db − 1) 2`). -/
def quotPolyZk (O : Oracles) (S : ShardShape) (i : ℕ) : K3[X] :=
  ∑ c ∈ Finset.range 4, zpPoly3 (S.db i) 2 c * quotColK3 O i c

/-- `N − Z_H · Q` over the trace domain. -/
def idPolyZk (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3Zk) (i : ℕ) :
    K3[X] :=
  numPolyZk O S τ ch i - (X ^ (2 ^ S.db i) - 1) * quotPolyZk O S i

/-- The ZK constraint values of instance `i` on row `j`. -/
def rowValuesZk (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3Zk) (i j : ℕ) :
    List K3 :=
  (zkConstraints (S.air i)).map fun e =>
    (e.eval (polyAssignZk O S τ ch i)).eval (ι3 (ωF (S.db i) ^ j))

/-- `α` separates the ZK constraints of every instance. -/
def GoodAlphaZk (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3Zk) : Prop :=
  ∀ i < S.airs.length, (∀ j < 2 ^ S.db i, hornerFold ch.alpha (rowValuesZk O S τ ch i j) = 0) →
    ∀ j < 2 ^ S.db i, ∀ v ∈ rowValuesZk O S τ ch i j, v = 0

/-- `ζ` is not a root of a nonzero ZK identity polynomial. -/
def GoodZetaZk (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3Zk) : Prop :=
  ∀ i < S.airs.length, (idPolyZk O S τ ch i).eval ch.zeta = 0 → idPolyZk O S τ ch i = 0

/-! ## The shared round `(α_L, β_L, γ)` -/

/-- The LogUp sum `Σ m / (α_L + (b+1)·β_L^4 − combine(t))` over occurrences. -/
def logupSum (occs : List Occ) (aL bL : K3) : K3 :=
  (occs.map fun o => ι3 o.mult / denom aL bL o).sum

/-- The sum over all shards and instances of the row-0 mask offsets `d_{k,i}`. -/
def maskSum (n : ℕ) (S : ℕ → ShardShape) (main : ℕ → ℕ → ℕ → Fp[X]) : K3 :=
  ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (S k).airs.length,
    (maskPolyK3 ⟨main k, fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩ (S k) i).eval 1

/-- **The shared round is good**: `(α_L, β_L)` is good for LogUp (as in the non-ZK proof) and
`γ` does not cancel a nonzero LogUp sum against the mask offsets (`GammaRoundGood`). -/
def SharedRoundGoodZk (n : ℕ) (S : ℕ → ShardShape) (main pre : ℕ → ℕ → ℕ → Fp[X])
    (aL bL γ : K3) : Prop :=
  LogUpRoundGood n S main pre aL bL ∧
    GammaRoundGood (logupSum (jointOccs n S fun k => ⟨main k, pre k, fun _ _ => 0,
      fun _ _ _ => 0⟩) aL bL) (maskSum n S main) γ

/-- A ZK shard's `α` round, given everything committed before. -/
def AlphaRoundGoodZk (S : ShardShape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3)
    (aL bL γ a : K3) : Prop :=
  GoodAlphaZk ⟨main, pre, perm, fun _ _ _ => 0⟩ S τ ⟨aL, bL, γ, a, 0⟩

/-- A ZK shard's `ζ` round, given everything committed before. -/
def ZetaRoundGoodZk (S : ShardShape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3)
    (quot : ℕ → ℕ → ℕ → Fp[X]) (aL bL γ a z : K3) : Prop :=
  GoodZetaZk ⟨main, pre, perm, quot⟩ S τ ⟨aL, bL, γ, a, z⟩

/-! ## Openings, the opening's skeleton, good challenges

`ZkShardedRun`, `ZkShardedRun.Checks`, `ZkShard.{numInst, air, db, tdb, pubF, rowShape}` are
defined in `Zk/BridgeRunZk.lean`. -/

/-- **The claimed openings are the oracles'**: main (every column, the mask columns
included), preprocessed and permutation columns at `ζ` and `ζ·ω` (`ω` of the trace domain
`2^(db−1)`), quotient chunk coordinates at `ζ`. -/
structure ZkOpens (sh : ZkShard) (zeta : EF3) (O : Oracles) : Prop where
  main : ∀ i < sh.numInst, ∀ c < (sh.air i).mainWidth,
    ((sh.inst i).base.traceLocal.getD c EF3.zero).toK3 =
      (liftK3 (O.main i c)).eval zeta.toK3 ∧
    (((sh.inst i).base.traceNext.getD #[]).getD c EF3.zero).toK3 =
      (liftK3 (O.main i c)).eval (ι3 (ωF (sh.tdb i)) * zeta.toK3)
  pre : ∀ i < sh.numInst, ∀ c < (sh.air i).preWidth,
    (((sh.inst i).base.preprocessedLocal.getD #[]).getD c EF3.zero).toK3 =
      (liftK3 (O.pre i c)).eval zeta.toK3 ∧
    (((sh.inst i).base.preprocessedNext.getD #[]).getD c EF3.zero).toK3 =
      (liftK3 (O.pre i c)).eval (ι3 (ωF (sh.tdb i)) * zeta.toK3)
  perm : ∀ i < sh.numInst, ∀ k < permWidth (sh.air i),
    ((sh.inst i).permutationLocal.getD k EF3.zero).toK3 =
      (liftK3 (O.perm i k)).eval zeta.toK3 ∧
    ((sh.inst i).permutationNext.getD k EF3.zero).toK3 =
      (liftK3 (O.perm i k)).eval (ι3 (ωF (sh.tdb i)) * zeta.toK3)
  quot : ∀ i < sh.numInst, ∀ c < zkNumChunks, ∀ k < 3,
    (((sh.inst i).base.quotientChunks.getD c #[]).getD k EF3.zero).toK3 =
      (liftK3 (O.quot i c k)).eval zeta.toK3

/-- **T_input is the exhibited skeleton**: T_input's preprocessed polynomials (instance `0`
of shard `0`) take, at row `j` of the trace domain `2^lh`, the skeleton cells of the opening
`o` (`ZkOpening.skelRow`, the even committed rows).  Replaces the non-ZK `PreHonest`. -/
def InputBound (o : ZkOpening) (O : Oracles) : Prop :=
  ∀ j < 2 ^ o.logHeight, ∀ c < zkSkelWidth,
    (O.pre 0 c).eval (ωF o.logHeight ^ j) = (((o.skelRow j).getD c 0 : ℕ) : Fp)

/-- **The good challenges of a ZK run**, round by round: the shared `(α_L, β_L, γ)`, then per
shard `α` and `ζ`. -/
structure ZkShardedRun.Good (r : ZkShardedRun) (O : ℕ → Oracles) : Prop where
  shared : SharedRoundGoodZk r.shards.length (fun k => (r.shard k).rowShape) (fun k => (O k).main)
    (fun k => (O k).pre) r.shared.alphaL.toK3 r.shared.betaL.toK3 r.shared.gamma.toK3
  alpha : ∀ k < r.shards.length,
    AlphaRoundGoodZk (r.shard k).rowShape (O k).main (O k).pre (O k).perm (r.shard k).terminalK3
      (r.ch k).shared.alphaL.toK3 (r.ch k).shared.betaL.toK3 (r.ch k).shared.gamma.toK3
      (r.ch k).alpha.toK3
  zeta : ∀ k < r.shards.length,
    ZetaRoundGoodZk (r.shard k).rowShape (O k).main (O k).pre (O k).perm (r.shard k).terminalK3
      (O k).quot (r.ch k).shared.alphaL.toK3 (r.ch k).shared.betaL.toK3
      (r.ch k).shared.gamma.toK3 (r.ch k).alpha.toK3 (r.ch k).zeta.toK3

end

end Verifier.V4.Zk
