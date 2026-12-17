import Verifier.V4.Proof.Model
import Verifier.Proof.Iop

/-!
# The polynomial IOP behind one shard, and the good-challenge predicates

The v4 analogue of `Verifier/Proof/Iop.lean`, over the cubic challenge field `K3`, for one
shard of a sharded certificate (`ShardShape`: its AIRs in instance order, log-heights and
public values) and, for LogUp, for all shards jointly:

* `polyAssign` — the AIR variables of instance `i` as polynomials over `K3` (columns, their
  shifts `p(ω·X)`, the permutation columns `Σ_k p_{3c+k} ω3^k`, the Lagrange selectors, the
  challenges and the terminal as constants);
* `numPoly`, `quotPoly`, `idPoly = N − Z_H·Q` — the identity the verifier tests at `ζ`;
* `shardOccs`, `jointOccs` — the lookup occurrences of one shard's trace, and of all
  shards' traces (the LogUp challenge `(α_L, β_L)` is shared by all shards, and only the
  sum of all shards' terminals is checked, so LogUp is one argument over `jointOccs`).

The good-challenge predicates (`GoodLogUp`, `GoodAlpha`, `GoodZeta`) are each a
predicate on exactly the data committed before the challenge is drawn; the round versions
substitute zeros for what is not yet committed.  `GoodLogUp` is stated for the shared pair
against the occurrences of **all** shards; `GoodAlpha` and `GoodZeta` per shard.

The generic syntax (`Var`, `Expr`, `Air`, `Occ`, `rowAssign`, `rowOccs`, `tableOccs`,
`netCount`, `NetZero`, `hornerFold`) is shared (`Verifier/Proof/Iop.lean`).
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

/-! ## Shapes and challenges -/

/-- What a shard fixes before any challenge, as the proof reads it: its AIRs (instance
order), log-heights and public values. -/
structure ShardShape where
  airs : List Air
  db : ℕ → ℕ
  pub : ℕ → List Fp

/-- The AIR of instance `i`. -/
def ShardShape.air (S : ShardShape) (i : ℕ) : Air := S.airs.getD i default

/-- The shape of a shard. -/
def Shard.shape (sh : Shard) : ShardShape := ⟨sh.spec.airs, sh.db, sh.pubF⟩

/-- The challenges of one shard's transcript, in `K3`. -/
structure ChallengesK3 where
  alphaL : K3
  betaL : K3
  alpha : K3
  zeta : K3

/-- The challenges a transcript sampled, in `K3`. -/
noncomputable def Challenges.toK3 (ch : Challenges) : ChallengesK3 :=
  ⟨ch.alphaL.toK3, ch.betaL.toK3, ch.alpha.toK3, ch.zeta.toK3⟩

/-- The LogUp terminal of instance `i` of a shard, in `K3`. -/
noncomputable def Shard.terminalK3 (sh : Shard) (i : ℕ) : K3 :=
  ((sh.proof.lookupTerminals[i]!).getD EF3.zero).toK3

/-! ## The polynomial IOP of one shard -/

/-- `p(ω·X)`: the column one row down. -/
noncomputable def shiftK3 (db : ℕ) (p : K3[X]) : K3[X] := p.comp (C (ι3 (ωF db)) * X)

/-- Extension column `c` of the permutation trace: `Σ_{k<3} p_{3c+k} · ω3^k`. -/
noncomputable def permColK3 (O : Oracles) (i c : ℕ) : K3[X] :=
  ∑ k ∈ Finset.range 3, liftK3 (O.perm i (3 * c + k)) * C (ω3 ^ k)

/-- Coordinate sum of quotient chunk `c`: `Σ_{k<3} q_{c,k} · ω3^k`. -/
noncomputable def quotColK3 (O : Oracles) (i c : ℕ) : K3[X] :=
  ∑ k ∈ Finset.range 3, liftK3 (O.quot i c k) * C (ω3 ^ k)

/-- `Σ_{k<n} r^{n−1−k} X^k = (Xⁿ − rⁿ)/(X − r)`: the first-row selector (`r = 1`) and the
last-row selector (`r = ω⁻¹`). -/
noncomputable def lagSel3 (r : K3) (n : ℕ) : K3[X] :=
  ∑ k ∈ Finset.range n, C (r ^ (n - 1 - k)) * X ^ k

/-- The AIR variables of instance `i`, as polynomials over `K3`. -/
noncomputable def polyAssign (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3)
    (i : ℕ) : Var → K3[X]
  | .main false c => liftK3 (O.main i c)
  | .main true c => shiftK3 (S.db i) (liftK3 (O.main i c))
  | .pre false c => liftK3 (O.pre i c)
  | .pre true c => shiftK3 (S.db i) (liftK3 (O.pre i c))
  | .perm false c => permColK3 O i c
  | .perm true c => shiftK3 (S.db i) (permColK3 O i c)
  | .pub k => C (ι3 ((S.pub i).getD k 0))
  | .isFirst => lagSel3 1 (2 ^ S.db i)
  | .isLast => lagSel3 (ι3 (ωF (S.db i))⁻¹) (2 ^ S.db i)
  | .isTrans => X - C (ι3 (ωF (S.db i))⁻¹)
  | .beta => C ch.betaL
  | .busPrefix b => C (ch.alphaL + ((b + 1 : ℕ) : K3) * ch.betaL ^ 4)
  | .terminal => C (τ i)
  | .mask => C 0
  | .gamma => C 0

/-- The folded constraint numerator of instance `i`. -/
noncomputable def numPoly (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3)
    (i : ℕ) : K3[X] :=
  hornerFold (C ch.alpha) ((S.air i).constraints.map (Expr.eval (polyAssign O S τ ch i)))

/-- `Z_D(X) = (X / s)^{2^db} − 1` for the coset `s·⟨ω_db⟩`. -/
noncomputable def vanPoly3 (s : Fp) (db : ℕ) : K3[X] := (C (ι3 s⁻¹) * X) ^ (2 ^ db) - 1

/-- `zp_c(X) = Π_{j≠c} Z_{D_j}(X) / Z_{D_j}(first point of D_c)` (chunk shifts
`chunkShift db lc j = 7·ω_{db+lc}^j`). -/
noncomputable def zpPoly3 (db lc c : ℕ) : K3[X] :=
  ∏ j ∈ (Finset.range (2 ^ lc)).erase c,
    vanPoly3 (chunkShift db lc j) db * C ((vanPoly3 (chunkShift db lc j) db).eval
      (ι3 (chunkShift db lc c)))⁻¹

/-- The quotient recomposed from its chunks. -/
noncomputable def quotPoly (O : Oracles) (S : ShardShape) (i : ℕ) : K3[X] :=
  ∑ c ∈ Finset.range (2 ^ (S.air i).logChunks),
    zpPoly3 (S.db i) (S.air i).logChunks c * quotColK3 O i c

/-- `N − Z_H · Q`: the verifier tests that this vanishes at `ζ`. -/
noncomputable def idPoly (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3)
    (i : ℕ) : K3[X] :=
  numPoly O S τ ch i - (X ^ (2 ^ S.db i) - 1) * quotPoly O S i

/-! ## The traces the oracles determine, and their lookup occurrences -/

/-- Cell `(j, c)` of the main trace of instance `i`: the column at `ω^j`. -/
noncomputable def mainCell (O : Oracles) (S : ShardShape) (i j c : ℕ) : Fp :=
  (O.main i c).eval (ωF (S.db i) ^ j)

/-- Cell `(j, c)` of the preprocessed trace of instance `i`. -/
noncomputable def preCell (O : Oracles) (S : ShardShape) (i j c : ℕ) : Fp :=
  (O.pre i c).eval (ωF (S.db i) ^ j)

/-- The lookup occurrences of all instances of one shard, for main/preprocessed cells. -/
def shardOccsOf (S : ShardShape) (main pre : ℕ → ℕ → ℕ → Fp) : List Occ :=
  (List.range S.airs.length).flatMap fun i =>
    tableOccs (S.air i) (2 ^ S.db i) (main i) (pre i) (S.pub i)

/-- The lookup occurrences of the trace a shard's oracles determine. -/
noncomputable def shardOccs (S : ShardShape) (O : Oracles) : List Occ :=
  shardOccsOf S (mainCell O S) (preCell O S)

/-- The lookup occurrences of all `n` shards together. -/
noncomputable def jointOccs (n : ℕ) (S : ℕ → ShardShape) (O : ℕ → Oracles) : List Occ :=
  (List.range n).flatMap fun k => shardOccs (S k) (O k)

/-- `combine` over `K3`: `t₀β^{k−1} + … + t_{k−1}`. -/
noncomputable def combineK3 (β : K3) (t : List Fp) : K3 := t.foldl (fun acc e => ι3 e + acc * β) 0

/-- The LogUp denominator of an occurrence under the pair `(α_L, β_L)`: bus `b`'s prefix
`α_L + (b+1)·β_L^4` (one `β^W` offset, `W = max_message_width = 4`, for all shards) minus
the combined tuple. -/
noncomputable def denom (aL bL : K3) (o : Occ) : K3 :=
  aL + ((o.bus + 1 : ℕ) : K3) * bL ^ 4 - combineK3 bL o.tuple

/-! ## Good challenges -/

/-- `(α_L, β_L)` separate the lookup multiset: no denominator vanishes, and the LogUp sum
vanishes only if every (bus, tuple) balances. -/
def GoodLogUp (occs : List Occ) (aL bL : K3) : Prop :=
  (∀ o ∈ occs, denom aL bL o ≠ 0) ∧
  ((occs.map fun o => ι3 o.mult / denom aL bL o).sum = 0 → NetZero occs)

/-- The constraint values of instance `i` on row `j`. -/
noncomputable def rowValues (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3)
    (i j : ℕ) : List K3 :=
  (S.air i).constraints.map fun C =>
    (C.eval (polyAssign O S τ ch i)).eval (ι3 (ωF (S.db i) ^ j))

/-- `α` separates the constraints of every instance of the shard: if the α-fold vanishes on
every row, every constraint value does. -/
def GoodAlpha (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3) : Prop :=
  ∀ i < S.airs.length, (∀ j < 2 ^ S.db i, hornerFold ch.alpha (rowValues O S τ ch i j) = 0) →
    ∀ j < 2 ^ S.db i, ∀ v ∈ rowValues O S τ ch i j, v = 0

/-- `ζ` is not a root of any nonzero identity polynomial of the shard. -/
def GoodZeta (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3) : Prop :=
  ∀ i < S.airs.length, (idPoly O S τ ch i).eval ch.zeta = 0 → idPoly O S τ ch i = 0

/-! ## Good challenges, round by round

1. `(α_L, β_L)` (the cross-shard transcript): every shard's shape and main and preprocessed
   polynomials — `GoodLogUp (jointOccs n S O)` reads nothing else (`jointOccs` reads only
   `O k`'s `main` and `pre`).
2. a shard's `α`: in addition the shared pair, the shard's permutation polynomials and its
   terminals;
3. a shard's `ζ`: in addition its `α` and quotient chunks. -/

/-- Round 1: the shared pair is good for the lookups of all shards. -/
def LogUpRoundGood (n : ℕ) (S : ℕ → ShardShape) (main pre : ℕ → ℕ → ℕ → Fp[X]) (aL bL : K3) :
    Prop :=
  GoodLogUp (jointOccs n S fun k => ⟨main k, pre k, fun _ _ => 0, fun _ _ _ => 0⟩) aL bL

/-- Round 2: a shard's `α` separates its constraints, given everything committed before. -/
def AlphaRoundGood (S : ShardShape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3)
    (aL bL a : K3) : Prop :=
  GoodAlpha ⟨main, pre, perm, fun _ _ _ => 0⟩ S τ ⟨aL, bL, a, 0⟩

/-- Round 3: a shard's `ζ` is not a root of a nonzero identity polynomial, given everything
committed before. -/
def ZetaRoundGood (S : ShardShape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3)
    (quot : ℕ → ℕ → ℕ → Fp[X]) (aL bL a z : K3) : Prop :=
  GoodZeta ⟨main, pre, perm, quot⟩ S τ ⟨aL, bL, a, z⟩

end Verifier.V4
