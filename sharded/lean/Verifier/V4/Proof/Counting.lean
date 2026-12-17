import Verifier.V4.Proof.Core
import Verifier.V4.Proof.CountingAux
import Verifier.V4.Proof.CountingLogUp
import Verifier.Proof.Counting

/-!
# Bad challenges of the sharded v4 verifier, round by round

The Schwartz–Zippel counts for each challenge round, each for **arbitrary** data committed
before the round, with explicit numerators (`|K3| = p³`):

* `card_bad_logup_round` — the shared LogUp round: for any shard shapes and main/
  preprocessed polynomials of all `n` shards, at most `logupNumerator n S · |K3|` pairs
  `(α_L, β_L) ∈ K3²` are bad, `logupNumerator n S = 6 · Σ_k Σ_i 2^{db_{k,i}} ·
  occsPerRow_{k,i}` (six per lookup occurrence of all shards);
* `card_bad_alpha_round` — per shard: at most `alphaNumerator S = Σ_i #constraints_i`
  values of `α`;
* `card_bad_zeta_round` — per shard, for committed polynomials of degree `≤ 2^{db}`
  (`LowDegree`): at most `zetaNumerator S = Σ_i 4 · 2^{db_i}` values of `ζ`.

`ShardedRun.good_iff_rounds` identifies `ShardedRun.Good` with the conjunction of the round
predicates on exactly the data committed before each challenge.

`round_margin`: for any run that passes `ShardedRun.Checks`, every numerator `e` satisfies
`e · 2^134 < |K3|` — so each round's error is below `2^-134`, the per-round guard of the
soundness proof (`Ipm/Bad.lean`, `Ipm/Arith.lean`).  The numerators are at most
`6 · 2^55 < 2^57.6` (LogUp), `200 < 2^8` (α) and `5 · 4 · 2^32 < 2^37` (ζ), against
`|K3| = p³ > 6 · 2^189`; with a third shared challenge (ZK), `(6N + 1)·2^134 < |K3|` for
`N ≤ 2^55` (`six_mul_add_one_lt_card`, `lt_card_of_le_add_one`).  The α and ζ numerators are bounded by the AIRs and the
shape check alone; the LogUp numerator, which grows with the number of shards, needs the
executable's LogUp size cap `logupSizeOK` (`Σ_shards Σ_i occsPerRow_i · 2^{db_i} ≤ 2^55`,
`jointLookups_le`).
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

/-! ## The numerators -/

/-- Six per lookup occurrence of all `n` shards. -/
def logupNumerator (n : ℕ) (S : ℕ → ShardShape) : ℕ :=
  6 * ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (S k).airs.length,
    2 ^ (S k).db i * ((S k).air i).occsPerRow

/-- The number of constraints of a shard. -/
def alphaNumerator (S : ShardShape) : ℕ :=
  ∑ i ∈ Finset.range S.airs.length, (S.air i).constraints.length

/-- Four times the total height of a shard. -/
def zetaNumerator (S : ShardShape) : ℕ :=
  ∑ i ∈ Finset.range S.airs.length, 4 * 2 ^ S.db i

/-! ## The round predicates are the conditions of `Good` -/

/-- The AIR variables read neither the quotient chunks nor `α, ζ`. -/
theorem polyAssign_round (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3)
    (i : ℕ) :
    polyAssign O S τ ch i =
      polyAssign ⟨O.main, O.pre, O.perm, fun _ _ _ => 0⟩ S τ ⟨ch.alphaL, ch.betaL, 0, 0⟩ i := by
  funext v
  cases v <;> rfl

theorem goodAlpha_iff_round (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3) :
    GoodAlpha O S τ ch ↔ AlphaRoundGood S O.main O.pre O.perm τ ch.alphaL ch.betaL ch.alpha := by
  unfold AlphaRoundGood GoodAlpha rowValues
  simp only [polyAssign_round O S τ ch, polyAssign_round ⟨O.main, O.pre, O.perm, fun _ _ _ => 0⟩
    S τ ⟨ch.alphaL, ch.betaL, ch.alpha, 0⟩]

theorem goodLogUp_iff_round (n : ℕ) (S : ℕ → ShardShape) (O : ℕ → Oracles) (aL bL : K3) :
    GoodLogUp (jointOccs n S O) aL bL ↔
      LogUpRoundGood n S (fun k => (O k).main) (fun k => (O k).pre) aL bL := Iff.rfl

/-- **`ShardedRun.Good` is the conjunction of the round predicates**, each applied to the
data committed before its challenge. -/
theorem ShardedRun.good_iff_rounds (r : ShardedRun) (O : ℕ → Oracles) :
    r.Good O ↔
      LogUpRoundGood r.shards.length (fun k => (r.shard k).shape) (fun k => (O k).main)
        (fun k => (O k).pre) r.shared.1.toK3 r.shared.2.toK3 ∧
      (∀ k < r.shards.length, AlphaRoundGood (r.shard k).shape (O k).main (O k).pre (O k).perm
        (r.shard k).terminalK3 (r.ch k).alphaL.toK3 (r.ch k).betaL.toK3 (r.ch k).alpha.toK3) ∧
      (∀ k < r.shards.length, ZetaRoundGood (r.shard k).shape (O k).main (O k).pre (O k).perm
        (r.shard k).terminalK3 (O k).quot (r.ch k).alphaL.toK3 (r.ch k).betaL.toK3
        (r.ch k).alpha.toK3 (r.ch k).zeta.toK3) := by
  constructor
  · intro h
    exact ⟨h.logup, fun k hk => (goodAlpha_iff_round _ _ _ _).mp (h.alpha k hk),
      fun k hk => h.zeta k hk⟩
  · intro h
    exact ⟨h.1, fun k hk => (goodAlpha_iff_round _ _ _ _).mpr (h.2.1 k hk),
      fun k hk => h.2.2 k hk⟩

/-! ## Round 1: the shared LogUp pair -/

theorem jointOccs_length (n : ℕ) (S : ℕ → ShardShape) (O : ℕ → Oracles) :
    (jointOccs n S O).length = ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (S k).airs.length,
      2 ^ (S k).db i * ((S k).air i).occsPerRow := by
  rw [jointOccs, List.length_flatMap, Bridge.list_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [shardOccs, shardOccsOf, List.length_flatMap, Bridge.list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tableOccs_length]

theorem jointOccs_wf (n : ℕ) (S : ℕ → ShardShape) (O : ℕ → Oracles)
    (hairs : ∀ k < n, ∃ w, (S k).airs = shardAirs w) :
    ∀ o ∈ jointOccs n S O, o.WF := by
  intro o ho
  simp only [jointOccs, shardOccs, shardOccsOf, tableOccs, rowOccs, List.mem_flatMap,
    List.mem_range, List.mem_map] at ho
  obtain ⟨k, hk, i, hi, j, hj, l, hl, ⟨t, mu⟩, htm, rfl⟩ := ho
  obtain ⟨w, hw⟩ := hairs k hk
  have hi' : i < (shardAirs w).length := hw ▸ hi
  have hl' : l ∈ ((shardAirs w).getD i default).lookups := by
    simpa [ShardShape.air, hw] using hl
  have := lookups_tupleWidth hi' l hl' t (List.of_mem_zip htm).1
  simpa [Occ.WF] using this

open Classical in
/-- **Round 1 (the shared LogUp pair).**  For any shapes and main/preprocessed polynomials
of all `n` shards, at most `logupNumerator n S · |K3|` pairs `(α_L, β_L)` are bad. -/
theorem card_bad_logup_round (n : ℕ) (S : ℕ → ShardShape) (main pre : ℕ → ℕ → ℕ → Fp[X])
    (hairs : ∀ k < n, ∃ w, (S k).airs = shardAirs w) :
    (Finset.univ.filter fun x : K3 × K3 => ¬ LogUpRoundGood n S main pre x.1 x.2).card ≤
      logupNumerator n S * Fintype.card K3 := by
  have h := card_bad_logup _ (jointOccs_wf n S
    (fun k => ⟨main k, pre k, fun _ _ => 0, fun _ _ _ => 0⟩) hairs)
  rw [jointOccs_length] at h
  exact h

/-! ## Round 2: a shard's `α` -/

/-- The constraint values on row `j` of instance `i`, given the data of round 2. -/
noncomputable def alphaRows (S : ShardShape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3)
    (aL bL : K3) (i j : ℕ) : List K3 :=
  rowValues ⟨main, pre, perm, fun _ _ _ => 0⟩ S τ ⟨aL, bL, 0, 0⟩ i j

theorem alphaRoundGood_iff (S : ShardShape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3)
    (aL bL a : K3) :
    AlphaRoundGood S main pre perm τ aL bL a ↔
      ∀ i < S.airs.length, (∀ j < 2 ^ S.db i,
        hornerFold a (alphaRows S main pre perm τ aL bL i j) = 0) →
        ∀ j < 2 ^ S.db i, ∀ v ∈ alphaRows S main pre perm τ aL bL i j, v = 0 := by
  unfold AlphaRoundGood GoodAlpha alphaRows rowValues
  simp only [polyAssign_round ⟨main, pre, perm, fun _ _ _ => 0⟩ S τ ⟨aL, bL, a, 0⟩]

open Classical in
/-- A row of instance `i` with a nonzero constraint value, if there is one. -/
noncomputable def badRow (S : ShardShape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3)
    (aL bL : K3) (i : ℕ) : ℕ :=
  if h : ∃ j < 2 ^ S.db i, ¬ ∀ v ∈ alphaRows S main pre perm τ aL bL i j, v = 0 then
    h.choose else 0

open Classical in
/-- **Round 2 (a shard's constraint batching).**  For any shared pair and any data of the
shard committed before `α`, at most `alphaNumerator S` values of `α` are bad. -/
theorem card_bad_alpha_round (S : ShardShape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3)
    (aL bL : K3) :
    (Finset.univ.filter fun a : K3 => ¬ AlphaRoundGood S main pre perm τ aL bL a).card ≤
      alphaNumerator S := by
  classical
  set rv := alphaRows S main pre perm τ aL bL with hrv
  set br := badRow S main pre perm τ aL bL with hbr
  have h := card_filter_le_of_exists S.airs.length (fun _ => 1)
    (fun i => (S.air i).constraints.length)
    (fun i _ a => hornerFold a (rv i (br i)) = 0 ∧ ¬ ∀ v ∈ rv i (br i), v = 0)
    (fun i _ j _ => ?_) (fun a => ¬ AlphaRoundGood S main pre perm τ aL bL a) (fun a ha => ?_)
  · simpa [alphaNumerator] using h
  · have := card_bad_fold_le (rv i (br i))
    simpa [hrv, alphaRows, rowValues] using this
  · rw [alphaRoundGood_iff] at ha
    simp only [not_forall, exists_prop] at ha
    obtain ⟨i, hi, hall, j, hj, hv⟩ := ha
    have hex : ∃ j < 2 ^ S.db i, ¬ ∀ v ∈ rv i j, v = 0 :=
      ⟨j, hj, fun h => by obtain ⟨v, hv1, hv2⟩ := hv; exact hv2 (h v hv1)⟩
    have hb : br i = hex.choose := dite_eq_left hex
    refine ⟨i, hi, 0, Nat.one_pos, ?_, ?_⟩
    · rw [hb]; exact hall _ hex.choose_spec.1
    · rw [hb]; exact hex.choose_spec.2

/-! ## Round 3: a shard's `ζ` -/

theorem idPoly_zeta (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (aL bL a z : K3) (i : ℕ) :
    idPoly O S τ ⟨aL, bL, a, z⟩ i = idPoly O S τ ⟨aL, bL, a, 0⟩ i := by
  have h : polyAssign O S τ ⟨aL, bL, a, z⟩ i = polyAssign O S τ ⟨aL, bL, a, 0⟩ i := by
    funext v
    cases v <;> rfl
  unfold idPoly numPoly
  rw [h]

open Classical in
/-- **Round 3 (a shard's out-of-domain point).**  For any data of the shard committed
before `ζ` whose polynomials have degree `≤ 2^{db}` (`LowDegree`), at most
`zetaNumerator S` values of `ζ` are bad. -/
theorem card_bad_zeta_round (S : ShardShape) {w : Bool} (hairs : S.airs = shardAirs w)
    (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K3) (quot : ℕ → ℕ → ℕ → Fp[X]) (aL bL a : K3)
    (hdeg : LowDegree S.airs.length S.db ⟨main, pre, perm, quot⟩) :
    (Finset.univ.filter fun z : K3 => ¬ ZetaRoundGood S main pre perm τ quot aL bL a z).card ≤
      zetaNumerator S := by
  classical
  let I : ℕ → K3[X] := fun i => idPoly ⟨main, pre, perm, quot⟩ S τ ⟨aL, bL, a, 0⟩ i
  have h := card_filter_le_of_exists S.airs.length (fun _ => 1) (fun i => 4 * 2 ^ S.db i)
    (fun i _ z => (I i).eval z = 0 ∧ I i ≠ 0) (fun i hi _ _ => ?_)
    (fun z => ¬ ZetaRoundGood S main pre perm τ quot aL bL a z) (fun z hz => ?_)
  · simpa [zetaNumerator] using h
  · by_cases h0 : I i = 0
    · simp [h0]
    · refine (card_filter_le_natDegree (I i) h0 _ fun z hz => hz.1).trans ?_
      exact natDegree_idPoly_le _ S hairs i hi _ _ (hdeg.main i hi) (hdeg.pre i hi)
        (hdeg.perm i hi) (hdeg.quot i hi)
  · simp only [ZetaRoundGood, GoodZeta, not_forall, exists_prop] at hz
    obtain ⟨i, hi, h0, hne⟩ := hz
    refine ⟨i, hi, 0, Nat.one_pos, ?_, ?_⟩
    · show (idPoly _ S τ ⟨aL, bL, a, 0⟩ i).eval z = 0
      rw [← idPoly_zeta _ S τ aL bL a z]; exact h0
    · show idPoly _ S τ ⟨aL, bL, a, 0⟩ i ≠ 0
      rw [← idPoly_zeta _ S τ aL bL a z]; exact hne

/-! ## The margin: every round's error is below `2^-134` -/

theorem all_occsPerRow_le : ∀ i < 5, (allAirs.getD i default).occsPerRow ≤ 5 := by
  intro i hi
  interval_cases i <;> decide

theorem all_constraints_le : ∀ i < 5, (allAirs.getD i default).constraints.length ≤ 40 := by
  intro i hi
  interval_cases i <;> decide

theorem two_pow_63_le : 2 ^ 63 ≤ goldilocks := by unfold goldilocks; norm_num

theorem goldilocks_lt : goldilocks < 2 ^ 64 := by unfold goldilocks; norm_num

/-- `|K3| = p³ > (6 · 2^55 + 1) · 2^134` (`p = 2^64 − 2^32 + 1`, so `p³ ≈ 8 · 2^189`): the
margin of a shared round with a third challenge (the ZK mask `γ`), numerator
`(6N + 1)·|K3|²` for `N ≤ 2^55` lookup occurrences. -/
theorem six_mul_two_pow_55_add_one_lt_card : (6 * 2 ^ 55 + 1) * 2 ^ 134 < Fintype.card K3 := by
  rw [card_K3]; unfold goldilocks; norm_num

/-- `(6N + 1) · 2^134 < |K3|` for `N ≤ 2^55`. -/
theorem six_mul_add_one_lt_card {N : ℕ} (hN : N ≤ 2 ^ 55) :
    (6 * N + 1) * 2 ^ 134 < Fintype.card K3 :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) six_mul_two_pow_55_add_one_lt_card

/-- A numerator `e ≤ 6 · 2^55` plus one (the third challenge's term): `(e + 1)·2^134 < |K3|`. -/
theorem lt_card_of_le_add_one {e : ℕ} (he : e ≤ 6 * 2 ^ 55) :
    (e + 1) * 2 ^ 134 < Fintype.card K3 :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) six_mul_two_pow_55_add_one_lt_card

/-- `|K3| = p³ > 6 · 2^189`; a corollary of `six_mul_two_pow_55_add_one_lt_card`. -/
theorem six_mul_two_pow_189_lt_card : 6 * 2 ^ 189 < Fintype.card K3 := by
  refine lt_of_le_of_lt ?_ six_mul_two_pow_55_add_one_lt_card
  rw [show (189 : ℕ) = 55 + 134 by norm_num, pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem lt_card_of_le {e : ℕ} (he : e ≤ 6 * 2 ^ 55) : e * 2 ^ 134 < Fintype.card K3 := by
  refine lt_of_le_of_lt ?_ six_mul_two_pow_189_lt_card
  rw [show (189 : ℕ) = 55 + 134 by norm_num, pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ he

/-! ### The LogUp size cap -/

theorem lookupRows_eq_sum (airs : List Air) (db : Array ℕ) :
    lookupRows airs db =
      ∑ i ∈ Finset.range airs.length, (airs.getD i default).occsPerRow * 2 ^ db.getD i 0 := by
  unfold lookupRows
  rw [foldl_add_eq_sum (fun i => (airs.getD i default).occsPerRow * 2 ^ db.getD i 0), zero_add,
    Bridge.list_sum_range]

theorem logupSize_sum (shards : List Shard) :
    (shards.map fun sh => (sh.spec, sh.proof)).foldl
        (fun acc (x : ShardSpec × BatchProof) => acc + lookupRows x.1.airs x.2.degreeBits) 0 =
      ∑ k ∈ Finset.range shards.length,
        lookupRows (shards.getD k default).spec.airs (shards.getD k default).proof.degreeBits := by
  rw [List.foldl_map]
  rw [foldl_add_eq_sum (fun sh : Shard => lookupRows sh.spec.airs sh.proof.degreeBits),
    zero_add]
  rw [← Bridge.list_sum_range]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
    rfl

/-- A shard's lookup occurrences, counted from its shape, are `lookupRows` of its batch. -/
theorem shape_lookups_eq (sh : Shard) :
    ∑ i ∈ Finset.range sh.shape.airs.length, 2 ^ sh.shape.db i * (sh.shape.air i).occsPerRow =
      lookupRows sh.spec.airs sh.proof.degreeBits := by
  rw [lookupRows_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show 2 ^ sh.proof.degreeBits[i]! * (sh.spec.airs.getD i default).occsPerRow = _
  rw [Array.getElem!_eq_getD, Nat.mul_comm]
  rfl

/-- **The LogUp size cap** (`logupSizeOK`): the lookup occurrences of all shards together
number at most `2^55`. -/
theorem jointLookups_le (r : ShardedRun) (hc : r.Checks) :
    ∑ k ∈ Finset.range r.shards.length, ∑ i ∈ Finset.range (r.shard k).shape.airs.length,
      2 ^ (r.shard k).shape.db i * ((r.shard k).shape.air i).occsPerRow ≤ 2 ^ 55 := by
  have h := hc.logupSize
  have h' : (r.shards.map fun sh => (sh.spec, sh.proof)).foldl
      (fun acc (x : ShardSpec × BatchProof) => acc + lookupRows x.1.airs x.2.degreeBits) 0
      ≤ 2 ^ 55 := of_decide_eq_true h
  rw [logupSize_sum] at h'
  refine le_trans (le_of_eq ?_) h'
  exact Finset.sum_congr rfl fun k _ => shape_lookups_eq (r.shard k)

theorem shard_sum_le (sh : Shard) (hS : ShapeFacts cnf sh.spec sh.proof) (f : Air → ℕ) (B : ℕ)
    (hf : ∀ i < 5, f (allAirs.getD i default) ≤ B) :
    ∑ i ∈ Finset.range sh.shape.airs.length, 2 ^ sh.shape.db i * f (sh.shape.air i) ≤
      5 * (2 ^ 32 * B) := by
  have hlen : sh.shape.airs.length ≤ 5 := by
    show (shardAirs sh.spec.withInput).length ≤ 5
    rw [shardAirs_length]; split <;> omega
  calc ∑ i ∈ Finset.range sh.shape.airs.length, 2 ^ sh.shape.db i * f (sh.shape.air i)
      ≤ ∑ _i ∈ Finset.range sh.shape.airs.length, 2 ^ 32 * B := by
        refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul ?_ ?_
        · exact Nat.pow_le_pow_right (by norm_num) (hS.db_le i (Finset.mem_range.mp hi))
        · have hi' : i < (shardAirs sh.spec.withInput).length := Finset.mem_range.mp hi
          show f ((shardAirs sh.spec.withInput).getD i default) ≤ B
          rw [shardAirs_getD]; exact hf _ (airIdx_lt hi')
    _ = sh.shape.airs.length * (2 ^ 32 * B) := by simp
    _ ≤ 5 * (2 ^ 32 * B) := Nat.mul_le_mul_right _ hlen

/-- The cross-shard multiplicity bound caps the number of shards: each shard weighs at
least `8`. -/
theorem numShards_lt (r : ShardedRun) (hc : r.Checks) : r.shards.length < 2 ^ 61 := by
  have h := hc.crossBound
  simp only [crossBoundOK, decide_eq_true_eq] at h
  have h' : (r.shards.map fun sh => (sh.spec, sh.proof)).foldl
      (fun acc (x : ShardSpec × BatchProof) => acc + weightedHeight x.1.airs x.2.degreeBits) 0
      < P := h
  rw [crossBound_sum, P_eq_goldilocks] at h'
  have hge : ∑ k ∈ Finset.range r.shards.length, 8 ≤
      ∑ k ∈ Finset.range r.shards.length, weightedHeight (r.shards.getD k default).spec.airs
        (r.shards.getD k default).proof.degreeBits := by
    refine Finset.sum_le_sum fun k _ => ?_
    show 8 ≤ weightedHeight (shardAirs (r.shard k).spec.withInput) (r.shard k).proof.degreeBits
    rw [weightedHeight_shardAirs]
    have := Nat.one_le_two_pow (n := (r.shard k).proof.degreeBits.getD
      (dOff (r.shard k).spec.withInput + 1) 0)
    have := Nat.one_le_two_pow (n := (r.shard k).proof.degreeBits.getD
      (dOff (r.shard k).spec.withInput + 2) 0)
    omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hge
  have := goldilocks_lt
  omega

/-- **The margin.**  For a run that passes the non-PCS checks, every round's numerator `e`
satisfies `e · 2^134 < |K3|`: LogUp `≤ 6 · 2^55` (the LogUp size cap `logupSizeOK`), each
shard's `α` `≤ 200`, each shard's `ζ` `≤ 5 · 4 · 2^32 < 2^37`; all are `≤ 6 · 2^55`, and
`6 · 2^55 · 2^134 = 6 · 2^189 < p³ = |K3|`. -/
theorem round_margin (r : ShardedRun) (hc : r.Checks) :
    logupNumerator r.shards.length (fun k => (r.shard k).shape) * 2 ^ 134 < Fintype.card K3 ∧
    ∀ k < r.shards.length,
      alphaNumerator (r.shard k).shape * 2 ^ 134 < Fintype.card K3 ∧
      zetaNumerator (r.shard k).shape * 2 ^ 134 < Fintype.card K3 := by
  have hS : ∀ k < r.shards.length, ShapeFacts r.cnf (r.shard k).spec (r.shard k).proof :=
    fun k hk => shapeFacts_of (hc.shape _ (r.shard_mem hk))
  refine ⟨lt_card_of_le ?_, fun k hk => ⟨lt_card_of_le ?_, lt_card_of_le ?_⟩⟩
  · have hle := jointLookups_le r hc
    unfold logupNumerator
    beta_reduce
    omega
  · have hlen : (r.shard k).shape.airs.length ≤ 5 := by
      show (shardAirs (r.shard k).spec.withInput).length ≤ 5
      rw [shardAirs_length]; split <;> omega
    have hle : alphaNumerator (r.shard k).shape ≤ 5 * 40 := by
      unfold alphaNumerator
      calc ∑ i ∈ Finset.range (r.shard k).shape.airs.length,
            ((r.shard k).shape.air i).constraints.length
          ≤ ∑ _i ∈ Finset.range (r.shard k).shape.airs.length, 40 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i < (shardAirs (r.shard k).spec.withInput).length :=
              Finset.mem_range.mp hi
            show ((shardAirs (r.shard k).spec.withInput).getD i default).constraints.length ≤ 40
            rw [shardAirs_getD]; exact all_constraints_le _ (airIdx_lt hi')
        _ ≤ 5 * 40 := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    omega
  · have hle := shard_sum_le (r.shard k) (hS k hk) (fun _ => 4) 4 (fun _ _ => le_refl _)
    have : zetaNumerator (r.shard k).shape =
        ∑ i ∈ Finset.range (r.shard k).shape.airs.length, 2 ^ (r.shard k).shape.db i * 4 :=
      Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
    rw [this]
    omega

end Verifier.V4
