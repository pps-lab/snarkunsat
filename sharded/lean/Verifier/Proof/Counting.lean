import Verifier.Proof.Strategy
import Verifier.Proof.CountingLogUp
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Polynomial.Roots

/-!
# Bad challenges, round by round

The three Schwartz–Zippel-type counts of `CountingAux.lean` and `CountingLogUp.lean`, one
per challenge round of the IOP, each for **arbitrary** data committed before the round:

* `card_bad_logup_round`: for any shape, public ids and main/preprocessed polynomials, at
  most `(iopRoundNumerators db)[0] · |K|` pairs `(α_L, β_L)` are bad;
* `card_bad_alpha_round`: for any `(α_L, β_L)` and any permutation polynomials and
  terminals, at most `(iopRoundNumerators db)[1]` values of `α` are bad;
* `card_bad_zeta_round`: for any `(α_L, β_L, α)` and any committed polynomials of degree
  `≤ 2^{db}` (`LowDegree`), at most `(iopRoundNumerators db)[2]` values of `ζ` are bad.

`good_iff_rounds` identifies `Good` with the conjunction of the round predicates
(`LogUpRoundGood`, `AlphaRoundGood`, `ZetaRoundGood`, `Verifier/Proof/Iop.lean`).  The
numerators `iopRoundNumerators` (`Exec/Verify.lean`) carry slack; the sharp counts
(`…_round_le`) are `6 · #occurrences`, `Σᵢ #constraintsᵢ` and `Σᵢ 4 · 2^{dbᵢ}`.

Finally `card_bad_le_proof` assembles the sharp counts with a union bound over the rounds,
for the ideal-PCS model.
-/

namespace Verifier

open Polynomial Soundness.Model

theorem card_K_proof : Fintype.card K = goldilocks ^ 2 := by
  -- (`ZMod.card` is instantiated by a `have`: rewriting with it directly makes Lean v4.35
  -- run out of memory)
  have hF : Fintype.card Fp = goldilocks := ZMod.card goldilocks
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (7 : Fp) 0), Fintype.card_prod, hF, sq]

/-! ## Sums over the five tables -/

theorem foldl_range_five (f : ℕ → ℕ) :
    (List.range 5).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range 5, f i := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, Finset.sum_range_zero]

theorem sumTables_eq (g : Air → ℕ → ℕ) (db : ℕ → ℕ) :
    sumTables g db = ∑ i ∈ Finset.range 5, g (airs.getD i default) (db i) :=
  foldl_range_five fun i => g (airs.getD i default) (db i)

/-- The per-round numerators of the IOP, as sums over the tables. -/
theorem iopRoundNumerators_eq (db : ℕ → ℕ) :
    iopRoundNumerators db =
      [16 * ∑ i ∈ Finset.range 5, (airs.getD i default).occsPerRow * 2 ^ db i,
       2 * ∑ i ∈ Finset.range 5, ((airs.getD i default).constraints.length + 1),
       16 * ∑ i ∈ Finset.range 5, 2 ^ db i] := by
  simp only [iopRoundNumerators, sumTables_eq]

/-- There are three IOP rounds (so `(iopRoundNumerators db)[r]`, `r < 3`, elaborates). -/
@[simp] theorem iopRoundNumerators_length (db : ℕ → ℕ) : (iopRoundNumerators db).length = 3 :=
  rfl

/-! ## The number of lookup occurrences -/

theorem rowOccs_length (a : Air) (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) (j : ℕ) :
    (rowOccs a n main pre pub j).length = a.occsPerRow := by
  simp [rowOccs, Air.occsPerRow, List.length_flatMap]

theorem tableOccs_length (a : Air) (n : ℕ) (main pre : ℕ → ℕ → Fp) (pub : List Fp) :
    (tableOccs a n main pre pub).length = n * a.occsPerRow := by
  simp [tableOccs, List.length_flatMap, rowOccs_length]

theorem allOccs_length (db : ℕ → ℕ) (main pre : ℕ → ℕ → ℕ → Fp) (s e : ℕ) :
    (allOccs db main pre s e).length =
      ∑ i ∈ Finset.range 5, 2 ^ db i * (airs.getD i default).occsPerRow := by
  simp only [allOccs, List.length_flatMap, tableOccs_length, List.range_succ, List.range_zero,
    List.nil_append, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-! ## The round predicates are the conditions of `Good` -/

/-- The AIR variables read neither the quotient chunks nor `α, ζ`. -/
theorem polyAssign_round (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK) (i : ℕ) :
    polyAssign O S τ ch i =
      polyAssign ⟨O.main, O.pre, O.perm, fun _ _ _ => 0⟩ S τ ⟨ch.alphaL, ch.betaL, 0, 0⟩ i := by
  funext v
  cases v <;> rfl

/-- The lookup occurrences depend only on the main and preprocessed polynomials. -/
theorem oracleOccs_round (O : Oracles) (S : Shape) (idStart idEnd : ℕ) :
    oracleOccs O S idStart idEnd =
      oracleOccs ⟨O.main, O.pre, fun _ _ => 0, fun _ _ _ => 0⟩ S idStart idEnd := rfl

theorem goodLogUp_iff_round (O : Oracles) (S : Shape) (ch : ChallengesK) (idStart idEnd : ℕ) :
    GoodLogUp (oracleOccs O S idStart idEnd) ch ↔
      LogUpRoundGood S idStart idEnd O.main O.pre ch.alphaL ch.betaL := by
  rw [oracleOccs_round]
  simp only [LogUpRoundGood, GoodLogUp, denom]

theorem goodAlpha_iff_round (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK) :
    GoodAlpha O S τ ch ↔ AlphaRoundGood S O.main O.pre O.perm τ ch.alphaL ch.betaL ch.alpha := by
  unfold AlphaRoundGood GoodAlpha rowValues
  simp only [polyAssign_round O S τ ch, polyAssign_round ⟨O.main, O.pre, O.perm, fun _ _ _ => 0⟩
    S τ ⟨ch.alphaL, ch.betaL, ch.alpha, 0⟩]

/-- **`Good` is the conjunction of the three round predicates**, each applied to the data
committed before its challenge. -/
theorem good_iff_rounds (O : Oracles) (S : Shape) (τ : ℕ → K) (ch : ChallengesK)
    (idStart idEnd : ℕ) :
    Good O S τ ch idStart idEnd ↔
      LogUpRoundGood S idStart idEnd O.main O.pre ch.alphaL ch.betaL ∧
      AlphaRoundGood S O.main O.pre O.perm τ ch.alphaL ch.betaL ch.alpha ∧
      ZetaRoundGood S O.main O.pre O.perm τ O.quot ch.alphaL ch.betaL ch.alpha ch.zeta := by
  rw [← goodLogUp_iff_round, ← goodAlpha_iff_round]
  exact ⟨fun h => ⟨h.logup, h.alpha, h.zeta⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-! ## Round 1: LogUp, `(α_L, β_L)` -/

open Classical in
/-- Sharp count of round 1: at most `6 · #occurrences · |K|` bad pairs. -/
theorem card_bad_logup_round_le (S : Shape) (idStart idEnd : ℕ) (main pre : ℕ → ℕ → Fp[X]) :
    (Finset.univ.filter fun x : K × K =>
        ¬ LogUpRoundGood S idStart idEnd main pre x.1 x.2).card ≤
      6 * (∑ i ∈ Finset.range 5, 2 ^ S.db i * (airs.getD i default).occsPerRow) *
        Fintype.card K := by
  show (Finset.univ.filter fun x : K × K => ¬ GoodLogUp
    (oracleOccs ⟨main, pre, fun _ _ => 0, fun _ _ _ => 0⟩ S idStart idEnd) ⟨x.1, x.2, 0, 0⟩).card ≤ _
  refine (card_bad_logup _ (allOccs_wf _ _ _ _ _)).trans (le_of_eq ?_)
  rw [allOccs_length]

open Classical in
/-- **Round 1 (LogUp).**  For any shape, public ids and main/preprocessed polynomials, at
most `(iopRoundNumerators db)[0] · |K|` pairs `(α_L, β_L)` are bad. -/
theorem card_bad_logup_round (S : Shape) (idStart idEnd : ℕ) (main pre : ℕ → ℕ → Fp[X]) :
    (Finset.univ.filter fun x : K × K =>
        ¬ LogUpRoundGood S idStart idEnd main pre x.1 x.2).card ≤
      (iopRoundNumerators S.db)[0] * Fintype.card K := by
  refine (card_bad_logup_round_le S idStart idEnd main pre).trans
    (Nat.mul_le_mul_right _ ?_)
  simp only [iopRoundNumerators_eq, List.getElem_cons_zero]
  have : ∑ i ∈ Finset.range 5, 2 ^ S.db i * (airs.getD i default).occsPerRow =
      ∑ i ∈ Finset.range 5, (airs.getD i default).occsPerRow * 2 ^ S.db i :=
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
  omega

/-! ## Round 2: constraint batching, `α` -/

/-- The constraint values on row `j` of instance `i`, given the data of round 2. -/
noncomputable def alphaRows (S : Shape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K)
    (aL bL : K) (i j : ℕ) : List K :=
  rowValues ⟨main, pre, perm, fun _ _ _ => 0⟩ S τ ⟨aL, bL, 0, 0⟩ i j

theorem alphaRoundGood_iff (S : Shape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K)
    (aL bL a : K) :
    AlphaRoundGood S main pre perm τ aL bL a ↔
      ∀ i < 5, (∀ j < 2 ^ S.db i, hornerFold a (alphaRows S main pre perm τ aL bL i j) = 0) →
        ∀ j < 2 ^ S.db i, ∀ v ∈ alphaRows S main pre perm τ aL bL i j, v = 0 := by
  unfold AlphaRoundGood GoodAlpha alphaRows rowValues
  simp only [polyAssign_round ⟨main, pre, perm, fun _ _ _ => 0⟩ S τ ⟨aL, bL, a, 0⟩]

open Classical in
/-- A row of instance `i` with a nonzero constraint value, if there is one. -/
noncomputable def badRow (S : Shape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K)
    (aL bL : K) (i : ℕ) : ℕ :=
  if h : ∃ j < 2 ^ S.db i, ¬ ∀ v ∈ alphaRows S main pre perm τ aL bL i j, v = 0 then
    h.choose else 0

open Classical in
/-- Sharp count of round 2: for each table, a bad `α` is a root of the fold of one fixed
row. -/
theorem card_bad_alpha_round_le (S : Shape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K)
    (aL bL : K) :
    (Finset.univ.filter fun a : K => ¬ AlphaRoundGood S main pre perm τ aL bL a).card ≤
      ∑ i ∈ Finset.range 5, (airs.getD i default).constraints.length := by
  classical
  set rv := alphaRows S main pre perm τ aL bL with hrv
  set br := badRow S main pre perm τ aL bL with hbr
  have h := card_filter_le_of_exists 5 (fun _ => 1)
    (fun i => (airs.getD i default).constraints.length)
    (fun i _ a => hornerFold a (rv i (br i)) = 0 ∧ ¬ ∀ v ∈ rv i (br i), v = 0)
    (fun i _ j _ => ?_) (fun a => ¬ AlphaRoundGood S main pre perm τ aL bL a) (fun a ha => ?_)
  · simpa using h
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

open Classical in
/-- **Round 2 (constraint batching).**  For any `(α_L, β_L)` and any data committed before
`α` — shape, main, preprocessed and permutation polynomials, terminals — at most
`(iopRoundNumerators db)[1]` values of `α` are bad. -/
theorem card_bad_alpha_round (S : Shape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K)
    (aL bL : K) :
    (Finset.univ.filter fun a : K => ¬ AlphaRoundGood S main pre perm τ aL bL a).card ≤
      (iopRoundNumerators S.db)[1] := by
  refine (card_bad_alpha_round_le S main pre perm τ aL bL).trans ?_
  simp only [iopRoundNumerators_eq, List.getElem_cons_succ, List.getElem_cons_zero,
    Finset.sum_add_distrib]
  omega

/-! ## Round 3: out-of-domain point, `ζ` -/

/-- The identity polynomial does not read `ζ`. -/
theorem idPoly_zeta (O : Oracles) (S : Shape) (τ : ℕ → K) (aL bL a z : K) (i : ℕ) :
    idPoly O S τ ⟨aL, bL, a, z⟩ i = idPoly O S τ ⟨aL, bL, a, 0⟩ i := by
  have h : polyAssign O S τ ⟨aL, bL, a, z⟩ i = polyAssign O S τ ⟨aL, bL, a, 0⟩ i := by
    funext v
    cases v <;> rfl
  unfold idPoly numPoly
  rw [h]

open Classical in
/-- Sharp count of round 3: `idPoly` has degree `≤ 4 · 2^{db}`. -/
theorem card_bad_zeta_round_le (S : Shape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K)
    (quot : ℕ → ℕ → ℕ → Fp[X]) (aL bL a : K) (hdeg : LowDegree S.db ⟨main, pre, perm, quot⟩) :
    (Finset.univ.filter fun z : K => ¬ ZetaRoundGood S main pre perm τ quot aL bL a z).card ≤
      ∑ i ∈ Finset.range 5, 4 * 2 ^ S.db i := by
  classical
  let I : ℕ → K[X] := fun i => idPoly ⟨main, pre, perm, quot⟩ S τ ⟨aL, bL, a, 0⟩ i
  have h := card_filter_le_of_exists 5 (fun _ => 1) (fun i => 4 * 2 ^ S.db i)
    (fun i _ z => (I i).eval z = 0 ∧ I i ≠ 0) (fun i hi _ _ => ?_)
    (fun z => ¬ ZetaRoundGood S main pre perm τ quot aL bL a z) (fun z hz => ?_)
  · simpa using h
  · by_cases h0 : I i = 0
    · simp [h0]
    · refine (card_filter_le_natDegree (I i) h0 _ fun z hz => hz.1).trans ?_
      exact natDegree_idPoly_le _ S _ _ i hi (hdeg.main i hi) (hdeg.pre i hi)
        (hdeg.perm i hi) (hdeg.quot i hi)
  · simp only [ZetaRoundGood, GoodZeta, not_forall, exists_prop] at hz
    obtain ⟨i, hi, h0, hne⟩ := hz
    refine ⟨i, hi, 0, Nat.one_pos, ?_, ?_⟩
    · show (idPoly _ S τ ⟨aL, bL, a, 0⟩ i).eval z = 0
      rw [← idPoly_zeta _ S τ aL bL a z]; exact h0
    · show idPoly _ S τ ⟨aL, bL, a, 0⟩ i ≠ 0
      rw [← idPoly_zeta _ S τ aL bL a z]; exact hne

open Classical in
/-- **Round 3 (out-of-domain point).**  For any `(α_L, β_L, α)` and any data committed
before `ζ` — shape, main, preprocessed and permutation polynomials, terminals and quotient
chunks — whose polynomials have degree `≤ 2^{db}` (`LowDegree`), at most
`(iopRoundNumerators db)[2]` values of `ζ` are bad. -/
theorem card_bad_zeta_round (S : Shape) (main pre perm : ℕ → ℕ → Fp[X]) (τ : ℕ → K)
    (quot : ℕ → ℕ → ℕ → Fp[X]) (aL bL a : K) (hdeg : LowDegree S.db ⟨main, pre, perm, quot⟩) :
    (Finset.univ.filter fun z : K => ¬ ZetaRoundGood S main pre perm τ quot aL bL a z).card ≤
      (iopRoundNumerators S.db)[2] := by
  refine (card_bad_zeta_round_le S main pre perm τ quot aL bL a hdeg).trans ?_
  simp only [iopRoundNumerators_eq, List.getElem_cons_succ, List.getElem_cons_zero,
    ← Finset.mul_sum]
  omega

/-! ## The ideal-PCS total, for a round-by-round strategy -/

/-- A bad tuple is bad in some round. -/
theorem Strategy.bad_imp (P : Strategy) (S : Shape) (idStart idEnd : ℕ) (x : K × K × K × K)
    (h : P.Bad S idStart idEnd x) :
    ¬ LogUpRoundGood S idStart idEnd P.main P.pre x.1 x.2.1 ∨
      ¬ AlphaRoundGood S P.main P.pre (P.perm x.1 x.2.1) (P.terminal x.1 x.2.1) x.1 x.2.1
        x.2.2.1 ∨
      ¬ ZetaRoundGood S P.main P.pre (P.perm x.1 x.2.1) (P.terminal x.1 x.2.1)
        (P.quot x.1 x.2.1 x.2.2.1) x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  by_contra hn
  simp only [not_or, not_not] at hn
  exact h ((good_iff_rounds _ _ _ _ _ _).mpr hn)

/-- The commitments of a strategy, under any challenges, are of low degree. -/
theorem Strategy.LowDegree.oracles {P : Strategy} {S : Shape} (h : P.LowDegree S)
    (aL bL a : K) : Verifier.LowDegree S.db (P.oracles aL bL a) :=
  ⟨h.main, h.pre, h.perm aL bL, h.quot aL bL a⟩

open Classical in
theorem Strategy.card_badL_le (P : Strategy) (S : Shape) (idStart idEnd : ℕ) :
    (Finset.univ.filter fun x : K × K × K × K =>
        ¬ LogUpRoundGood S idStart idEnd P.main P.pre x.1 x.2.1).card ≤
      6 * (∑ i ∈ Finset.range 5, 2 ^ S.db i * (airs.getD i default).occsPerRow) *
        Fintype.card K * Fintype.card (K × K) :=
  (card_filter_le_of_pair (fun p : K × K => ¬ LogUpRoundGood S idStart idEnd P.main P.pre p.1 p.2)
    _ fun _ hx => hx).trans
    (Nat.mul_le_mul_right _ (card_bad_logup_round_le S idStart idEnd P.main P.pre))

open Classical in
theorem Strategy.card_badA_le (P : Strategy) (S : Shape) :
    (Finset.univ.filter fun x : K × K × K × K =>
        ¬ AlphaRoundGood S P.main P.pre (P.perm x.1 x.2.1) (P.terminal x.1 x.2.1) x.1 x.2.1
          x.2.2.1).card ≤
      Fintype.card K * (Fintype.card K *
        ((∑ i ∈ Finset.range 5, (airs.getD i default).constraints.length) *
          Fintype.card K)) := by
  refine card_filter_prod_le _ _ fun aL => card_filter_prod_le _ _ fun bL => ?_
  refine (card_filter_le_fst _
    (fun a => ¬ AlphaRoundGood S P.main P.pre (P.perm aL bL) (P.terminal aL bL) aL bL a)
    fun y hy => hy).trans (Nat.mul_le_mul_right _ ?_)
  exact card_bad_alpha_round_le S _ _ _ _ aL bL

open Classical in
theorem Strategy.card_badZ_le (P : Strategy) (S : Shape) (hdeg : P.LowDegree S) :
    (Finset.univ.filter fun x : K × K × K × K =>
        ¬ ZetaRoundGood S P.main P.pre (P.perm x.1 x.2.1) (P.terminal x.1 x.2.1)
          (P.quot x.1 x.2.1 x.2.2.1) x.1 x.2.1 x.2.2.1 x.2.2.2).card ≤
      Fintype.card K * (Fintype.card K *
        (Fintype.card K * ∑ i ∈ Finset.range 5, 4 * 2 ^ S.db i)) := by
  refine card_filter_prod_le _ _ fun aL => card_filter_prod_le _ _ fun bL =>
    card_filter_prod_le _ _ fun a => ?_
  exact card_bad_zeta_round_le S P.main P.pre (P.perm aL bL) (P.terminal aL bL) (P.quot aL bL a)
    aL bL a (hdeg.oracles aL bL a)

/-- The union bound for three predicates. -/
theorem card_filter_le_three {α : Type*} [Fintype α] (B L A Z : α → Prop) [DecidablePred B]
    [DecidablePred L] [DecidablePred A] [DecidablePred Z] (h : ∀ x, B x → L x ∨ A x ∨ Z x) :
    (Finset.univ.filter B).card ≤
      (Finset.univ.filter L).card + (Finset.univ.filter A).card + (Finset.univ.filter Z).card := by
  classical
  have hsub : Finset.univ.filter B ⊆
      (Finset.univ.filter L ∪ Finset.univ.filter A) ∪ Finset.univ.filter Z := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    rcases h x hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

theorem errorBound_arith (N cA cZ q l a z : ℕ) (hL : l ≤ 6 * N * q * (q * q))
    (hA : a ≤ q * (q * (cA * q))) (hZ : z ≤ q * (q * (q * cZ))) :
    l + a + z ≤ (6 * N + cA + cZ) * q ^ 3 := by
  have : (6 * N + cA + cZ) * q ^ 3 = 6 * N * q * (q * q) + q * (q * (cA * q)) +
      q * (q * (q * cZ)) := by ring
  rw [this]
  omega

open Classical in
/-- **The IOP is sound with error `errorBound / |K|`**: the sum of the three rounds' counts,
for a round-by-round strategy with commitments of degree `≤ 2^{db}`. -/
theorem card_bad_le_proof (P : Strategy) (S : Shape) (hdeg : P.LowDegree S) (idStart idEnd : ℕ) :
    (Finset.univ.filter (P.Bad S idStart idEnd)).card ≤
      errorBound S (∑ i ∈ Finset.range 5, 2 ^ S.db i * (airs.getD i default).occsPerRow) *
        Fintype.card K ^ 3 := by
  have hL := P.card_badL_le S idStart idEnd
  rw [Fintype.card_prod] at hL
  exact (card_filter_le_three _ _ _ _ (P.bad_imp S idStart idEnd)).trans
    (errorBound_arith _
      (∑ i ∈ Finset.range 5, (airs.getD i default).constraints.length)
      (∑ i ∈ Finset.range 5, 4 * 2 ^ S.db i) (Fintype.card K) _ _ _ hL (P.card_badA_le S)
      (P.card_badZ_le S hdeg))

end Verifier
