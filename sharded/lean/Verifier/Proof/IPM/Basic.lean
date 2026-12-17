import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Rat.Defs
import Verifier.Spec.Ideal
import Verifier.Proof.IPM.Lazy

/-!
# The ideal permutation model: traces and fresh answers

The statements below are the interface the rest of the proof uses; all are proved here.

* `run` is a monad morphism; `Bounded` composes along `bind`.
* `trace π A`: the queries `A` makes against `π`, each with its answer, in order.
* `Fresh h q`: the answer to `q` is not determined by the history `h`.
* `prob_hitsBad_le`: the probability that some fresh query receives an answer in a
  history-dependent bad set of size `≤ b` is at most `2·n·b / |D|` (when `2n ≤ |D|`).
* `prob_hitsChainBad_le`: the same for the forward chain `a, π a, …, π^k a` starting at a
  fresh forward answer `a` (the Fiat–Shamir query phase draws many outputs this way).

The probabilistic statements are proved by **lazy sampling** (`Proof/IPM/Lazy.lean`):
conditioned on a history, the answer to a fresh query takes each value with probability at
most `1 / (|D| − |history|)` (a swap of two unused values is a bijection between the
consistent permutations), and a union bound along the query tree (`card_hitsE_le`).  For
chains (`card_chain_le`), each step either evaluates `π` at a point not yet an input (a fresh
answer again) or hits one of the `≤ n + k` known inputs.

The proofs count in `ℚ` with `probPerm E`, the fraction of permutations satisfying `E`;
`uniform_le_of_probPerm_le` transfers a bound to the headline's
`Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm D))`.
-/

namespace Verifier

open Classical in
/-- The fraction of permutations of `D` satisfying `E`: the probability of `E` when the
permutation is uniformly random. -/
noncomputable def probPerm {D : Type} [Fintype D] [DecidableEq D] (E : Equiv.Perm D → Prop) :
    ℚ :=
  ((Finset.univ.filter E).card : ℚ) / Fintype.card (Equiv.Perm D)

/-- Every set of permutations is measurable (`permMeasurableSpace` is the discrete
σ-algebra), in particular every singleton. -/
instance permMeasurableSingletonClass {D : Type} : MeasurableSingletonClass (Equiv.Perm D) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- **From `probPerm` to Mathlib's uniform distribution**: a bound `T / 2^k` on the fraction
of permutations satisfying `E` is the same bound on the uniform measure of `{π | E π}`.
(Stated with `Set.ofPred E`, which is `{π | E π}` up to eta: instantiated at the headline's
`E = fun π => …` it is the headline's set verbatim.  With `{π | E π}` the instance carries a
beta-redex, and the kernel, comparing it with the headline's statement, unfolds the uniform
measure — a sum over all permutations — instead of reducing the redex.) -/
theorem uniform_le_of_probPerm_le {D : Type} [Fintype D] [DecidableEq D]
    (E : Equiv.Perm D → Prop) (T k : ℕ) (h : probPerm E ≤ T / 2 ^ k) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm D)) (Set.ofPred E) ≤
      (T : ENNReal) / 2 ^ k := by
  classical
  rw [MeasureTheory.Measure.uniformOfFinset_apply, Finset.card_univ]
  set N := Fintype.card (Equiv.Perm D)
  have hN : 0 < N := Fintype.card_pos
  have hcard : (Finset.univ.filter fun π => π ∈ Set.ofPred E).card = (Finset.univ.filter E).card := by
    congr 1
  rw [hcard]
  set a := (Finset.univ.filter E).card
  have hq : (a : ℚ) * 2 ^ k ≤ T * N := by
    unfold probPerm at h
    rw [div_le_div_iff₀ (by exact_mod_cast hN) (by positivity)] at h
    exact h
  have hn : a * 2 ^ k ≤ T * N := by exact_mod_cast hq
  rw [ENNReal.div_le_iff (by exact_mod_cast hN.ne') (by simp), mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast (show a * 2 ^ k ≤ N * T by rw [mul_comm N]; exact hn)

end Verifier

namespace Verifier.OracleComp

variable {D α β : Type}

theorem run_pure (π : Equiv.Perm D) (a : α) : (Pure.pure a : OracleComp D α).run π = a := rfl

theorem run_bind (π : Equiv.Perm D) (A : OracleComp D α) (f : α → OracleComp D β) :
    (A >>= f).run π = (f (A.run π)).run π := by
  induction A with
  | pure a => rfl
  | query q k ih => exact ih _

instance : LawfulMonad (OracleComp D) :=
  LawfulMonad.mk' _
    (id_map := fun x => by
      induction x with
      | pure a => rfl
      | query q k ih => exact congrArg (query q) (funext ih))
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun x f g => by
      induction x with
      | pure a => rfl
      | query q k ih => exact congrArg (query q) (funext ih))

theorem Bounded.mono {A : OracleComp D α} {n m : ℕ} (h : A.Bounded n) (hnm : n ≤ m) :
    A.Bounded m := by
  induction A generalizing n m with
  | pure a => trivial
  | query q k ih =>
    match n, m, h, hnm with
    | 0, _, h, _ => exact h.elim
    | n + 1, 0, _, hnm => omega
    | n + 1, m + 1, h, hnm => exact fun y => ih y (h y) (by omega)

theorem Bounded.bind {A : OracleComp D α} {f : α → OracleComp D β} {n m : ℕ}
    (hA : A.Bounded n) (hf : ∀ a, (f a).Bounded m) : (A >>= f).Bounded (n + m) := by
  induction A generalizing n with
  | pure a => exact (hf a).mono (Nat.le_add_left _ _)
  | query q k ih =>
    match n, hA with
    | 0, hA => exact hA.elim
    | n + 1, hA =>
      show Bounded (query q fun y => OracleComp.bind (k y) f) (n + 1 + m)
      rw [Nat.add_right_comm]
      exact fun y => ih y (hA y)

theorem bounded_perm (x : D) : (perm x).Bounded 1 := fun _ => trivial

theorem bounded_permInv (y : D) : (permInv y).Bounded 1 := fun _ => trivial

/-! ## Traces -/

/-- The edge of `π` a query reveals: `(input, output)`. -/
def edgeOf : Query D → D → D × D
  | .fwd x, a => (x, a)
  | .inv y, a => (a, y)

/-- The queries `A` makes against `π`, each with its answer, in order. -/
def trace (π : Equiv.Perm D) : OracleComp D α → List (Query D × D)
  | pure _ => []
  | query q k => (q, answer π q) :: trace π (k (answer π q))

theorem trace_bind (π : Equiv.Perm D) (A : OracleComp D α) (f : α → OracleComp D β) :
    (A >>= f).trace π = A.trace π ++ (f (A.run π)).trace π := by
  induction A with
  | pure a => rfl
  | query q k ih =>
    show (q, answer π q) :: trace π (OracleComp.bind (k (answer π q)) f) = _
    rw [show OracleComp.bind (k (answer π q)) f = (k (answer π q) >>= f) from rfl, ih]
    rfl

theorem trace_length_le {A : OracleComp D α} {n : ℕ} (h : A.Bounded n) (π : Equiv.Perm D) :
    (A.trace π).length ≤ n := by
  induction A generalizing n with
  | pure a => exact Nat.zero_le _
  | query q k ih =>
    match n, h with
    | 0, h => exact h.elim
    | n + 1, h => exact Nat.succ_le_succ (ih _ (h _))

/-- Every traced answer is the permutation's: the revealed edge `(x, y)` has `π x = y`. -/
theorem trace_edge (π : Equiv.Perm D) (A : OracleComp D α) :
    ∀ e ∈ A.trace π, π (edgeOf e.1 e.2).1 = (edgeOf e.1 e.2).2 := by
  induction A with
  | pure a => simp [trace]
  | query q k ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · cases q <;> simp [edgeOf, answer]
    · exact ih _ e he

/-- The answer to `q` is not determined by the history `h`: a forward query on an input not
yet seen, or an inverse query on an output not yet seen. -/
def Fresh (h : List (Query D × D)) : Query D → Prop
  | .fwd x => ∀ e ∈ h, (edgeOf e.1 e.2).1 ≠ x
  | .inv y => ∀ e ∈ h, (edgeOf e.1 e.2).2 ≠ y

/-- A history-dependent set of bad answers for the next query. -/
abbrev BadSet (D : Type) := List (Query D × D) → Query D → Finset D

/-- Some fresh query of the trace `t` receives a bad answer. -/
def HitsBad (bad : BadSet D) (t : List (Query D × D)) : Prop :=
  ∃ (i : ℕ) (hi : i < t.length),
    Fresh (t.take i) t[i].1 ∧ t[i].2 ∈ bad (t.take i) t[i].1

/-! ## Lazy sampling along the query tree

`edges h` is the partial permutation a history `h` reveals, and `consistentPerms (edges h)`
(`Proof/IPM/Lazy.lean`) the permutations consistent with it.  `hitsE E π h A` says that some
query of `A`, run against `π` after the history `h`, satisfies the per-query event `E` (a
predicate of the history before the query, the query, its answer and `π`).
`card_hitsE_le` is the union bound along the tree: if, given any history of length `< L`,
each per-query event has conditional probability `≤ ε`, then `hitsE` has conditional
probability `≤ n·ε` for an `n`-query algorithm. -/

/-- The edges of the permutation a history reveals. -/
def edges (h : List (Query D × D)) : List (D × D) := h.map fun e => edgeOf e.1 e.2

/-- Some query of `A`, run against `π` after the history `h`, satisfies the per-query event
`E h' q a π` (`h'` the history before the query `q`, `a` its answer). -/
def hitsE (E : List (Query D × D) → Query D → D → Equiv.Perm D → Prop) (π : Equiv.Perm D) :
    List (Query D × D) → OracleComp D α → Prop
  | _, pure _ => False
  | h, query q k => E h q (answer π q) π ∨ hitsE E π (h ++ [(q, answer π q)]) (k (answer π q))

theorem hitsE_iff (E : List (Query D × D) → Query D → D → Equiv.Perm D → Prop)
    (π : Equiv.Perm D) (A : OracleComp D α) (h : List (Query D × D)) :
    hitsE E π h A ↔ ∃ (i : ℕ) (hi : i < (A.trace π).length),
      E (h ++ (A.trace π).take i) (A.trace π)[i].1 (A.trace π)[i].2 π := by
  induction A generalizing h with
  | pure a => simp [hitsE, trace]
  | query q k ih =>
    rw [hitsE, ih]
    simp only [trace, List.length_cons]
    constructor
    · rintro (hE | ⟨i, hi, hE⟩)
      · exact ⟨0, Nat.succ_pos _, by simpa using hE⟩
      · exact ⟨i + 1, by omega, by simpa using hE⟩
    · rintro ⟨_ | i, hi, hE⟩
      · left; simpa using hE
      · right; exact ⟨i, by omega, by simpa using hE⟩

/-- The per-query event of `HitsBad`. -/
def badE (bad : BadSet D) : List (Query D × D) → Query D → D → Equiv.Perm D → Prop :=
  fun h q a _ => Fresh h q ∧ a ∈ bad h q

theorem hitsBad_iff (bad : BadSet D) (π : Equiv.Perm D) (A : OracleComp D α) :
    HitsBad bad (A.trace π) ↔ hitsE (badE bad) π [] A := by
  rw [hitsE_iff]
  simp [HitsBad, badE]

section Lazy

open Verifier.IPM Finset

variable [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
theorem edges_append (h : List (Query D × D)) (q : Query D) (a : D) :
    edges (h ++ [(q, a)]) = edges h ++ [edgeOf q a] := by
  simp [edges]

theorem consistentPerms_edges_nil :
    consistentPerms (edges ([] : List (Query D × D))) = univ := by
  simp [edges, consistentPerms_nil]

theorem mem_consistentPerms_edges_append {h : List (Query D × D)} {q : Query D} {a : D}
    {π : Equiv.Perm D} :
    π ∈ consistentPerms (edges (h ++ [(q, a)])) ↔
      π ∈ consistentPerms (edges h) ∧ answer π q = a := by
  rw [edges_append, mem_consistentPerms_append]
  cases q with
  | fwd x => rfl
  | inv y =>
    simp only [edgeOf, answer, Equiv.symm_apply_eq]
    exact and_congr_right fun _ => eq_comm

/-- Splitting the permutations consistent with a history by the answer to the next query. -/
theorem card_filter_eq_sum_query (h : List (Query D × D)) (q : Query D)
    (P : Equiv.Perm D → Prop) [DecidablePred P] :
    ((consistentPerms (edges h)).filter P).card =
      ∑ a, ((consistentPerms (edges (h ++ [(q, a)]))).filter P).card := by
  cases q with
  | fwd x => simp only [edges_append, edgeOf]; exact card_filter_eq_sum_fwd _ x P
  | inv y => simp only [edges_append, edgeOf]; exact card_filter_eq_sum_inv _ y P

theorem card_eq_sum_query (h : List (Query D × D)) (q : Query D) :
    ((consistentPerms (edges h)).card : ℚ) =
      ∑ a, ((consistentPerms (edges (h ++ [(q, a)]))).card : ℚ) := by
  have := card_filter_eq_sum_query h q (fun _ => True)
  simp only [filter_true] at this
  exact_mod_cast this

/-- **Lazy sampling.**  Given a history `h`, the answer to a fresh query takes each value
with conditional probability at most `1 / (|D| − L)`, for any `|h| ≤ L < |D|`. -/
theorem card_fresh_le_div {h : List (Query D × D)} {q : Query D} (hq : Fresh h q) (a : D)
    {L : ℕ} (hL : h.length ≤ L) (hLD : L < Fintype.card D) :
    ((consistentPerms (edges (h ++ [(q, a)]))).card : ℚ) ≤
      (consistentPerms (edges h)).card / ((Fintype.card D : ℚ) - L) := by
  have hlen : (edges h).length ≤ L := by simpa [edges] using hL
  cases q with
  | fwd x =>
    simp only [edges_append, edgeOf]
    refine card_fwd_le_div ?_ a hlen hLD
    simp only [edges, List.map_map, List.mem_map, not_exists, not_and]
    exact fun e he hx => hq e he hx
  | inv y =>
    simp only [edges_append, edgeOf]
    refine card_inv_le_div ?_ a hlen hLD
    simp only [edges, List.map_map, List.mem_map, not_exists, not_and]
    exact fun e he hy => hq e he hy

open Classical in
/-- **Union bound along the query tree.** -/
theorem card_hitsE_le (E : List (Query D × D) → Query D → D → Equiv.Perm D → Prop) {ε : ℚ}
    (hε : 0 ≤ ε) {L : ℕ}
    (hE : ∀ h q, h.length < L →
      (((consistentPerms (edges h)).filter fun π => E h q (answer π q) π).card : ℚ) ≤
        ε * (consistentPerms (edges h)).card)
    (A : OracleComp D α) {n : ℕ} (hA : A.Bounded n) (h : List (Query D × D))
    (hL : h.length + n ≤ L) :
    (((consistentPerms (edges h)).filter fun π => hitsE E π h A).card : ℚ) ≤
      n * ε * (consistentPerms (edges h)).card := by
  induction A generalizing n h with
  | pure a =>
    have h0 : ((consistentPerms (edges h)).filter fun π => hitsE E π h (pure a)) = ∅ :=
      filter_eq_empty_iff.2 fun _ _ h => h
    rw [h0, card_empty, Nat.cast_zero]
    positivity
  | query q k ih =>
    cases n with
    | zero => exact hA.elim
    | succ n =>
      have h1 : (((consistentPerms (edges h)).filter fun π => hitsE E π h (query q k)).card : ℚ)
          ≤ (((consistentPerms (edges h)).filter fun π => E h q (answer π q) π).card : ℚ) +
            (((consistentPerms (edges h)).filter fun π =>
              hitsE E π (h ++ [(q, answer π q)]) (k (answer π q))).card : ℚ) := by
        rw [← Nat.cast_add, Nat.cast_le]
        refine le_trans (card_le_card ?_) (card_union_le _ _)
        intro π hπ
        rw [mem_filter] at hπ
        rcases hπ with ⟨hπ, hE | hE⟩
        · exact mem_union_left _ (mem_filter.2 ⟨hπ, hE⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hπ, hE⟩)
      have h2 : (((consistentPerms (edges h)).filter fun π =>
              hitsE E π (h ++ [(q, answer π q)]) (k (answer π q))).card : ℚ) ≤
          n * ε * (consistentPerms (edges h)).card := by
        rw [card_filter_eq_sum_query h q, card_eq_sum_query h q, mul_sum]
        push_cast
        refine sum_le_sum fun a _ => ?_
        rw [filter_congr (q := fun π => hitsE E π (h ++ [(q, a)]) (k a)) (fun π hπ => by
          rw [(mem_consistentPerms_edges_append.1 hπ).2])]
        exact ih a (hA a) _ (by simp; omega)
      calc _ ≤ _ := h1
        _ ≤ ε * (consistentPerms (edges h)).card + n * ε * (consistentPerms (edges h)).card :=
          add_le_add (hE h q (by omega)) h2
        _ = ((n + 1 : ℕ) : ℚ) * ε * (consistentPerms (edges h)).card := by push_cast; ring

open Classical in
theorem probPerm_le_of_card {P : Equiv.Perm D → Prop} {r : ℚ}
    (h : ((univ.filter P).card : ℚ) ≤ r * (Fintype.card (Equiv.Perm D) : ℚ)) :
    probPerm P ≤ r := by
  unfold probPerm
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact h

end Lazy

/-- **Fresh answers are unpredictable.**  If every bad set has at most `b` elements and `A`
makes at most `n` queries, the probability that some fresh query gets a bad answer is at
most `2·n·b / |D|`. -/
theorem prob_hitsBad_le [Fintype D] [DecidableEq D] (A : OracleComp D α) {n b : ℕ}
    (hA : A.Bounded n) (bad : BadSet D) (hb : ∀ h q, (bad h q).card ≤ b)
    (hn : 2 * n ≤ Fintype.card D) :
    probPerm (fun π => HitsBad bad (A.trace π)) ≤ 2 * n * b / Fintype.card D := by
  classical
  open Verifier.IPM Finset in
  have hnN : (n : ℚ) ≤ Fintype.card D := by exact_mod_cast (by omega : n ≤ Fintype.card D)
  have hε : (0 : ℚ) ≤ b / ((Fintype.card D : ℚ) - n) :=
    div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hE : ∀ (h : List (Query D × D)) q, h.length < n →
      (((consistentPerms (edges h)).filter fun π => badE bad h q (answer π q) π).card : ℚ) ≤
        b / ((Fintype.card D : ℚ) - n) * (consistentPerms (edges h)).card := by
    intro h q hh
    by_cases hq : Fresh h q
    · rw [card_filter_eq_sum_query h q]
      push_cast
      calc ∑ a, ((((consistentPerms (edges (h ++ [(q, a)]))).filter
              fun π => badE bad h q (answer π q) π).card : ℕ) : ℚ)
          ≤ ∑ a, if a ∈ bad h q then
              ((consistentPerms (edges h)).card : ℚ) / ((Fintype.card D : ℚ) - n) else 0 := by
            refine sum_le_sum fun a _ => ?_
            split_ifs with ha
            · exact (Nat.cast_le.2 (card_filter_le _ _)).trans
                (card_fresh_le_div hq a hh.le (by omega))
            · rw [filter_eq_empty_iff.2 fun π hπ hP => by
                rw [(mem_consistentPerms_edges_append.1 hπ).2] at hP
                exact ha hP.2]
              simp
        _ = (bad h q).card *
              (((consistentPerms (edges h)).card : ℚ) / ((Fintype.card D : ℚ) - n)) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
        _ ≤ b * (((consistentPerms (edges h)).card : ℚ) / ((Fintype.card D : ℚ) - n)) := by
            gcongr
            exact_mod_cast hb h q
        _ = _ := by ring
    · rw [filter_false_of_mem (fun π _ hP => hq hP.1)]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg hε (Nat.cast_nonneg _)
  have key := card_hitsE_le (badE bad) hε hE A hA [] (by simp)
  rw [consistentPerms_edges_nil, card_univ] at key
  refine (probPerm_le_of_card (r := n * (b / ((Fintype.card D : ℚ) - n))) ?_).trans ?_
  · refine le_trans (le_of_eq (congrArg (fun s : Finset _ => ((s.card : ℕ) : ℚ)) ?_))
      (key.trans (le_of_eq (by ring)))
    ext π
    simp [hitsBad_iff]
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    have hN : (0 : ℚ) < Fintype.card D := by exact_mod_cast (by omega : 0 < Fintype.card D)
    have h2n : 2 * (n : ℚ) ≤ Fintype.card D := by exact_mod_cast hn
    have hd : (0 : ℚ) < (Fintype.card D : ℚ) - n := by
      have : (0 : ℚ) < n := by exact_mod_cast hn0
      linarith
    rw [mul_div_assoc', div_le_div_iff₀ hd hN]
    have hnb : (0 : ℚ) ≤ n * b := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (Fintype.card D : ℚ) ≤
      2 * ((Fintype.card D : ℚ) - n)) hnb]

/-! ## Forward chains -/

/-- `[a, π a, …, π^k a]`. -/
def iterList (π : Equiv.Perm D) (a : D) : ℕ → List D
  | 0 => [a]
  | k + 1 => a :: iterList π (π a) k

/-- A history-dependent set of bad chains of length `k + 1`. -/
abbrev ChainBad (D : Type) := List (Query D × D) → Query D → Finset (List D)

/-- Some fresh forward query of `t` receives an answer `a` whose chain `a, π a, …, π^k a` is
bad. -/
def HitsChainBad (k : ℕ) (bad : ChainBad D) (π : Equiv.Perm D) (t : List (Query D × D)) :
    Prop :=
  ∃ (i : ℕ) (hi : i < t.length), (∃ x, t[i].1 = .fwd x) ∧
    Fresh (t.take i) t[i].1 ∧ iterList π t[i].2 k ∈ bad (t.take i) t[i].1

/-- The per-query event of `HitsChainBad`. -/
def chainE (k : ℕ) (bad : ChainBad D) :
    List (Query D × D) → Query D → D → Equiv.Perm D → Prop :=
  fun h q a π => (∃ x, q = .fwd x) ∧ Fresh h q ∧ iterList π a k ∈ bad h q

theorem hitsChainBad_iff (k : ℕ) (bad : ChainBad D) (π : Equiv.Perm D) (A : OracleComp D α) :
    HitsChainBad k bad π (A.trace π) ↔ hitsE (chainE k bad) π [] A := by
  rw [hitsE_iff]
  simp [HitsChainBad, chainE]

section Chain

open Verifier.IPM Finset

variable [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- The chains with first element `a`, split into `a` and the rest, are at most all chains. -/
theorem sum_card_preimage_cons_le (B : Finset (List D)) :
    ∑ a, (B.preimage (List.cons a) List.cons_injective.injOn).card ≤ B.card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p => p.1 :: p.2) ?_ ?_
  · intro p hp
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_preimage] at hp
    exact hp.2
  · rintro ⟨a, l⟩ - ⟨b, m⟩ - h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- **Lazy sampling of a forward chain.**  Given edges `E` and a point `x` that is not yet
an input, the chain `π x, π² x, …, π^{k+1} x` lies in `B` with conditional probability at
most `|B| / (|D| − L)^{k+1} + k·L / (|D| − L)`, for `|E| + k + 1 ≤ L < |D|`: either every
step of the chain evaluates `π` at a point not yet an input (then the chain is a sequence of
fresh answers, each taking any given value with probability `≤ 1/(|D| − L)`), or some step
hits one of the `≤ L` known inputs. -/
theorem card_chain_le (k : ℕ) (E : List (D × D)) (x : D) (B : Finset (List D)) {L : ℕ}
    (hx : x ∉ E.map Prod.fst) (hL : E.length + k + 1 ≤ L) (hLD : L < Fintype.card D) :
    (((consistentPerms E).filter fun π => iterList π (π x) k ∈ B).card : ℚ) ≤
      (consistentPerms E).card * (B.card / ((Fintype.card D : ℚ) - L) ^ (k + 1) +
        k * L / ((Fintype.card D : ℚ) - L)) := by
  have hd : (0 : ℚ) < (Fintype.card D : ℚ) - L := by
    have : (L : ℚ) < Fintype.card D := by exact_mod_cast hLD
    linarith
  have hc0 : ∀ E : List (D × D), (0 : ℚ) ≤ (consistentPerms E).card := fun _ => Nat.cast_nonneg _
  induction k generalizing E x B with
  | zero =>
    rw [card_filter_eq_sum_fwd E x]
    push_cast
    calc ∑ a, ((((consistentPerms (E ++ [(x, a)])).filter
            fun π => iterList π (π x) 0 ∈ B).card : ℕ) : ℚ)
        ≤ ∑ a, if [a] ∈ B then
            ((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L) else 0 := by
          refine sum_le_sum fun a _ => ?_
          split_ifs with ha
          · exact (Nat.cast_le.2 (card_filter_le _ _)).trans
              (card_fwd_le_div hx a (by omega) hLD)
          · rw [filter_eq_empty_iff.2 fun π hπ hP => by
              have hπx : π x = a := (mem_consistentPerms_append.1 hπ).2
              rw [hπx] at hP
              exact ha hP]
            simp
      _ = (univ.filter fun a => [a] ∈ B).card *
            (((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L)) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ B.card * (((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L)) := by
          gcongr
          exact card_le_card_of_injOn (fun a => [a]) (fun a ha => by simpa using ha)
            (fun a _ b _ h => by simpa using h)
      _ = _ := by ring
  | succ k ih =>
    have hcd : 0 ≤ ((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L) :=
      div_nonneg (hc0 E) hd.le
    let C : Finset D := insert x (E.map Prod.fst).toFinset
    have hC : C.card ≤ E.length + 1 :=
      (card_insert_le _ _).trans (by simpa using List.toFinset_card_le (E.map Prod.fst))
    rw [card_filter_eq_sum_fwd E x]
    push_cast
    rw [← sum_add_sum_compl C]
    have h1 : ∑ a ∈ C, ((((consistentPerms (E ++ [(x, a)])).filter
          fun π => iterList π (π x) (k + 1) ∈ B).card : ℕ) : ℚ) ≤
        (E.length + 1) * (((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L)) := by
      calc _ ≤ ∑ _a ∈ C, ((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L) :=
            sum_le_sum fun a _ => (Nat.cast_le.2 (card_filter_le _ _)).trans
              (card_fwd_le_div hx a (by omega) hLD)
        _ = C.card * (((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by gcongr; exact_mod_cast hC
    have h2 : ∑ a ∈ Cᶜ, ((((consistentPerms (E ++ [(x, a)])).filter
          fun π => iterList π (π x) (k + 1) ∈ B).card : ℕ) : ℚ) ≤
        ((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L) /
            ((Fintype.card D : ℚ) - L) ^ (k + 1) * B.card +
          k * L / ((Fintype.card D : ℚ) - L) * (consistentPerms E).card := by
      calc _ ≤ ∑ a ∈ Cᶜ, (((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L) *
              ((B.preimage (List.cons a) List.cons_injective.injOn).card /
                ((Fintype.card D : ℚ) - L) ^ (k + 1)) +
              ((consistentPerms (E ++ [(x, a)])).card : ℚ) *
                (k * L / ((Fintype.card D : ℚ) - L))) := by
            refine sum_le_sum fun a ha => ?_
            have haC : a ∉ C := by simpa using ha
            have hxa : a ≠ x := fun h => haC (h ▸ mem_insert_self _ _)
            have haE : a ∉ E.map Prod.fst := fun h =>
              haC (mem_insert_of_mem (List.mem_toFinset.2 h))
            have hfresh : a ∉ (E ++ [(x, a)]).map Prod.fst := by
              simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
                List.mem_singleton, not_or]
              exact ⟨haE, hxa⟩
            rw [filter_congr (q := fun π =>
                iterList π (π a) k ∈ B.preimage (List.cons a) List.cons_injective.injOn)
              (fun π hπ => by
                have hπx : π x = a := (mem_consistentPerms_append.1 hπ).2
                simp only [mem_preimage, iterList, hπx])]
            refine (ih (E ++ [(x, a)]) a _ hfresh (by simp; omega)).trans ?_
            rw [mul_add]
            refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ ?_) _
            · exact card_fwd_le_div hx a (by omega) hLD
            · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hd.le _)
        _ ≤ ∑ a, (((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L) *
              ((B.preimage (List.cons a) List.cons_injective.injOn).card /
                ((Fintype.card D : ℚ) - L) ^ (k + 1)) +
              ((consistentPerms (E ++ [(x, a)])).card : ℚ) *
                (k * L / ((Fintype.card D : ℚ) - L))) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
              add_nonneg (mul_nonneg hcd (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hd.le _)))
                (mul_nonneg (hc0 _) (div_nonneg (by positivity) hd.le))
        _ = ((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L) /
              ((Fintype.card D : ℚ) - L) ^ (k + 1) *
                ∑ a, ((B.preimage (List.cons a) List.cons_injective.injOn).card : ℚ) +
            k * L / ((Fintype.card D : ℚ) - L) *
              ∑ a, ((consistentPerms (E ++ [(x, a)])).card : ℚ) := by
            rw [sum_add_distrib, mul_sum, mul_sum]
            congr 1 <;> refine sum_congr rfl fun a _ => by ring
        _ ≤ _ := by
            have hs : ∑ a, ((B.preimage (List.cons a) List.cons_injective.injOn).card : ℚ) ≤
                B.card := by exact_mod_cast sum_card_preimage_cons_le B
            have he : ∑ a, ((consistentPerms (E ++ [(x, a)])).card : ℚ) =
                (consistentPerms E).card := by exact_mod_cast (card_eq_sum_fwd E x).symm
            rw [he]
            gcongr
    have hEL : ((E.length : ℚ) + 1) ≤ L := by exact_mod_cast (by omega : E.length + 1 ≤ L)
    have h3 := mul_le_mul_of_nonneg_right hEL hcd
    have e1 : ((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L) /
        ((Fintype.card D : ℚ) - L) ^ (k + 1) * B.card =
        (consistentPerms E).card * (B.card / ((Fintype.card D : ℚ) - L) ^ (k + 1 + 1)) := by
      field_simp
      ring
    have e2 : ((consistentPerms E).card : ℚ) * (((k : ℚ) + 1) * L / ((Fintype.card D : ℚ) - L)) =
        k * L / ((Fintype.card D : ℚ) - L) * (consistentPerms E).card +
          L * (((consistentPerms E).card : ℚ) / ((Fintype.card D : ℚ) - L)) := by
      ring
    rw [mul_add, e2, ← e1]
    linarith

end Chain

/-- **Fresh forward chains are unpredictable.**  The chain from a fresh forward answer is
close to `k + 1` independent uniform states: the probability that some fresh forward query
starts a bad chain is at most `n · (2^{k+1}·b / |D|^{k+1} + 4·(k+1)·(n+k+1) / |D|)`. -/
theorem prob_hitsChainBad_le [Fintype D] [DecidableEq D] (A : OracleComp D α) {n k b : ℕ}
    (hA : A.Bounded n) (bad : ChainBad D) (hb : ∀ h q, (bad h q).card ≤ b)
    (hn : 2 * (n + k + 1) ≤ Fintype.card D) :
    probPerm (fun π => HitsChainBad k bad π (A.trace π)) ≤
      n * (2 ^ (k + 1) * b / (Fintype.card D : ℚ) ^ (k + 1) +
        4 * (k + 1) * (n + k + 1) / Fintype.card D) := by
  classical
  open Verifier.IPM Finset in
  have hLD : n + k < Fintype.card D := by omega
  have hd : (0 : ℚ) < (Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ) := by
    have : ((n + k : ℕ) : ℚ) < Fintype.card D := by exact_mod_cast hLD
    linarith
  have hε : (0 : ℚ) ≤ b / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ)) ^ (k + 1) +
      k * ((n + k : ℕ) : ℚ) / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ)) :=
    add_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hd.le _))
      (div_nonneg (by positivity) hd.le)
  have hE : ∀ (h : List (Query D × D)) q, h.length < n →
      (((consistentPerms (edges h)).filter fun π => chainE k bad h q (answer π q) π).card : ℚ) ≤
        (b / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ)) ^ (k + 1) +
          k * ((n + k : ℕ) : ℚ) / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ))) *
          (consistentPerms (edges h)).card := by
    intro h q hh
    by_cases hq : (∃ x, q = .fwd x) ∧ Fresh h q
    · obtain ⟨⟨x, rfl⟩, hq⟩ := hq
      have hx : x ∉ (edges h).map Prod.fst := by
        simp only [edges, List.map_map, List.mem_map, not_exists, not_and]
        exact fun e he hx => hq e he hx
      rw [filter_congr (q := fun π => iterList π (π x) k ∈ bad h (.fwd x))
        (fun π _ => by simp [chainE, hq, answer])]
      refine (card_chain_le k (edges h) x (bad h (.fwd x)) hx
        (by simp only [edges, List.length_map]; omega) hLD).trans ?_
      rw [mul_comm _ ((consistentPerms (edges h)).card : ℚ)]
      gcongr
      exact_mod_cast hb h _
    · rw [filter_eq_empty_iff.2 fun π _ hP => hq ⟨hP.1, hP.2.1⟩]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg hε (Nat.cast_nonneg _)
  have key := card_hitsE_le (chainE k bad) hε hE A hA [] (by simp)
  rw [consistentPerms_edges_nil, card_univ] at key
  refine (probPerm_le_of_card (r := n * (b / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ)) ^ (k + 1) +
      k * ((n + k : ℕ) : ℚ) / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ)))) ?_).trans ?_
  · refine le_trans (le_of_eq (congrArg (fun s : Finset _ => ((s.card : ℕ) : ℚ)) ?_))
      (key.trans (le_of_eq (by ring)))
    ext π
    simp [hitsChainBad_iff]
  · refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
    · -- `|D| − (n + k) ≥ |D| / 2`
      have h2d : (Fintype.card D : ℚ) / 2 ≤ (Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ) := by
        have : (2 * (n + k + 1) : ℚ) ≤ Fintype.card D := by exact_mod_cast hn
        push_cast; linarith
      have hN : (0 : ℚ) < Fintype.card D := by exact_mod_cast (by omega : 0 < Fintype.card D)
      calc (b : ℚ) / ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ)) ^ (k + 1)
          ≤ b / ((Fintype.card D : ℚ) / 2) ^ (k + 1) := by
            gcongr
        _ = 2 ^ (k + 1) * b / (Fintype.card D : ℚ) ^ (k + 1) := by
            rw [div_pow]; field_simp
    · have h2d : (Fintype.card D : ℚ) ≤ 2 * ((Fintype.card D : ℚ) - ((n + k : ℕ) : ℚ)) := by
        have : (2 * (n + k + 1) : ℚ) ≤ Fintype.card D := by exact_mod_cast hn
        push_cast; linarith
      have hN : (0 : ℚ) < Fintype.card D := by exact_mod_cast (by omega : 0 < Fintype.card D)
      rw [div_le_div_iff₀ hd hN]
      push_cast at h2d ⊢
      have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg _
      have hn' : (0 : ℚ) ≤ n := Nat.cast_nonneg _
      have hA1 : (k : ℚ) * (n + k) ≤ 2 * ((k + 1) * (n + k + 1)) := by nlinarith
      have hA2 : (0 : ℚ) ≤ (k : ℚ) * (n + k) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2d (by positivity : (0 : ℚ) ≤ 2 * ((k + 1) * (n + k + 1))),
        mul_le_mul_of_nonneg_right hA1 hN.le]

/-! ## Probability algebra -/

theorem probPerm_mono [Fintype D] [DecidableEq D] {E F : Equiv.Perm D → Prop}
    (h : ∀ π, E π → F π) : probPerm E ≤ probPerm F := by
  unfold probPerm
  gcongr with π
  exact h π

theorem probPerm_or_le [Fintype D] [DecidableEq D] (E F : Equiv.Perm D → Prop) :
    probPerm (fun π => E π ∨ F π) ≤ probPerm E + probPerm F := by
  classical
  unfold probPerm
  rw [← add_div]
  gcongr
  rw [← Nat.cast_add, Nat.cast_le]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  exact id

theorem probPerm_nonneg [Fintype D] [DecidableEq D] (E : Equiv.Perm D → Prop) :
    0 ≤ probPerm E := by
  unfold probPerm
  positivity

end Verifier.OracleComp
