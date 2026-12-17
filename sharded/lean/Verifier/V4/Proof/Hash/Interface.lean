import Verifier.V4.Proof.Hash.Absorb

/-!
# Hash structures of the v4 verifier in the ideal permutation model: interface

The analysis of `Proof/Hash/Interface.lean` (width 8 /
rate 4) for the **width-12** hash of the sharded v4 verifier: the ideal permutation `π` of
`St12 = Fp¹²` (rate 6, capacity 6), the leaf sponge `PaddingFreeSponge<_, 12, 6, 6>`, the
Merkle compression `TruncatedPermutation<_, 2, 6, 12>` on 6-element digests, and the duplex
challenger `DuplexChallenger<_, _, 12, 6>`.

The field-level argument is developed once for an arbitrary rate `w` (states `StW w =
Fp^(w+w)`, blocks `Blk w = Fp^w`, namespace `Verifier.HashW`, `Hash/Generic/`); this file
states it at `w = 6` for the v4 programs (`Hash/Calls.lean` … `Hash/Challenger.lean` bridge
the executable width-12 code to the field level).  `St12` is `StW 6` by definition.

## The argument (as in `Proof/Hash/Interface.lean`, with `w = 6`)

Write `lo x = x[0..6)`, `hi x = x[6..12)`; an *edge* is a pair `(x, π x)` revealed by a trace
entry, and its *first occurrence* is the first entry revealing it (`firstIdx`); at it the
answer is fresh (`Fresh`).

**Collision event** (`collBad`, `NoColl`).  A fresh answer `a` is bad if `lo a` or `hi a`
equals, up to adding `(j, 0, 0, 0, 0, 0)` with `|j| ≤ 6`, a *fixed block* (a half of the state
the query names, a half of either end of an earlier edge, or the zero block), or if `lo a`
equals a *window* `window j xc x'` (`1 ≤ j ≤ 5`) for a fixed input `x'` with a forward-first
duplex predecessor `xc`.  The offsets cover the challenger's `s[6] += k` (`k ≤ 6`) and its
constant initial capacities; the windows cover 6-element digests absorbed across two duplex
calls (in v4 a digest is absorbed after a run of 3-element `observeUsize`s, 3-element
challenge-field observations and 6-element digests, so its alignment in the rate is not fixed;
the windows cover every alignment `j ∈ 1..5`).  There are at most
`2·13·(4|h| + 3) + 5·(|h| + 1) ≤ 109·(|h| + 1)` targets of `p⁶` states each
(`card_collBad_le`; in general `(17w + 7)·(|h| + 1)`), so a collision has probability at
most `109·n²·p⁶ / (p¹² − n)`, which is `≤ n · 2^-240` for `n ≤ 2^128` (`prob_coll_le`).

**Links, uniqueness, timing**: as in `Proof/Hash/Interface.lean`: every hash
computation the verifier performs consists of forward-first edges created in increasing order
(`dchain_ff`, `mroot_ff`), two forward-first edges never share an output half up to offset
(`ff_unique`), so the history at the first occurrence of a duplex call determines the
transcript so far (`duplex_timing`, `absorbedBlocks`), and the history at the first
occurrence of the call absorbing a root determines every opening the verifier accepts
against it (`merkleVerify_extract`, `extractRows`).

## For the composition

Each challenge round's bad set is a function of the history `h` before a fresh forward query
`fwd x`: `absorbedOf h x` (the transcript so far) and, for the roots it contains,
`extractRows h root dims index`.  On a no-collision trace in which the verifier accepts:

* the call `x` a challenge is drawn from is fresh forward at `firstIdx t x`, with
  `absorbedBlocks (t.take (firstIdx t x)) x = some bs` (`duplex_timing`); for the v4
  transcripts, `sharedTranscript_timing` (the cross-shard transcript: tag, shard count, every
  shard's binding, then `(α_L, β_L)`) and `batchTranscript_timing` (each shard's own
  transcript: its binding, the shared pair, the permutation commitment, terminals, `α`, the
  quotient commitment, `ζ`).  These are **forked** transcripts: every one starts from the
  zero state, and chains are identified by their last input, so chains sharing a prefix are
  handled alike.  `pcsVerify` continues a batch transcript and interleaves `merkleVerify`
  calls: use `ChInv` with `observe_spec`, `sample_spec`, `duplexing_spec` there;
* every opening the verifier accepts against a root absorbed by `x'` is
  `extractRows (t.take (firstIdx t x')) root dims index` (`merkleVerify_extract`); with the
  preprocessed roots, which the verifier computes itself (`preRootWithInput`,
  `preRootRngOnly`), it is the honest rows (`merkleRoot_extract`);
* extraction and reconstruction are monotone in the history (`extractRows_mono`,
  `absorbedBlocks_mono`).

Notes.
* `merkleVerify` compares the computed root with `commit[0]?`; the lemmas take
  `hroot : commit[0]? = some root` and do not depend on whether the verifier also checks that
  a commitment holds exactly one root.
* FRI commit-phase trees are single matrices of `arity` challenge-field elements per row
  (`3·arity` base elements, cubic extension): `extractRows h root [(w, 2 ^ logFolded)] index`
  with `w` the width the verifier passes to `merkleVerify` (`Exec/Fri.lean`), for each
  candidate arity.
* All hypotheses on the trace are `∀ e ∈ t, π (inp e) = out e` (`OracleComp.trace_edge`) and
  `NoColl t`; calls of a program are in the trace via `trace_experimentV4` and
  `Prog.log_bind` (`V4/Proof/Exec/Log.lean`).
* `AbsorbedIn π t (digestBlk root) x'` (the root is absorbed, aligned or split across two
  calls, by the chain ending at `x'`): `observeDigest_absorbedIn` (`Hash/Absorb.lean`) — from
  a ghost state `ChInv π c xs bs`, `observeDigest root` followed by any `ChSpec` program that
  flushes pending inputs (`ChCall`, e.g. one that samples before observing anything else
  pending forever: `chCall_bind_right`, `chCall_sampleEF`) has a call `x'`, on the ghost chain,
  absorbing the root.  `x'` is then an earlier call of the same chain as the challenge call,
  hence first occurs before it (`duplex_timing`).
-/

namespace Verifier.V4.Hash

open OracleComp Verifier.HashW

/-! ## 1. The collision event -/

/-- **Size of the collision bad set**: at most `109·(|h| + 1)` targets of `p⁶` states each. -/
theorem card_collBad_le (h : Hist 6) (q : Query St12) :
    (collBad h q).card ≤ 109 * (h.length + 1) * Fintype.card Fp ^ 6 :=
  HashW.card_collBad_le h q

/-- **Probability of a collision**, exact form. -/
theorem prob_coll_le_exact {α : Type} (A : OracleComp St12 α) {n : ℕ} (hA : A.Bounded n)
    (hn : n < Fintype.card Fp ^ 12) :
    probPerm (fun π => ¬ NoColl (A.trace π)) ≤
      n * (109 * n * Fintype.card Fp ^ 6 / ((Fintype.card Fp : ℚ) ^ 12 - n)) := by
  have key := HashW.prob_coll_le_exact (w := 6) A hA (n := n)
    (by rw [show (6 + 6 : ℕ) = 12 from rfl]; exact hn)
  rw [show (17 : ℚ) * ((6 : ℕ) : ℚ) + 7 = 109 by norm_num,
    show (Fintype.card Fp : ℚ) ^ (6 + 6) = (Fintype.card Fp : ℚ) ^ 12 from rfl] at key
  exact key

/-- The arithmetic: `n · 109·n·p⁶/(p¹² − n) ≤ n / 2^240` for `p ≥ 15·2^60`, `n ≤ 2^128`. -/
theorem coll_arith6 (p n : ℕ) (hp : 15 * 2 ^ 60 ≤ p) (hn : n ≤ 2 ^ 128) :
    (n : ℚ) * (109 * n * p ^ 6 / ((p : ℚ) ^ 12 - n)) ≤ n / 2 ^ 240 := by
  set A : ℚ := 2 ^ 120 with hA
  have hA1 : (1 : ℚ) ≤ A := by rw [hA]; norm_num
  have hp0 : 15 * 2 ^ 60 ≤ (p : ℚ) := by exact_mod_cast hp
  set P : ℚ := (p : ℚ) ^ 6 with hP
  have hPA : 2 ^ 23 * A ^ 3 ≤ P := by
    have h1 : ((15 * 2 ^ 60 : ℚ)) ^ 6 ≤ (p : ℚ) ^ 6 := pow_le_pow_left₀ (by norm_num) hp0 6
    have h2 : 2 ^ 23 * A ^ 3 ≤ (15 * 2 ^ 60 : ℚ) ^ 6 := by rw [hA]; norm_num
    exact h2.trans h1
  have hnq : (n : ℚ) ≤ 2 ^ 8 * A := by
    have : (n : ℚ) ≤ 2 ^ 128 := by exact_mod_cast hn
    rw [hA]; linarith [show (2 : ℚ) ^ 128 = 2 ^ 8 * 2 ^ 120 by norm_num]
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have hA0 : 0 ≤ A := by linarith
  have hA3 : 1 ≤ A ^ 3 := one_le_pow₀ hA1
  have hP1 : 2 ^ 23 ≤ P := by nlinarith
  have hP0 : 0 ≤ P := by linarith
  have h240 : (2 : ℚ) ^ 240 = A ^ 2 := by rw [hA]; norm_num
  have hp12 : ((p : ℚ) ^ 12) = P * P := by rw [hP]; ring
  rw [hp12, h240]
  -- the main inequality: `109·n·A²·P + n ≤ P²`
  have s1 : 109 * (n : ℚ) * A ^ 2 * P ≤ 109 * (2 ^ 8 * A) * A ^ 2 * P := by
    have : 0 ≤ A ^ 2 * P := by positivity
    nlinarith
  have s2 : 109 * (2 ^ 8 * A) * A ^ 2 * P ≤ P * P / 2 := by
    have : 109 * 2 ^ 8 * A ^ 3 ≤ P / 2 := by nlinarith
    have e : 109 * (2 ^ 8 * A) * A ^ 2 * P = (109 * 2 ^ 8 * A ^ 3) * P := by ring
    rw [e]
    calc (109 * 2 ^ 8 * A ^ 3) * P ≤ (P / 2) * P := mul_le_mul_of_nonneg_right this hP0
      _ = P * P / 2 := by ring
  have s3 : (n : ℚ) ≤ P * P / 2 := by
    have : 2 ^ 8 * A ≤ 2 ^ 23 * A ^ 3 := by nlinarith
    nlinarith
  have h3 : 109 * (n : ℚ) * A ^ 2 * P + n ≤ P * P := by linarith
  have hden : (0 : ℚ) < P * P - n := by nlinarith
  rw [show (n : ℚ) * (109 * n * P / (P * P - n)) = 109 * n * n * P / (P * P - n) by ring]
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith

theorem coll_lt6 (p n : ℕ) (hp : 15 * 2 ^ 60 ≤ p) (hn : n ≤ 2 ^ 128) : n < p ^ 12 := by
  have h1 : (2 : ℕ) ^ 128 < (2 ^ 60) ^ 12 := by norm_num
  have h2 : (2 ^ 60) ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left (by omega) 12
  omega

/-- **Probability of a collision**: at most `n · 2^-240` for `n ≤ 2^128` queries. -/
theorem prob_coll_le {α : Type} (A : OracleComp St12 α) {n : ℕ} (hA : A.Bounded n)
    (hn : n ≤ 2 ^ 128) :
    probPerm (fun π => ¬ NoColl (A.trace π)) ≤ n / 2 ^ 240 :=
  (prob_coll_le_exact A hA (coll_lt6 _ n Verifier.Hash.card_fp_ge hn)).trans
    (coll_arith6 _ n Verifier.Hash.card_fp_ge hn)

/-! ## 2. Forward-first edges -/

/-- **Distinct forward-first edges have no common output half**, even up to offset. -/
theorem ff_unique {π : Equiv.Perm St12} {t : Hist 6} (ht : ∀ e ∈ t, π (inp e) = out e)
    (hnc : NoColl t) {x₁ x₂ : St12} (h₁ : FFirst t x₁) (h₂ : FFirst t x₂)
    (hx₁ : x₁ ∈ t.map inp) (hx₂ : x₂ ∈ t.map inp) {s₁ s₂ : Bool} {j : ℤ}
    (hj : j ∈ offsets 6) (he : half s₁ (π x₁) = half s₂ (π x₂) + off j) : x₁ = x₂ :=
  ff_unique' ht hnc hx₁ hx₂ h₁ h₂ hj he

/-! ## 3. Transcript reconstruction -/

/-- **Duplex timing.**  Without collision, every call `x` of a duplex chain whose calls are
all in the trace first occurs as a fresh forward query, after all earlier calls of the chain,
and the history at that point determines the blocks the chain absorbed. -/
theorem duplex_timing {π : Equiv.Perm St12} {t : Hist 6} (ht : ∀ e ∈ t, π (inp e) = out e)
    (hnc : NoColl t) {xs : List St12} {x : St12} {bs : List (List Fp)} (hc : DChain π xs x bs)
    (hin : ∀ y ∈ xs ++ [x], y ∈ t.map inp) :
    firstIdx t x < t.length ∧ t[firstIdx t x]? = some (.fwd x, π x) ∧
      Fresh (t.take (firstIdx t x)) (.fwd x) ∧
      (∀ y ∈ xs, firstIdx t y < firstIdx t x) ∧
      absorbedBlocks (t.take (firstIdx t x)) x = some bs :=
  duplex_timing' ht hnc hc hin

theorem duplex_absorbedOf {π : Equiv.Perm St12} {t : Hist 6} (ht : ∀ e ∈ t, π (inp e) = out e)
    (hnc : NoColl t) {xs : List St12} {x : St12} {bs : List (List Fp)} (hc : DChain π xs x bs)
    (hin : ∀ y ∈ xs ++ [x], y ∈ t.map inp) :
    absorbedOf (t.take (firstIdx t x)) x = some bs.flatten := by
  simp [absorbedOf, (duplex_timing ht hnc hc hin).2.2.2.2]

/-- Reconstruction only grows with the history. -/
theorem absorbedBlocks_mono {h h' : Hist 6} (hp : h <+: h') {x : St12} {bs : List (List Fp)}
    (hb : absorbedBlocks h x = some bs) : absorbedBlocks h' x = some bs :=
  absorbedBlocks_mono' hp hb

/-! ## 4. Merkle extraction -/

/-- **The calls of a Merkle path are forward-first**, and precede the duplex call absorbing
its root. -/
theorem mcalls_before {π : Equiv.Perm St12} {t : Hist 6} (ht : ∀ e ∈ t, π (inp e) = out e)
    (hnc : NoColl t) {G0 : List Fp} {ss : List (MStep 6)}
    (hin : ∀ y ∈ mcalls π G0 ss, y ∈ t.map inp) :
    (∀ y ∈ mcalls π G0 ss, FFirst t y) ∧
    ∀ x', AbsorbedIn π t (mroot π G0 ss) x' →
      ∀ y ∈ mcalls π G0 ss, firstIdx t y < firstIdx t x' :=
  ⟨(mroot_ff ht hnc hin).ff, fun _ hx' => mcalls_before' ht hnc hin hx'⟩

/-- **Merkle extraction, field level.**  A path whose calls all first occur before `m` is
extracted from `t.take m`. -/
theorem mroot_extract {π : Equiv.Perm St12} {t : Hist 6} (ht : ∀ e ∈ t, π (inp e) = out e)
    (hnc : NoColl t) {G0 : List Fp} {ss : List (MStep 6)}
    (hin : ∀ y ∈ mcalls π G0 ss, y ∈ t.map inp) {m : ℕ}
    (hm : ∀ y ∈ mcalls π G0 ss, firstIdx t y < m) :
    mextract (t.take m) G0.length (mroot π G0 ss) (ss.map fun s => (s.1, s.2.2.map List.length))
      = some (G0, ss.map fun s => s.2.2) :=
  mroot_extract' ht hnc hin hm

/-- **Merkle timing.**  If the verifier accepts an opening (`merkleVerify` returns `true`, all
its calls in the trace) against a root absorbed by the duplex call `x'`, the opened rows are
the ones extracted from the history before `x'` first occurs. -/
theorem merkleVerify_extract {π : Equiv.Perm St12} {t : Hist 6}
    (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t) {commit : Array Digest}
    {dims : List (ℕ × ℕ)} {index : ℕ} {rows : Array (Array FE)} {path : Array Digest}
    (hacc : (merkleVerify commit dims index rows path).eval (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (merkleVerify commit dims index rows path).log (liftPerm12 π),
      logEntry12 e ∈ t)
    {root : Digest} (hroot : commit[0]? = some root) {x' : St12}
    (hx' : AbsorbedIn π t (digestBlk root) x') :
    extractRows (t.take (firstIdx t x')) (digestBlk root) dims index =
      some (Verifier.Hash.rowsF rows) :=
  merkleVerify_extract' ht hnc hacc hlog hroot hx'

/-- **Merkle binding.**  Without collision, an accepted opening is the one extracted from the
whole trace; in particular two accepted openings at the same root, shape and index agree. -/
theorem merkleVerify_extract_all {π : Equiv.Perm St12} {t : Hist 6}
    (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t) {commit : Array Digest}
    {dims : List (ℕ × ℕ)} {index : ℕ} {rows : Array (Array FE)} {path : Array Digest}
    (hacc : (merkleVerify commit dims index rows path).eval (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (merkleVerify commit dims index rows path).log (liftPerm12 π),
      logEntry12 e ∈ t)
    {root : Digest} (hroot : commit[0]? = some root) :
    extractRows t (digestBlk root) dims index = some (Verifier.Hash.rowsF rows) :=
  merkleVerify_extract_all' ht hnc hacc hlog hroot

/-- **The verifier-computed preprocessed root** extracts to the honest rows, at the time it is
absorbed. -/
theorem merkleRoot_extract {π : Equiv.Perm St12} {t : Hist 6}
    (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t) {mats : List (Array (Array FE))}
    (hne : mats ≠ []) (hpow : ∀ m ∈ mats, isPow2 m.size = true)
    (hwid : ∀ m ∈ mats, ∀ r ∈ m, r.size = (m.getD 0 #[]).size)
    (hlog : ∀ e ∈ (merkleRoot mats).log (liftPerm12 π), logEntry12 e ∈ t)
    {index : ℕ} (hidx : index < (mats.map (·.size)).foldl max 0) {x' : St12}
    (hx' : AbsorbedIn π t (digestBlk ((merkleRoot mats).eval (liftPerm12 π))) x') :
    extractRows (t.take (firstIdx t x')) (digestBlk ((merkleRoot mats).eval (liftPerm12 π)))
      (Verifier.Hash.matDims mats) index = some (Verifier.Hash.honestRows mats index) :=
  merkleRoot_extract' ht hnc hne hpow hwid hlog hidx hx'

/-- Extraction only grows with the history. -/
theorem extractRows_mono {h h' : Hist 6} (hp : h <+: h') {root : Blk 6} {dims : List (ℕ × ℕ)}
    {index : ℕ} {r : List (List Fp)} (hr : extractRows h root dims index = some r) :
    extractRows h' root dims index = some r :=
  extractRows_mono' hp hr

/-! ## 5. The verifier's transcripts

The challenger's ghost semantics (`Hash/Challenger.lean`): `ChInv π c xs bs`,
`observe_spec`, `sample_spec`, `duplexing_spec`, `ChSpec π P` closed under `>>=`, `forIn`,
`forM`; `sharedTranscript_chain`, `batchTranscript_chain`. -/

/-- **Timing of a challenger program run from the initial state.**  Without collision, every
call `y` it makes (against `liftPerm12 π`, all its calls in the trace) is the last call of a
duplex chain `DChain π ys y bs`, first occurs as a fresh forward query, and the history at
that point determines `bs`. -/
theorem chSpec_timing {π : Equiv.Perm St12} {t : Hist 6} (ht : ∀ e ∈ t, π (inp e) = out e)
    (hnc : NoColl t) {α : Type} {P : Challenger.T α} (hP : ChSpec π P)
    (hlog : ∀ e ∈ (P.run Challenger.init).log (liftPerm12 π), logEntry12 e ∈ t) :
    ∀ y ∈ ((P.run Challenger.init).log (liftPerm12 π)).map (·.1.toSt),
      ∃ ys bs, DChain π ys y bs ∧ (∀ z ∈ ys, firstIdx t z < firstIdx t y) ∧
        t[firstIdx t y]? = some (.fwd y, π y) ∧ Fresh (t.take (firstIdx t y)) (.fwd y) ∧
        absorbedBlocks (t.take (firstIdx t y)) y = some bs := by
  intro y hy
  obtain ⟨-, -, hall⟩ := chSpec_init_chains hP
  obtain ⟨ys, bs, hc, hpre⟩ := hall y hy
  have hin : ∀ z ∈ ys ++ [y], z ∈ t.map inp := fun z hz =>
    mem_inputs_of_log hlog (hpre.subset hz)
  obtain ⟨-, h1, h2, h3, h4⟩ := duplex_timing ht hnc hc hin
  exact ⟨ys, bs, hc, h3, h1, h2, h4⟩

/-- **Timing of the cross-shard transcript** (domain tag, shard count, every shard's binding,
then `(α_L, β_L)`). -/
theorem sharedTranscript_timing {π : Equiv.Perm St12} {t : Hist 6}
    (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t) (shards : List Shard)
    (hlog : ∀ e ∈ ((sharedTranscript shards).run Challenger.init).log (liftPerm12 π),
      logEntry12 e ∈ t) :
    ∀ y ∈ (((sharedTranscript shards).run Challenger.init).log (liftPerm12 π)).map (·.1.toSt),
      ∃ ys bs, DChain π ys y bs ∧ (∀ z ∈ ys, firstIdx t z < firstIdx t y) ∧
        t[firstIdx t y]? = some (.fwd y, π y) ∧ Fresh (t.take (firstIdx t y)) (.fwd y) ∧
        absorbedBlocks (t.take (firstIdx t y)) y = some bs :=
  chSpec_timing ht hnc (sharedTranscript_chain shards) hlog

/-- **Timing of a batch transcript** (per shard: `shared = some (α_L, β_L)`; monolithic:
`none`). -/
theorem batchTranscript_timing {π : Equiv.Perm St12} {t : Hist 6}
    (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t) (sh : Shard)
    (shared : Option (EF3 × EF3))
    (hlog : ∀ e ∈ ((batchTranscript sh shared).run Challenger.init).log (liftPerm12 π),
      logEntry12 e ∈ t) :
    ∀ y ∈ (((batchTranscript sh shared).run Challenger.init).log (liftPerm12 π)).map
        (·.1.toSt),
      ∃ ys bs, DChain π ys y bs ∧ (∀ z ∈ ys, firstIdx t z < firstIdx t y) ∧
        t[firstIdx t y]? = some (.fwd y, π y) ∧ Fresh (t.take (firstIdx t y)) (.fwd y) ∧
        absorbedBlocks (t.take (firstIdx t y)) y = some bs :=
  chSpec_timing ht hnc (batchTranscript_chain sh shared) hlog

/-- `sharedChallenges` is the cross-shard transcript run from the initial challenger: same
calls. -/
theorem sharedChallenges_log (f : S12 → S12) (shards : List Shard) :
    (sharedChallenges shards).log f = ((sharedTranscript shards).run Challenger.init).log f := by
  unfold sharedChallenges
  rw [StateT.run'_eq, map_eq_pure_bind, Prog.log_bind]
  simp

/-- `sharedChallenges` returns the pair the cross-shard transcript samples. -/
theorem sharedChallenges_eval (f : S12 → S12) (shards : List Shard) :
    (sharedChallenges shards).eval f =
      (((sharedTranscript shards).run Challenger.init).eval f).1 := by
  unfold sharedChallenges
  rw [StateT.run'_eq, map_eq_pure_bind, Prog.eval_bind]
  rfl

end Verifier.V4.Hash

#print axioms Verifier.V4.Hash.card_collBad_le
#print axioms Verifier.V4.Hash.prob_coll_le
#print axioms Verifier.V4.Hash.duplex_timing
#print axioms Verifier.V4.Hash.merkleVerify_extract
#print axioms Verifier.V4.Hash.merkleVerify_extract_all
#print axioms Verifier.V4.Hash.merkleRoot_extract
#print axioms Verifier.V4.Hash.chSpec_timing
#print axioms Verifier.V4.Hash.sharedTranscript_timing
#print axioms Verifier.V4.Hash.batchTranscript_timing
#print axioms Verifier.V4.Hash.sharedChallenges_log
#print axioms Verifier.V4.Hash.sharedChallenges_eval
#print axioms Verifier.V4.Hash.observeDigest_absorbedIn
#print axioms Verifier.V4.Hash.chCall_sampleEF
