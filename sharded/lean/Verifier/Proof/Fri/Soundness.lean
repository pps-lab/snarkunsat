import Verifier.Proof.Fri.Bad
import Verifier.Proof.Fri.Index

/-!
# FRI soundness for Plonky3's FRI, unique-decoding regime

**Read me first: this file is the interface of `Verifier/Proof/Fri/`.**

The FRI of `Exec/Fri.lean` (`pcsVerify`: `log_blowup = 1`, `log_final_poly_len = 0`,
`max_log_arity = 3`, prover-chosen arities absorbed at the end, mixed heights rolled in as
`folded + β_r^{2^{la_r}} · ro_h`, one `α` per check with each height's powers starting at `1`)
is analysed mathematically, over any field `K` (instantiate with the challenge field
`Verifier.K`; the domains are subgroups of the base field `Fp ⊆ K`).

## The objects (`Pcs`), all fixed (the composition handles adaptivity round by round)

| field | meaning | from the verifier |
|---|---|---|
| `run.L` | `logMax` | `Σ logArities + logBlowup` |
| `run.R` | number of folding rounds | `commitPhaseCommits.size` |
| `run.la r` | log-arity of round `r` | `logArities[r]` |
| `run.g r` | the function commitment `r` holds, on `H_{height r}` (unshifted): `g r y` is the value at row `idx >>> la`, column `idx % 2^la` of the extracted matrix, where `y = ω_{height r}^{reverseBits idx (height r)}` | Merkle extraction |
| `run.beta r` | folding challenge `β_r` | `betas[r]` |
| `run.final` | the final constant | `finalPoly[0]` |
| `run.input h` | the reduced opening of height `h`, unshifted (`y ↦ ro_h(7·y)`) | `openInput` |
| `op.m h`, `op.col h k`, `op.z h k`, `op.v h k` | the `k`-th (column, point) term of height `h` in `openInput` order: committed column (at the actual point), opening point, claimed value | `RoundClaim`s + extraction |
| `shift` | the coset shift `7` | `GEN` |
| `H` | the opened log-heights | `mat.logSize + logBlowup` |
| `alpha` | the batching challenge | `alpha` |

The run's layers (`Run.layer`): `layer 0 = input L`, `layer (r+1) = fold_{β_r}(g r) +
β_r^{2^{la r}}·input (height (r+1))`, where `fold` interpolates on the fiber of the folded
point (`foldRow`'s `xs`, which carry no shift) and evaluates at `β_r`.

A query index `i < 2^L` has top point `ptTop ω L i = ω_L^{reverseBits i L}`; its point at round
`r` is `ptTop ω L i ^ 2^{e r}` `= ω_{height r}^{reverseBits (i >>> e r) (height r)}`
(`ptTop_pow`), and the actual queried point of height `h` is `shift · ptTop ω L i ^ 2^{L−h}`
(`queryPoint logMax h i`).  `Pcs.QueryPass x` is everything the verifier checks for the query
with top point `x`: every opened height is one the folding reaches (else `verifyQuery`'s
`rest` is left nonempty), no opening point is the queried point (`openInput`'s `d.isZero`),
each committed value is the value folded so far, and the last folded value is the final
constant.  The composition must show: `openInput`/`verifyQuery` accept index `i` (with
extracted Merkle data) ⟹ `QueryPass (ptTop ω L i)`.  `V4/Proof/Fri/Bridge.lean` matches
these objects with the verified descriptions of `Proof/Numeric/Fri.lean`: `queryPoint_eq_ptTop`
(`queryPoint` is `7 · ptTop omegaK L i ^ 2^{L−h}`: coset point, shift `7`) and
`foldRow_toK_eq_fold` (`foldRow` on a row holding `g` at `foldPoint idx lh la i` — subgroup
points, no shift — is `fold g (lh+la) la β` at `ω_lh^{rev(idx, lh)}`).

## The bad sets

* `Openings.alphaBadSet` (batching `α`): `≤ Σ_h 2·m_h·2^h` (`card_alphaBadSet_le`), within
  `(friRoundNumerators db)[0]` (`alphaBadSet_budget`).
* `betaBadSet gOf input L` (each `β_r`, a union over all shapes `n ≤ L`, `la ∈ {1,2,3}`):
  `≤ 12·2^L` (`card_betaBadSet_le`), within `(friRoundNumerators db)[1]` when
  `L ≤ dmax + 1` (`betaBadSet_budget`); outside it, the round is good
  (`betaGood_of_not_mem`).

The bad sets are *structural* (`Fri/Curve.lean`): a good challenge puts the whole agreement
set of the folded word inside a joint agreement set of its components.  They therefore do not
depend on the query weights, and the query bound is the sharp `3/4`.  Their size comes from
`RS.correlated_agreement_weighted` (with `μ ≡ 1`).

## The theorems

* `Pcs.query_bound`: good challenges and some opened height's quotient family not jointly
  close ⟹ at most `3/4` of the `2^L` query indices pass.
* `Pcs.sound`: good challenges ⟹ either at most `3/4` of the indices pass, or for every opened
  height `h` there is a set `T ⊆ H_h` of more than `3/4·2^h` points and, for every term `k`, a
  polynomial `G k` of degree `≤ 2^h/2` with `G k (z) = v` agreeing with the column on
  `shift·T`; terms of the same column have the same `G`.  Base-field columns: `deep_descend`
  (`G` has coefficients in `Fp`).

RS results used (`Proof/RS/Basic.lean`): `correlated_agreement_weighted` (with `μ ≡ 1`),
`deep_quotient`, `descend`.
-/

namespace Verifier.Fri

open Polynomial Finset Verifier.RS

variable {K : Type*} [Field K] [DecidableEq K]

/-- One PCS check, everything fixed: the commit phase, the opening claims, the coset shift,
the opened heights, and the batching challenge. -/
structure Pcs (K : Type*) where
  /-- The commit phase. -/
  run : Run K
  /-- The opening claims, by height. -/
  op : Openings K
  /-- The coset shift of the LDE domains (`7`). -/
  shift : K
  /-- The opened log-heights. -/
  H : Finset ℕ
  /-- The batching challenge. -/
  alpha : K

namespace Pcs

variable (c : Pcs K)

/-- The run's inputs are the batched reduced openings; the heights end at `1`. -/
def Consistent : Prop :=
  c.run.Valid ∧ c.shift ≠ 0 ∧ ∀ h ∈ c.H, c.run.input h = c.op.batched c.shift c.alpha h

/-- No challenge is bad: `α` is outside its bad set and every `β_r` is good for its round. -/
def Good [Fintype K] : Prop :=
  c.alpha ∉ c.op.alphaBadSet c.shift c.H ∧ ∀ r < c.run.R, c.run.BetaGood r

/-- Every check of the query with top point `x` passes. -/
def QueryPass (x : K) : Prop :=
  (∀ h ∈ c.H, ∃ r ≤ c.run.R, c.run.height r = h) ∧
  (∀ h ∈ c.H, ∀ k < c.op.m h, c.op.z h k ≠ c.shift * x ^ 2 ^ (c.run.L - h)) ∧
  c.run.Pass x

open Classical in
/-- The passing query indices. -/
noncomputable def passIdx (ω : ℕ → K) : Finset ℕ :=
  (range (2 ^ c.run.L)).filter fun i => c.QueryPass (ptTop ω c.run.L i)

variable {c}

/-- **The core.**  Good challenges and more than `3/4` of `H_L` passing ⟹ every opened height's
quotient family agrees with codewords on the image `T` of the passing points (more than `3/4`
of `H_h`), and no opening point lies in `shift·T`. -/
theorem close_of_pass [Fintype K] (hc : c.Consistent) (hg : c.Good) {P : Finset K}
    (hP : P ⊆ dom c.run.L) (hpass : ∀ x ∈ P, c.QueryPass x)
    (hbig : 3 * 2 ^ c.run.L < 4 * P.card) {h : ℕ} (hh : h ∈ c.H) :
    let T := P.image fun x => x ^ 2 ^ (c.run.L - h)
    T ⊆ dom h ∧ 3 * 2 ^ h < 4 * T.card ∧ c.op.FamClose c.shift h T ∧
      ∀ y ∈ T, ∀ k < c.op.m h, c.op.z h k ≠ c.shift * y := by
  intro T
  obtain ⟨hv, -, hin⟩ := hc
  obtain ⟨hα, hβ⟩ := hg
  have hne : P.Nonempty := by
    rw [← card_pos]; have : 0 < 2 ^ c.run.L := by positivity
    omega
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨r, hr, rfl⟩ := (hpass x0 hx0).1 _ hh
  have heT : c.run.img P r = T := by
    have := (c.run.e_add_height hv hr).1
    simp only [T, Run.img, show c.run.L - c.run.height r = c.run.e r by omega]
  obtain ⟨hTD, hTc, Q, hQ, hQa⟩ :=
    Run.input_agrees hv hβ hP (fun x hx => (hpass x hx).2.2) hbig hr
  rw [heT] at hTD hTc hQa
  refine ⟨hTD, hTc, ?_, ?_⟩
  · refine c.op.famClose_of_alpha (fun hb => hα (mem_biUnion.2 ⟨_, hh, hb⟩)) hTD hTc hQ ?_
    intro y hy; rw [← hin _ hh]; exact hQa y hy
  · intro y hy k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact (hpass x hx).2.1 _ hh k hk

/-- The passing indices, as top points. -/
theorem card_passIdx (ω : ℕ → K) (hprim : IsPrimitiveRoot (ω c.run.L) (2 ^ c.run.L)) :
    let P := (c.passIdx ω).image (ptTop ω c.run.L)
    P.card = (c.passIdx ω).card ∧ P ⊆ dom c.run.L ∧ ∀ x ∈ P, c.QueryPass x := by
  classical
  intro P
  obtain ⟨h1, h2⟩ := card_image_ptTop ω hprim (c.passIdx ω) (filter_subset _ _)
  refine ⟨by convert h1, by convert h2, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  convert (mem_filter.1 hi).2

/-- **The query bound.**  If no challenge is bad and some opened height's
quotient family is not jointly close, at most `3/4` of the `2^L` query indices pass. -/
theorem query_bound [Fintype K] (hc : c.Consistent) (hg : c.Good) (ω : ℕ → K)
    (hprim : IsPrimitiveRoot (ω c.run.L) (2 ^ c.run.L)) {h : ℕ} (hh : h ∈ c.H)
    (hfar : ¬ c.op.JointlyClose c.shift h) :
    4 * (c.passIdx ω).card ≤ 3 * 2 ^ c.run.L := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hcard, hPD, hPpass⟩ := card_passIdx ω hprim (c := c)
  rw [← hcard] at hlt
  obtain ⟨hTD, hTc, hF, -⟩ := close_of_pass hc hg hPD hPpass hlt hh
  exact hfar ⟨_, hTD, hTc, hF⟩

/-- **The openings.**  Good challenges and more than `3/4` of `H_L` passing ⟹
for every opened height `h` there are a set `T ⊆ H_h` of more than `3/4·2^h` points avoiding
the opening points and, for each term `k`, a polynomial `G k` of degree `≤ 2^h/2` with
`G k (z) = v`, agreeing with the column on `shift·T`; terms of the same column have the same
polynomial. -/
theorem opens_of_pass [Fintype K] (hc : c.Consistent) (hg : c.Good) {P : Finset K}
    (hP : P ⊆ dom c.run.L) (hpass : ∀ x ∈ P, c.QueryPass x)
    (hbig : 3 * 2 ^ c.run.L < 4 * P.card) {h : ℕ} (hh : h ∈ c.H) :
    ∃ T ⊆ (dom h : Finset K), 3 * 2 ^ h < 4 * T.card ∧
      (∀ y ∈ T, ∀ k < c.op.m h, c.op.z h k ≠ c.shift * y) ∧
      ∃ G : ℕ → K[X], (∀ k < c.op.m h, (G k).degree ≤ (2 ^ h / 2 : ℕ) ∧
        (G k).eval (c.op.z h k) = c.op.v h k ∧
        ∀ y ∈ T, c.op.col h k (c.shift * y) = (G k).eval (c.shift * y)) ∧
      ∀ k₁ < c.op.m h, ∀ k₂ < c.op.m h, c.op.col h k₁ = c.op.col h k₂ → G k₁ = G k₂ := by
  obtain ⟨hTD, hTc, hF, havoid⟩ := close_of_pass hc hg hP hpass hbig hh
  set T := P.image fun x => x ^ 2 ^ (c.run.L - h)
  have hs := hc.2.1
  have hG : ∀ k, ∃ G : K[X], k < c.op.m h → (G.degree ≤ (2 ^ h / 2 : ℕ) ∧
      G.eval (c.op.z h k) = c.op.v h k ∧
      ∀ y ∈ T, c.op.col h k (c.shift * y) = G.eval (c.shift * y)) := by
    intro k
    by_cases hk : k < c.op.m h
    · obtain ⟨Q, hQ, hq⟩ := hF k hk
      obtain ⟨G, hG⟩ := c.op.deep_open hs (fun y hy => havoid y hy k hk) hQ hq
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h' => absurd h' hk⟩
  choose G hG using hG
  refine ⟨T, hTD, hTc, havoid, G, hG, fun k₁ hk₁ k₂ hk₂ hcol => ?_⟩
  have hT : 2 ^ h / 2 < T.card := by omega
  refine Openings.deep_unique hs hT (hG k₁ hk₁).1 (hG k₂ hk₂).1 (hG k₁ hk₁).2.2 ?_
  rw [hcol]; exact (hG k₂ hk₂).2.2

/-- **FRI soundness, both outcomes.**  With good challenges, either at most `3/4` of the query
indices pass, or every opened column is, on more than `3/4` of its domain, the evaluation of
a polynomial of degree `≤ 2^h/2` taking the claimed value at the opening point. -/
theorem sound [Fintype K] (hc : c.Consistent) (hg : c.Good) (ω : ℕ → K)
    (hprim : IsPrimitiveRoot (ω c.run.L) (2 ^ c.run.L)) :
    4 * (c.passIdx ω).card ≤ 3 * 2 ^ c.run.L ∨
      ∀ h ∈ c.H, ∃ T ⊆ (dom h : Finset K), 3 * 2 ^ h < 4 * T.card ∧
        (∀ y ∈ T, ∀ k < c.op.m h, c.op.z h k ≠ c.shift * y) ∧
        ∃ G : ℕ → K[X], (∀ k < c.op.m h, (G k).degree ≤ (2 ^ h / 2 : ℕ) ∧
          (G k).eval (c.op.z h k) = c.op.v h k ∧
          ∀ y ∈ T, c.op.col h k (c.shift * y) = (G k).eval (c.shift * y)) ∧
        ∀ k₁ < c.op.m h, ∀ k₂ < c.op.m h, c.op.col h k₁ = c.op.col h k₂ → G k₁ = G k₂ := by
  by_cases hlt : 4 * (c.passIdx ω).card ≤ 3 * 2 ^ c.run.L
  · exact Or.inl hlt
  push Not at hlt
  obtain ⟨hcard, hPD, hPpass⟩ := card_passIdx ω hprim (c := c)
  rw [← hcard] at hlt
  exact Or.inr fun h hh => opens_of_pass hc hg hPD hPpass hlt hh

end Pcs

end Verifier.Fri
