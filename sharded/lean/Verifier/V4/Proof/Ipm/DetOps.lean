import Verifier.V4.Proof.Ipm.DetBatch

/-!
# Det step: the openings at a call of the PCS check are the shard's (`batch_ops`)

At any call `c` of shard `k`'s chain after `ζ` whose absorbed
list starts with `X.encF k` (FRI's `α` call, the `β_r` calls, the proof-of-work call), the
openings `batchData` reads off `(X.hist c.x, c.bs)` — the claims of the absorbed shape at the
`ζ` read from the history (`skelClaims w db (chalWord (outAt h bs (lenZeta k)))`), with the
absorbed claimed values and the committed rows extracted at the roots' creation — are the PCS
openings of the shard's claims, `openingsOf (X.OC k) (X.C k)`; the opened heights agree.

Ingredients: `outAt_chain` (the `ζ` read from the history is the shard's, as an element of `K3`:
`(chalWord y).toK3 = chalOf y`, `chalOf_eq`, `D.zeta_eq` — only `z.toK3` enters `termsK`);
`openingsOf_eq`, `termsK_eq_map`, `efAt_encClaims`, `length_encClaims` (`ClaimVals.lean`);
`termList_proj`, `claimsShape_skel`, `termsK_shape`, `heightsOf_shape`, `maxHeight_shape`
(`Claims.lean`) — `claimsShape` contains the points as `EF3` words, so the term
projections are compared with `z.toK3` (a `K3`-version of `termList_proj`/`termsK_shape`);
`heightsOf`/`maxHeight` depend on the log-sizes only.  Committed rows: `batch_input`
(`DetBatch.lean`) for `a < 4` with `hR` moved to `c` by `Ctx.rootIdx_mono`; `opsK` reads
`C.input t.a` only for terms (`a < 4`; the default term has `a = 0`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Verifier.Fri

/-! ## The claims read in `K3` -/

/-- A matrix claim's log-size and, per point, the point read in `K3` and the number of values. -/
noncomputable def matShapeK (m : MatClaim) : ℕ × List (K3 × ℕ) :=
  (m.logSize, m.points.map fun p => (p.1.toK3, p.2.size))

/-- The shape of a list of claims with its points read in `K3`. -/
noncomputable def claimsK (rounds : List RoundClaim) : List (List (ℕ × List (K3 × ℕ))) :=
  rounds.map fun r => r.mats.map matShapeK

/-- The projection of a term the openings read besides its value, its point read in `K3`. -/
noncomputable def termProjK (t : Term) : ℕ × ℕ × ℕ × ℕ × K3 := (t.a, t.b, t.c, t.lh, t.z.toK3)

/-- The term projections of a `K3` shape. -/
def termsOfShapeK (S : List (List (ℕ × List (K3 × ℕ)))) : List (ℕ × ℕ × ℕ × ℕ × K3) :=
  (List.range S.length).flatMap fun a => (List.range (S.getD a []).length).flatMap fun b =>
    ((S.getD a []).getD b (0, [])).2.flatMap fun p =>
      (List.range p.2).map fun c => (a, b, c, ((S.getD a []).getD b (0, [])).1 + logBlowup, p.1)

theorem matTerms_projK (a b : ℕ) (m : MatClaim) :
    (matTerms a b m).map termProjK = (matShapeK m).2.flatMap fun p =>
      (List.range p.2).map fun c => (a, b, c, (matShapeK m).1 + logBlowup, p.1) := by
  unfold matTerms matShapeK
  simp only [List.map_flatMap, List.flatMap_map, List.map_map]
  rfl

theorem claimsK_getD (rounds : List RoundClaim) (a : ℕ) :
    (claimsK rounds).getD a [] = (rounds.getD a default).mats.map matShapeK := by
  unfold claimsK
  rw [show ([] : List (ℕ × List (K3 × ℕ))) = (default : RoundClaim).mats.map matShapeK from rfl,
    getD_map' (fun r : RoundClaim => r.mats.map matShapeK)]

theorem matShapeK_getD (mats : List MatClaim) (b : ℕ) :
    (mats.map matShapeK).getD b (0, []) = matShapeK (mats.getD b default) := by
  rw [show ((0, []) : ℕ × List (K3 × ℕ)) = matShapeK default from rfl, getD_map']

theorem termList_projK (rounds : List RoundClaim) :
    (termList rounds).map termProjK = termsOfShapeK (claimsK rounds) := by
  unfold termList termsOfShapeK roundTerms
  simp only [List.map_flatMap]
  rw [show (claimsK rounds).length = rounds.length by simp [claimsK]]
  refine List.flatMap_congr fun a ha => ?_
  rw [claimsK_getD, List.length_map]
  refine List.flatMap_congr fun b hb => ?_
  rw [matShapeK_getD, matTerms_projK]

theorem termsK_projK {ts1 ts2 : List Term} (h : ts1.map termProjK = ts2.map termProjK)
    (vals : List Fp) : termsK ts1 vals = termsK ts2 vals := by
  unfold termsK
  apply List.ext_getElem
  · simpa using congrArg List.length h
  · intro i h1 h2
    simp only [List.length_map, List.length_zipIdx] at h1 h2
    have hi := congrArg (fun l => l[i]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.map_some, Option.some.injEq, termProjK, Prod.mk.injEq] at hi
    obtain ⟨ha, hb, hc, hlh, hz⟩ := hi
    simp [List.getElem_zipIdx, ha, hb, hc, hlh, hz]

theorem claimsK_of_shape {OC1 OC2 : List RoundClaim} (h : claimsShape OC1 = claimsShape OC2) :
    claimsK OC1 = claimsK OC2 := by
  have e : ∀ OC : List RoundClaim, claimsK OC = (claimsShape OC).map
      (·.map fun m => (m.1, m.2.map fun p => (p.1.toK3, p.2))) := by
    intro OC
    simp [claimsK, claimsShape, matShapeK, matShape, List.map_map, Function.comp_def]
  rw [e, e, h]

/-- The claims at two words of the same `K3` point have the same `K3` shape. -/
theorem claimsK_openingClaims (sh : Shard) {z1 z2 : EF3} (hz : z1.toK3 = z2.toK3) :
    claimsK (openingClaims sh z1) = claimsK (openingClaims sh z2) := by
  simp [claimsK, openingClaims, matShapeK, nextPoint, EF3.toK3_smul, hz, List.map_flatMap,
    Function.comp_def]

theorem heightsOf_K {OC1 OC2 : List RoundClaim} (h : claimsK OC1 = claimsK OC2) :
    heightsOf OC1 = heightsOf OC2 := by
  have e : ∀ OC : List RoundClaim, heightsOf OC =
      ((claimsK OC).flatMap fun ms => ms.map fun m => m.1 + logBlowup).toFinset := by
    intro OC
    unfold heightsOf claimsK matShapeK
    simp [List.flatMap_map, List.map_flatMap]
    rfl
  rw [e, e, h]

theorem maxHeight_K {OC1 OC2 : List RoundClaim} (h : claimsK OC1 = claimsK OC2) :
    maxHeight OC1 = maxHeight OC2 := by
  have e : ∀ OC : List RoundClaim, maxHeight OC =
      ((claimsK OC).flatMap fun ms => ms.map fun m => m.1 + logBlowup).foldl max 0 := by
    intro OC
    unfold maxHeight claimsK matShapeK
    simp [List.flatMap_map]
    rfl
  rw [e, e, h]

/-- `opsK` reads the committed rows of its terms' commitments only (and of `0`). -/
theorem opsK_congr {ts : List TermK} {C1 C2 : Committed}
    (h : ∀ t ∈ ts, C1.input t.a = C2.input t.a) (h0 : C1.input 0 = C2.input 0) :
    opsK ts C1 = opsK ts C2 := by
  unfold opsK
  congr 1
  funext hh k
  have e : C1.input ((ts.filter (·.lh == hh)).getD k default).a =
      C2.input ((ts.filter (·.lh == hh)).getD k default).a := by
    rw [List.getD_eq_getElem?_getD]
    cases hx : (ts.filter (·.lh == hh))[k]? with
    | none => exact h0
    | some t => exact h t (List.mem_of_mem_filter (List.mem_of_getElem? hx))
  rw [e]

/-- The challenger's word read off a fresh output denotes `chalOf`. -/
theorem chalWord_toK3 (y : St12) : (chalWord y).toK3 = chalOf y := by
  unfold chalWord chalOf
  rw [EF3.toK3_mk_eq_ofCoeffs3]
  simp only [FE.toF_ofF]

/-- **The openings at a call after the claimed values are the shard's.** -/
theorem batch_ops (X : Ctx) {k : ℕ} (hk : k < X.n) (D : ShardCalls X k) (hR : RootsBefore X k D)
    {A : List Fp} (c : Call X.π X.t A) (hA : X.encF k <+: A) (hafter : D.zeta.Before c) :
    (batchData (X.hist c.x) c.bs).ops ((batchData (X.hist c.x) c.bs).C (X.hist c.x)) =
        openingsOf (X.OC k) (X.C k) ∧
      heightsOf (batchData (X.hist c.x) c.bs).OC = heightsOf (X.OC k) ∧
      maxHeight (batchData (X.hist c.x) c.bs).OC = maxHeight (X.OC k) := by
  have hS := X.shape hk
  have hco := X.commits hk
  have S := shapeSizes_of hS
  have F := shapeFacts_of hS
  obtain ⟨rest, hrest⟩ := hA
  have hflat : c.bs.flatten = X.encF k ++ rest := by rw [c.flat, hrest]
  have hFp : X.encF k <+: c.bs.flatten := ⟨rest, hflat.symm⟩
  have hZp : X.encZ k <+: c.bs.flatten := (List.prefix_append _ _).trans hFp
  have hAp : X.encA k <+: c.bs.flatten := (List.prefix_append _ _).trans hZp
  obtain ⟨hw, hkk, hSS, -⟩ := batch_fields X hk (X.hist c.x) hAp
  have hkk' : bK c.bs.flatten 0 = (X.sh k).spec.airs.length := hkk
  have hw' : bW c.bs.flatten 0 = (X.sh k).spec.withInput := hw
  -- the length absorbed at `ζ`
  have hlenZ : (X.encZ k).length = lenZeta (X.sh k).spec.airs.length := by
    have hlen := len_encPreAlpha (X.sh k) X.R.shared (main_size hco) (perm_size hco) F.term_size
      (terms_some hS)
    unfold Ctx.encZ Ctx.encA
    rw [List.length_append, hlen, encCommit_one (quot_size hco)]
    simp [Digest.toList, lenZeta]
  -- the `ζ` read from the history is the shard's, in `K3`
  have hzeta : (batchData (X.hist c.x) c.bs).zeta.toK3 = (X.ch k).zeta.toK3 := by
    have ho := outAt_chain X.ht X.hnc c.chain c.inT D.zeta.chain hafter D.zeta.last
    rw [D.zeta.flat, hlenZ] at ho
    show (chalWord (outAt (X.hist c.x) c.bs (lenZeta (bK c.bs.flatten 0)))).toK3 = _
    rw [hkk', show X.hist c.x = X.t.take (firstIdx X.t c.x) from rfl, ho, chalWord_toK3,
      chalOf_eq, D.zeta_eq]
  -- the claims, read in `K3`
  have hOC : (batchData (X.hist c.x) c.bs).OC = skelClaims (X.sh k).spec.withInput
      (fun i => (X.sh k).proof.degreeBits[i]!) (batchData (X.hist c.x) c.bs).zeta := by
    show skelClaims (bW c.bs.flatten 0) (bDb c.bs.flatten 0) _ = _
    rw [hw', show bDb c.bs.flatten 0 = fun i => (X.sh k).proof.degreeBits[i]! from
      congrArg ShardShape.db hSS]
    rfl
  have hK : claimsK (batchData (X.hist c.x) c.bs).OC = claimsK (X.OC k) := by
    rw [hOC, skelClaims, claimsK_openingClaims _ hzeta, ← skelClaims]
    exact claimsK_of_shape (claimsShape_skel S _)
  -- the absorbed values are the claimed values
  have hvals : (batchData (X.hist c.x) c.bs).vals = encClaims (X.OC k) := by
    show (c.bs.flatten.drop (lenZeta (bK c.bs.flatten 0))).take (cObs (bW c.bs.flatten 0)) = _
    rw [hkk', hw', hflat, ← hlenZ]
    unfold Ctx.encF
    rw [List.append_assoc, List.drop_left, ← length_encClaims S (X.ch k).zeta]
    exact List.take_left
  have hterms : termsK (termList (batchData (X.hist c.x) c.bs).OC)
      (batchData (X.hist c.x) c.bs).vals = (termList (X.OC k)).map toK := by
    rw [termsK_projK (ts2 := termList (X.OC k)) (by rw [termList_projK, termList_projK, hK]),
      hvals]
    apply termsK_eq_map
    intro i hi
    have := efAt_encClaims (X.OC k) [] i hi
    rwa [List.append_nil] at this
  -- the committed rows of the input commitments
  have hin : ∀ a < 4, ((batchData (X.hist c.x) c.bs).C (X.hist c.x)).input a =
      (X.C k).input a := by
    intro a ha
    refine batch_input X hk (X.hist_prefix c.x) hAp ha (fun _ => hZp) ?_
    have hz := X.before_lt hafter
    by_cases h1 : a = 1
    · subst h1; exact X.rootIdx_mono hz.le hR.quot
    · exact X.rootIdx_mono ((X.before_lt D.zeta_after).trans hz).le (hR.input a ha h1)
  refine ⟨?_, heightsOf_K hK, maxHeight_K hK⟩
  rw [BatchData.ops, hterms, openingsOf_eq]
  refine opsK_congr (fun t ht => ?_) (hin 0 (by norm_num))
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  have hl : (X.OC k).length = 4 := rfl
  exact hin _ (hl ▸ (mem_termList hu).1)

end Verifier.V4.Ipm
