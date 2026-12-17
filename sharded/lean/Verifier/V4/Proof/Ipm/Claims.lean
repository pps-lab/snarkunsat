import Verifier.V4.Proof.Ipm.DecodeBatch

/-!
# The shape of the claims

The PCS objects depend on the claims only through their shape (`claimsShape`: per matrix, the
log-size and per point the point and the number of values) and the claimed values.  A shard
passing `shapeOK` has the shape of its skeleton (`claimsShape_skel`), so the absorbed-shape
claims the bad sets use (`skelClaims`) give the same term structure (`termList_proj`,
`termsK_shape`), committed rows (`inputAt_shape`) and heights (`heightsOf_shape`,
`maxHeight_shape`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.V4.Pcs

/-! ## The shape of the claims -/

/-- The shape of a matrix claim: its log-size and, per opening point, the point and the number
of values. -/
def matShape (m : MatClaim) : ℕ × List (EF3 × ℕ) := (m.logSize, m.points.map fun p => (p.1, p.2.size))

/-- The shape of a list of claims. -/
def claimsShape (rounds : List RoundClaim) : List (List (ℕ × List (EF3 × ℕ))) :=
  rounds.map fun r => r.mats.map matShape

/-- The projection of a term the PCS reads besides its value. -/
def termProj (t : Term) : ℕ × ℕ × ℕ × ℕ × EF3 := (t.a, t.b, t.c, t.lh, t.z)

/-- The term projections of a shape. -/
def termsOfShape (S : List (List (ℕ × List (EF3 × ℕ)))) : List (ℕ × ℕ × ℕ × ℕ × EF3) :=
  (List.range S.length).flatMap fun a => (List.range (S.getD a []).length).flatMap fun b =>
    ((S.getD a []).getD b (0, [])).2.flatMap fun p =>
      (List.range p.2).map fun c => (a, b, c, ((S.getD a []).getD b (0, [])).1 + logBlowup, p.1)

theorem matTerms_proj (a b : ℕ) (m : MatClaim) :
    (matTerms a b m).map termProj = (matShape m).2.flatMap fun p =>
      (List.range p.2).map fun c => (a, b, c, (matShape m).1 + logBlowup, p.1) := by
  unfold matTerms matShape
  simp only [List.map_flatMap, List.flatMap_map, List.map_map]
  rfl

theorem getD_map' {α β : Type} (f : α → β) (l : List α) (n : ℕ) (d : α) :
    (l.map f).getD n (f d) = f (l.getD n d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

theorem shape_getD (rounds : List RoundClaim) (a : ℕ) :
    (claimsShape rounds).getD a [] = (rounds.getD a default).mats.map matShape := by
  unfold claimsShape
  rw [show ([] : List (ℕ × List (EF3 × ℕ))) = (default : RoundClaim).mats.map matShape from rfl,
    getD_map' (fun r : RoundClaim => r.mats.map matShape)]

theorem matShape_getD (mats : List MatClaim) (b : ℕ) :
    (mats.map matShape).getD b (0, []) = matShape (mats.getD b default) := by
  rw [show ((0, []) : ℕ × List (EF3 × ℕ)) = matShape default from rfl, getD_map']

theorem termList_proj (rounds : List RoundClaim) :
    (termList rounds).map termProj = termsOfShape (claimsShape rounds) := by
  unfold termList termsOfShape roundTerms
  simp only [List.map_flatMap]
  rw [show (claimsShape rounds).length = rounds.length by simp [claimsShape]]
  refine List.flatMap_congr fun a ha => ?_
  rw [shape_getD, List.length_map]
  refine List.flatMap_congr fun b hb => ?_
  rw [matShape_getD, matTerms_proj]

/-- The shape of a shard's claims, from its kind and log-heights. -/
def shapeOf (w : Bool) (db : ℕ → ℕ) (zeta : EF3) : List (List (ℕ × List (EF3 × ℕ))) :=
  let airs := shardAirs w
  let k := airs.length
  [(List.range k).map fun i => (db i, [(zeta, (airs.getD i default).mainWidth),
      (nextPoint (db i) zeta, (airs.getD i default).mainWidth)]),
   (List.range k).flatMap fun i =>
      List.replicate (numChunks (airs.getD i default)) (db i, [(zeta, 3)]),
   ((List.range k).filter fun i => (airs.getD i default).preWidth != 0).map fun i =>
      (db i, [(zeta, (airs.getD i default).preWidth),
        (nextPoint (db i) zeta, (airs.getD i default).preWidth)]),
   (List.range k).map fun i => (db i, [(zeta, permWidth (airs.getD i default)),
      (nextPoint (db i) zeta, permWidth (airs.getD i default))])]

theorem claimsShape_eq {sh : Shard} (S : ShapeSizes sh.spec sh.proof) (zeta : EF3) :
    claimsShape (openingClaims sh zeta) =
      shapeOf sh.spec.withInput (fun i => sh.proof.degreeBits[i]!) zeta := by
  unfold claimsShape openingClaims shapeOf
  simp only [List.map_cons, List.map_nil, List.map_map]
  refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_,
    List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩⟩
  · refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    simp only [Function.comp, matShape, List.map_cons, List.map_nil, S.local_ i hi', S.next i hi']
    rfl
  · simp only [List.map_flatMap]
    refine List.flatMap_congr fun i hi => ?_
    have hi' := List.mem_range.1 hi
    have hc : (sh.proof.instances[i]!).base.quotientChunks.size =
        numChunks ((shardAirs sh.spec.withInput).getD i default) := S.chunks i hi'
    rw [← hc]
    apply List.eq_replicate_iff.2
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hm
    simp only [matShape, List.map_cons, List.map_nil, S.chunk3 i hi' ch (by simpa using hch)]
  · refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 (List.mem_filter.1 hi).1
    simp only [Function.comp, matShape, List.map_cons, List.map_nil, S.preL i hi', S.preN i hi']
    rfl
  · refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    simp only [Function.comp, matShape, List.map_cons, List.map_nil, S.permL i hi', S.permN i hi']
    rfl

theorem skel_inst (w : Bool) (db : ℕ → ℕ) {i : ℕ} (hi : i < (shardAirs w).length) :
    (skelShard w db).proof.instances[i]! = skelInst ((shardAirs w).getD i default) := by
  rw [getElem!_pos (skelShard w db).proof.instances i (by simpa [skelShard] using hi)]
  simp [skelShard]

theorem skel_db (w : Bool) (db : ℕ → ℕ) {i : ℕ} (hi : i < (shardAirs w).length) :
    (skelShard w db).proof.degreeBits[i]! = db i := by
  rw [getElem!_pos (skelShard w db).proof.degreeBits i (by simpa [skelShard] using hi)]
  simp [skelShard]

theorem shapeSizes_skel (w : Bool) (db : ℕ → ℕ) (h : ∀ i < (shardAirs w).length, db i ≤ 32) :
    ShapeSizes (skelShard w db).spec (skelShard w db).proof := by
  have hA : (skelShard w db).spec.airs = shardAirs w := rfl
  refine ⟨by simp [skelShard]; rfl, by simp [skelShard]; rfl, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi ch hch => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_⟩ <;> rw [hA] at hi
  · rw [skel_db w db hi]; exact h i hi
  all_goals (try rw [skel_inst w db hi]); (try rw [skel_inst w db hi] at hch)
  all_goals simp_all [skelInst, zerosEF]
  all_goals split_ifs <;> simp_all

theorem shapeOf_congr (w : Bool) {db1 db2 : ℕ → ℕ} (h : ∀ i < (shardAirs w).length, db1 i = db2 i)
    (zeta : EF3) : shapeOf w db1 zeta = shapeOf w db2 zeta := by
  unfold shapeOf
  simp only
  congr 1
  · exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]
  congr 1
  · exact List.flatMap_congr fun i hi => by rw [h i (List.mem_range.1 hi)]
  congr 1
  · exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 (List.mem_filter.1 hi).1)]
  congr 1
  · exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]

/-- **The absorbed shape's claims have the shard's shape.** -/
theorem claimsShape_skel {sh : Shard} (S : ShapeSizes sh.spec sh.proof) (zeta : EF3) :
    claimsShape (skelClaims sh.spec.withInput (fun i => sh.proof.degreeBits[i]!) zeta) =
      claimsShape (openingClaims sh zeta) := by
  have hle : ∀ i < (shardAirs sh.spec.withInput).length, sh.proof.degreeBits[i]! ≤ 32 :=
    fun i hi => S.db_le i hi
  rw [claimsShape_eq S, skelClaims, claimsShape_eq (shapeSizes_skel _ _ hle)]
  exact shapeOf_congr _ (fun i hi => skel_db _ _ hi) zeta

/-! ## Consequences of equal shapes -/

theorem dimsOf_shape (rnd : RoundClaim) :
    dimsOf rnd = (rnd.mats.map matShape).map fun m =>
      (((m.2.headD (default, 0))).2, 2 ^ (m.1 + logBlowup)) := by
  unfold dimsOf matShape
  rw [List.map_map]
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp]
  congr 1
  cases m.points <;> rfl

theorem maxLhOf_shape (rnd : RoundClaim) :
    maxLhOf rnd = ((rnd.mats.map matShape).map fun m => m.1 + logBlowup).foldl max 0 := by
  unfold maxLhOf matShape; rw [List.map_map]; rfl

theorem lhOf_shape (rnd : RoundClaim) (b : ℕ) :
    lhOf (rnd.mats.getD b default) = ((rnd.mats.map matShape).getD b (0, [])).1 + logBlowup := by
  rw [matShape_getD]; rfl

theorem inputAt_shape {OC1 OC2 : List RoundClaim} (h : claimsShape OC1 = claimsShape OC2)
    (hist : HashW.Hist 6) (roots : ℕ → HashW.Blk 6) : inputAt hist OC1 roots = inputAt hist OC2 roots := by
  funext a b j
  unfold inputAt
  have ha := congrArg (fun S => S.getD a []) h
  simp only [shape_getD] at ha
  rw [dimsOf_shape, dimsOf_shape (OC2.getD a default), maxLhOf_shape, maxLhOf_shape (OC2.getD a default),
    lhOf_shape, lhOf_shape (OC2.getD a default), ha]

theorem termsK_shape {ts1 ts2 : List Term} (h : ts1.map termProj = ts2.map termProj)
    (vals : List Fp) : termsK ts1 vals = termsK ts2 vals := by
  unfold termsK
  apply List.ext_getElem
  · simpa using congrArg List.length h
  · intro i h1 h2
    have hl : ts1.length = ts2.length := by simpa using congrArg List.length h
    simp only [List.length_map, List.length_zipIdx] at h1 h2
    have hi := congrArg (fun l => l[i]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.map_some, Option.some.injEq, termProj, Prod.mk.injEq] at hi
    obtain ⟨ha, hb, hc, hlh, hz⟩ := hi
    simp [List.getElem_zipIdx, ha, hb, hc, hlh, hz]

theorem heightsOf_shape {OC1 OC2 : List RoundClaim} (h : claimsShape OC1 = claimsShape OC2) :
    heightsOf OC1 = heightsOf OC2 := by
  have e : ∀ OC : List RoundClaim, heightsOf OC =
      ((claimsShape OC).flatMap fun ms => ms.map fun m => m.1 + logBlowup).toFinset := by
    intro OC
    unfold heightsOf claimsShape matShape
    simp [List.flatMap_map, List.map_flatMap]
    rfl
  rw [e, e, h]

theorem maxHeight_shape {OC1 OC2 : List RoundClaim} (h : claimsShape OC1 = claimsShape OC2) :
    maxHeight OC1 = maxHeight OC2 := by
  have e : ∀ OC : List RoundClaim, maxHeight OC =
      ((claimsShape OC).flatMap fun ms => ms.map fun m => m.1 + logBlowup).foldl max 0 := by
    intro OC
    unfold maxHeight claimsShape matShape
    simp [List.flatMap_map]
    rfl
  rw [e, e, h]

end Verifier.V4.Ipm
