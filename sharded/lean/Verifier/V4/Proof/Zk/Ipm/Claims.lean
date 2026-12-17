import Verifier.V4.Proof.Zk.Ipm.Decode
import Verifier.V4.Proof.Zk.Pcs.Claims

/-!
# The shape of a ZK shard's claims (merged with the hidden openings)

The ZK analogue of `V4/Proof/Ipm/Claims.lean` and `Dims.lean`.  `zkOpeningClaims sh ζ` has
the shape `zkShapeOf w db ζ` (random, main, quotient chunks, preprocessed when `w`,
permutation; `claimsShape_zkOpening`) when the opened rows have the sizes `zkShapeOK` checks
(`RowSizesZk`); `mergeHidden` adds `4` values to every point (`claimsShape_merge`).  The
absorbed-shape claims `skelClaimsZk` therefore have the shard's merged shape
(`claimsShape_skel_zk`), and their dimensions do not depend on the point
(`dimPart_skel_zk`), so the committed rows `inputAtZk` reads are the shard's
(`inputAtZk_dimPart`).  `length_encClaims_zk`: the claimed values absorb `cObsZk w` elements.
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.V4.Pcs Verifier.V4.Ipm Verifier Verifier.V4

/-! ## The sizes `zkShapeOK` checks -/

/-- The sizes of a ZK shard's opened rows, as `zkShapeOK` checks them. -/
structure RowSizesZk (s : ZkShardSpec) (pf : ZkBatchProof) : Prop where
  random : ∀ i < s.zkAirs.length, ((pf.instances[i]!).base.random.getD #[]).size = 3
  local_ : ∀ i < s.zkAirs.length,
    (pf.instances[i]!).base.traceLocal.size = (s.zkAirs.getD i default).mainWidth
  next : ∀ i < s.zkAirs.length,
    ((pf.instances[i]!).base.traceNext.getD #[]).size = (s.zkAirs.getD i default).mainWidth
  chunks : ∀ i < s.zkAirs.length, (pf.instances[i]!).base.quotientChunks.size = zkNumChunks
  chunk3 : ∀ i < s.zkAirs.length, ∀ ch ∈ (pf.instances[i]!).base.quotientChunks, ch.size = 3
  preL : ∀ i < s.zkAirs.length,
    ((pf.instances[i]!).base.preprocessedLocal.getD #[]).size = (s.zkAirs.getD i default).preWidth
  preN : ∀ i < s.zkAirs.length,
    ((pf.instances[i]!).base.preprocessedNext.getD #[]).size = (s.zkAirs.getD i default).preWidth
  permL : ∀ i < s.zkAirs.length,
    (pf.instances[i]!).permutationLocal.size = permWidth (s.zkAirs.getD i default)
  permN : ∀ i < s.zkAirs.length,
    (pf.instances[i]!).permutationNext.size = permWidth (s.zkAirs.getD i default)

theorem rowSizesZk_of {inputDb : ℕ} {s : ZkShardSpec} {pf : ZkBatchProof}
    (S : ZkPcs.ZkShapeSizes inputDb s pf) : RowSizesZk s pf :=
  ⟨S.random, S.local_, S.next, S.chunks, S.chunk3, S.preL, S.preN, S.permL, S.permN⟩

/-- The terminals `zkShapeOK` checks: one per instance, all present. -/
theorem terms_zk {inputDb : ℕ} {s : ZkShardSpec} {pf : ZkBatchProof}
    (h : zkShapeOK inputDb s pf = true) :
    pf.lookupTerminals.size = s.zkAirs.length ∧ ∀ t ∈ pf.lookupTerminals.toList, t.isSome := by
  simp only [zkShapeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Array.all_eq_true, and_assoc, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨-, -, hts, -, -, -, -, -, -, -, h12⟩ := h
  refine ⟨hts, fun t ht => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hi' : i < s.zkAirs.length := by simpa [hts] using hi
  have := (h12 i hi').2.2.2.2.2.2.2.2.1
  have hi'' : i < pf.lookupTerminals.size := by simpa using hi
  rw [getElem!_pos pf.lookupTerminals i hi''] at this
  simpa using this

/-! ## The shape of the unmerged claims -/

/-- The shape of a ZK shard's claims (`zkOpeningClaims`), from its kind and extended
log-heights: random (`3` at `ζ`), main, the `4` quotient chunks (`3` at `ζ`), preprocessed
(shard `0`), permutation; next points over the base domain. -/
def zkShapeOf (w : Bool) (db : ℕ → ℕ) (zeta : EF3) : List (List (ℕ × List (EF3 × ℕ))) :=
  let airs := zkShardAirs w
  let k := airs.length
  [(List.range k).map fun i => (db i, [(zeta, 3)]),
   (List.range k).map fun i => (db i, [(zeta, (airs.getD i default).mainWidth),
      (nextPoint (db i - 1) zeta, (airs.getD i default).mainWidth)]),
   (List.range k).flatMap fun i => List.replicate zkNumChunks (db i, [(zeta, 3)])] ++
  (if w then [((List.range k).filter fun i => (airs.getD i default).preWidth != 0).map fun i =>
      (db i, [(zeta, (airs.getD i default).preWidth),
        (nextPoint (db i - 1) zeta, (airs.getD i default).preWidth)])] else []) ++
  [(List.range k).map fun i => (db i, [(zeta, permWidth (airs.getD i default)),
      (nextPoint (db i - 1) zeta, permWidth (airs.getD i default))])]

theorem claimsShape_zkOpening {sh : ZkShard} (S : RowSizesZk sh.spec sh.proof)
    (hpre : sh.preRoot.isSome = sh.spec.withInput) (zeta : EF3) :
    claimsShape (zkOpeningClaims sh zeta) =
      zkShapeOf sh.spec.withInput (fun i => sh.proof.degreeBits[i]!) zeta := by
  have hr : ∀ i ∈ List.range sh.spec.zkAirs.length,
      matShape (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.random.getD #[])]⟩ :
        MatClaim) = (sh.proof.degreeBits[i]!, [(zeta, 3)]) := by
    intro i hi
    simp only [matShape, List.map_cons, List.map_nil, S.random i (List.mem_range.1 hi)]
  have hm : ∀ i ∈ List.range sh.spec.zkAirs.length,
      matShape (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.traceLocal),
        (nextPoint (sh.proof.degreeBits[i]! - 1) zeta,
          (sh.proof.instances[i]!).base.traceNext.getD #[])]⟩ : MatClaim) =
      (sh.proof.degreeBits[i]!, [(zeta, (sh.spec.zkAirs.getD i default).mainWidth),
        (nextPoint (sh.proof.degreeBits[i]! - 1) zeta, (sh.spec.zkAirs.getD i default).mainWidth)]) := by
    intro i hi
    simp only [matShape, List.map_cons, List.map_nil, S.local_ i (List.mem_range.1 hi),
      S.next i (List.mem_range.1 hi)]
  have hq : ∀ i ∈ List.range sh.spec.zkAirs.length,
      ((sh.proof.instances[i]!).base.quotientChunks.toList.map fun ch =>
        (⟨sh.proof.degreeBits[i]!, [(zeta, ch)]⟩ : MatClaim)).map matShape =
      List.replicate zkNumChunks (sh.proof.degreeBits[i]!, [(zeta, 3)]) := by
    intro i hi
    have hi' := List.mem_range.1 hi
    rw [← S.chunks i hi']
    apply List.eq_replicate_iff.2
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hm
    simp only [matShape, List.map_cons, List.map_nil, S.chunk3 i hi' ch (by simpa using hch)]
  have hpm : ∀ i ∈ List.range sh.spec.zkAirs.length,
      matShape (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).permutationLocal),
        (nextPoint (sh.proof.degreeBits[i]! - 1) zeta, (sh.proof.instances[i]!).permutationNext)]⟩ :
          MatClaim) =
      (sh.proof.degreeBits[i]!, [(zeta, permWidth (sh.spec.zkAirs.getD i default)),
        (nextPoint (sh.proof.degreeBits[i]! - 1) zeta, permWidth (sh.spec.zkAirs.getD i default))]) := by
    intro i hi
    simp only [matShape, List.map_cons, List.map_nil, S.permL i (List.mem_range.1 hi),
      S.permN i (List.mem_range.1 hi)]
  have hpp : ∀ i ∈ (List.range sh.spec.zkAirs.length).filter
      (fun i => (sh.spec.zkAirs.getD i default).preWidth != 0),
      matShape (⟨sh.proof.degreeBits[i]!,
        [(zeta, (sh.proof.instances[i]!).base.preprocessedLocal.getD #[]),
         (nextPoint (sh.proof.degreeBits[i]! - 1) zeta,
          (sh.proof.instances[i]!).base.preprocessedNext.getD #[])]⟩ : MatClaim) =
      (sh.proof.degreeBits[i]!, [(zeta, (sh.spec.zkAirs.getD i default).preWidth),
        (nextPoint (sh.proof.degreeBits[i]! - 1) zeta, (sh.spec.zkAirs.getD i default).preWidth)]) := by
    intro i hi
    have hi' := List.mem_range.1 (List.mem_filter.1 hi).1
    simp only [matShape, List.map_cons, List.map_nil, S.preL i hi', S.preN i hi']
  have hzA : sh.spec.zkAirs = zkShardAirs sh.spec.withInput := rfl
  unfold claimsShape zkOpeningClaims zkShapeOf
  rw [← hzA]
  rcases hp : sh.preRoot with _ | d
  · rw [hp] at hpre
    have hw : sh.spec.withInput = false := by simpa using hpre.symm
    simp only [hw, List.map_cons, List.map_nil, List.map_map, List.nil_append,
      List.cons_append, ite_false, Bool.false_eq_true]
    refine List.cons_eq_cons.2 ⟨List.map_congr_left hr, List.cons_eq_cons.2
      ⟨List.map_congr_left hm, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2
        ⟨List.map_congr_left hpm, rfl⟩⟩⟩⟩
    rw [List.map_flatMap]
    exact List.flatMap_congr hq
  · rw [hp] at hpre
    have hw : sh.spec.withInput = true := by simpa using hpre.symm
    simp only [hw, List.map_cons, List.map_nil, List.map_map, List.nil_append,
      List.cons_append, ite_true]
    refine List.cons_eq_cons.2 ⟨List.map_congr_left hr, List.cons_eq_cons.2
      ⟨List.map_congr_left hm, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2
        ⟨List.map_congr_left hpp, List.cons_eq_cons.2 ⟨List.map_congr_left hpm, rfl⟩⟩⟩⟩⟩
    rw [List.map_flatMap]
    exact List.flatMap_congr hq

/-! ## The merge with the hidden openings -/

open ZkPcs in
/-- Every point of a shape with `4` more values (the random-codeword openings). -/
def add4 (S : List (List (ℕ × List (EF3 × ℕ)))) : List (List (ℕ × List (EF3 × ℕ))) :=
  S.map fun ms => ms.map fun m => (m.1, m.2.map fun p => (p.1, p.2 + numRandomCodewords))

theorem map_zip_left {α β γ : Type} {l1 : List α} {l2 : List β} (hlen : l1.length ≤ l2.length)
    (G : α × β → γ) (G' : α → γ) (h : ∀ p ∈ l1.zip l2, G p = G' p.1) :
    (l1.zip l2).map G = l1.map G' := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x l1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons y l2 =>
      simp only [List.zip_cons_cons, List.map_cons]
      rw [h (x, y) (by simp), ih (by simpa using hlen) (fun p hp => h p (by simp [hp]))]

theorem matShape_mergeMat {mat : MatClaim} {hm : Array (Array EF3)}
    (hsz : hm.size = mat.points.length) (h4 : ∀ r ∈ hm, r.size = numRandomCodewords) :
    matShape (ZkPcs.mergeMat mat hm) =
      (mat.logSize, mat.points.map fun p => (p.1, p.2.size + numRandomCodewords)) := by
  unfold matShape ZkPcs.mergeMat
  dsimp only
  rw [List.map_map]
  congr 1
  refine map_zip_left (by simp [hsz]) _ _ (fun p hp => ?_)
  simp only [Function.comp, Array.size_append]
  rw [h4 p.2 (Array.mem_toList_iff.1 (ZkPcs.mem_of_mem_zip_right hp))]

/-- **The merged claims have the shape of the claims, `4` more values per point.** -/
theorem claimsShape_mergeRnd {rounds : List RoundClaim} {h : HiddenOpenings}
    (hM : ZkPcs.MergeOK rounds h) (hH : ZkPcs.HidSize h) :
    claimsShape ((rounds.zip h.toList).map fun p => ZkPcs.mergeRnd p.1 p.2) =
      add4 (claimsShape rounds) := by
  unfold claimsShape add4
  rw [List.map_map, List.map_map]
  refine map_zip_left (by simp [hM.size]) _ _ (fun p hp => ?_)
  simp only [Function.comp, ZkPcs.mergeRnd, List.map_map]
  refine map_zip_left (by rw [Array.length_toList, hM.mats p hp]) _ _ (fun q hq => ?_)
  simp only [Function.comp]
  rw [matShape_mergeMat (hM.points p hp q hq) (hH p.2
    (by simpa using ZkPcs.mem_of_mem_zip_right hp) q.2
    (by simpa using ZkPcs.mem_of_mem_zip_right hq))]
  simp [matShape, List.map_map]

theorem claimsShape_merge {rounds rs : List RoundClaim} {h : HiddenOpenings}
    (hm : mergeHidden rounds h = some rs) (hH : ZkPcs.HidSize h) :
    claimsShape rs = add4 (claimsShape rounds) := by
  obtain ⟨hM, rfl⟩ := ZkPcs.mergeHidden_eq hm
  exact claimsShape_mergeRnd hM hH

theorem mapM_option_of {α β : Type} {g : α → Option β} {G : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, g x = some (G x)) → l.mapM g = some (l.map G)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x (by simp), mapM_option_of (fun y hy => h y (by simp [hy]))]
    rfl

/-- **`mergeHidden` accepts when every count matches.** -/
theorem mergeHidden_of_ok {rounds : List RoundClaim} {h : HiddenOpenings}
    (hM : ZkPcs.MergeOK rounds h) :
    mergeHidden rounds h = some ((rounds.zip h.toList).map fun p => ZkPcs.mergeRnd p.1 p.2) := by
  unfold mergeHidden
  have h0 : (h.size != rounds.length) = false := by simp [hM.size]
  simp only [h0, Bool.false_eq_true, ite_false]
  refine mapM_option_of (fun p hp => ?_)
  rcases p with ⟨rnd, hr⟩
  have h1 : (hr.size != rnd.mats.length) = false := by simp [hM.mats _ hp]
  simp only [h1, Bool.false_eq_true, ite_false]
  rw [mapM_option_of (G := fun q => ZkPcs.mergeMat q.1 q.2) (fun q hq => by
    rcases q with ⟨mat, hm⟩
    have h2 : (hm.size != mat.points.length) = false := by simp [hM.points _ hp _ hq]
    simp only [h2, Bool.false_eq_true, ite_false]; rfl)]
  rfl

/-! ## Hidden openings of a given nesting -/

/-- Zero random-codeword openings of the nesting `S`. -/
def mkHidden (S : List (List ℕ)) : HiddenOpenings :=
  (S.map fun rnd => (rnd.map fun n => Array.replicate n (zerosEF numRandomCodewords)).toArray).toArray

theorem mem_zip_map_self {α β : Type} (g : α → β) :
    ∀ {l : List α} {p : α × β}, p ∈ l.zip (l.map g) → p.2 = g p.1
  | [], _, h => by simp at h
  | x :: l, p, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact mem_zip_map_self g h

/-- The nesting of a list of claims: per round, per matrix, the number of points. -/
def ptCounts (rounds : List RoundClaim) : List (List ℕ) :=
  rounds.map fun r => r.mats.map (·.points.length)

theorem mergeOK_mkHidden (rounds : List RoundClaim) :
    ZkPcs.MergeOK rounds (mkHidden (ptCounts rounds)) ∧ ZkPcs.HidSize (mkHidden (ptCounts rounds)) := by
  have e : (mkHidden (ptCounts rounds)).toList = rounds.map fun r =>
      ((r.mats.map (·.points.length)).map fun n =>
        Array.replicate n (zerosEF numRandomCodewords)).toArray := by
    simp [mkHidden, ptCounts, List.map_map, Function.comp_def]
  refine ⟨⟨by simp [mkHidden, ptCounts], fun p hp => ?_, fun p hp q hq => ?_⟩, ?_⟩
  · rw [e] at hp
    rw [mem_zip_map_self _ hp]; simp
  · rw [e] at hp
    rw [mem_zip_map_self _ hp] at hq
    simp only [List.map_map] at hq
    rw [mem_zip_map_self (fun m => Array.replicate m.points.length (zerosEF numRandomCodewords)) hq]
    simp
  · intro hr hhr hm hhm r hr'
    simp only [mkHidden, List.mem_toArray, List.mem_map] at hhr
    obtain ⟨rnd, -, rfl⟩ := hhr
    simp only [List.mem_toArray, List.mem_map] at hhm
    obtain ⟨n, -, rfl⟩ := hhm
    simp only [Array.mem_replicate] at hr'
    rw [hr'.2]; simp [zerosEF]

/-! ## The absorbed shape's claims -/

theorem ptCounts_eq (rounds : List RoundClaim) :
    ptCounts rounds = (claimsShape rounds).map fun ms => ms.map fun m => m.2.length := by
  simp [ptCounts, claimsShape, matShape, List.map_map, Function.comp_def]

theorem zkShapeOf_counts (w : Bool) (db : ℕ → ℕ) (zeta : EF3) :
    ((zkShapeOf w db zeta).map fun ms => ms.map fun m => m.2.length) =
      hiddenShape (zkShardAirs w) := by
  cases w <;> rfl

theorem zkShapeOf_congr (w : Bool) {db1 db2 : ℕ → ℕ}
    (h : ∀ i < (zkShardAirs w).length, db1 i = db2 i) (zeta : EF3) :
    zkShapeOf w db1 zeta = zkShapeOf w db2 zeta := by
  unfold zkShapeOf
  simp only
  have e1 := List.map_congr_left (l := List.range (zkShardAirs w).length)
    (f := fun i => (db1 i, [(zeta, 3)])) (g := fun i => (db2 i, [(zeta, 3)]))
    (fun i hi => by rw [h i (List.mem_range.1 hi)])
  have e2 := List.map_congr_left (l := List.range (zkShardAirs w).length)
    (f := fun i => (db1 i, [(zeta, ((zkShardAirs w).getD i default).mainWidth),
      (nextPoint (db1 i - 1) zeta, ((zkShardAirs w).getD i default).mainWidth)]))
    (g := fun i => (db2 i, [(zeta, ((zkShardAirs w).getD i default).mainWidth),
      (nextPoint (db2 i - 1) zeta, ((zkShardAirs w).getD i default).mainWidth)]))
    (fun i hi => by rw [h i (List.mem_range.1 hi)])
  have e3 := List.flatMap_congr (l := List.range (zkShardAirs w).length)
    (f := fun i => List.replicate zkNumChunks (db1 i, [(zeta, 3)]))
    (g := fun i => List.replicate zkNumChunks (db2 i, [(zeta, 3)]))
    (fun i hi => by rw [h i (List.mem_range.1 hi)])
  have e4 := List.map_congr_left
    (l := (List.range (zkShardAirs w).length).filter fun i => ((zkShardAirs w).getD i default).preWidth != 0)
    (f := fun i => (db1 i, [(zeta, ((zkShardAirs w).getD i default).preWidth),
      (nextPoint (db1 i - 1) zeta, ((zkShardAirs w).getD i default).preWidth)]))
    (g := fun i => (db2 i, [(zeta, ((zkShardAirs w).getD i default).preWidth),
      (nextPoint (db2 i - 1) zeta, ((zkShardAirs w).getD i default).preWidth)]))
    (fun i hi => by rw [h i (List.mem_range.1 (List.mem_filter.1 hi).1)])
  have e5 := List.map_congr_left (l := List.range (zkShardAirs w).length)
    (f := fun i => (db1 i, [(zeta, permWidth ((zkShardAirs w).getD i default)),
      (nextPoint (db1 i - 1) zeta, permWidth ((zkShardAirs w).getD i default))]))
    (g := fun i => (db2 i, [(zeta, permWidth ((zkShardAirs w).getD i default)),
      (nextPoint (db2 i - 1) zeta, permWidth ((zkShardAirs w).getD i default))]))
    (fun i hi => by rw [h i (List.mem_range.1 hi)])
  rw [e1, e2, e3, e4, e5]

theorem skel_inst_zk (w : Bool) (db : ℕ → ℕ) {i : ℕ} (hi : i < (zkShardAirs w).length) :
    (skelShardZk w db).proof.instances[i]! = skelInstZk ((zkShardAirs w).getD i default) := by
  rw [getElem!_pos (skelShardZk w db).proof.instances i (by simpa [skelShardZk] using hi)]
  simp [skelShardZk]

theorem skel_db_zk (w : Bool) (db : ℕ → ℕ) {i : ℕ} (hi : i < (zkShardAirs w).length) :
    (skelShardZk w db).proof.degreeBits[i]! = db i := by
  rw [getElem!_pos (skelShardZk w db).proof.degreeBits i (by simpa [skelShardZk] using hi)]
  simp [skelShardZk]

theorem rowSizes_skel (w : Bool) (db : ℕ → ℕ) :
    RowSizesZk (skelShardZk w db).spec (skelShardZk w db).proof := by
  have hA : (skelShardZk w db).spec.zkAirs = zkShardAirs w := rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi ch hch => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;> rw [hA] at hi <;>
    (try rw [hA]) <;> (try rw [skel_inst_zk w db hi]) <;> (try rw [skel_inst_zk w db hi] at hch) <;>
    clear hA
  all_goals simp only [skelInstZk, zerosEF] at *
  all_goals (try split_ifs) <;> simp_all

theorem skel_preRoot (w : Bool) (db : ℕ → ℕ) :
    (skelShardZk w db).preRoot.isSome = (skelShardZk w db).spec.withInput := by
  cases w <;> rfl

/-- **The absorbed shape's claims**: the merged shape `add4 (zkShapeOf w db ζ)`. -/
theorem claimsShape_skelClaimsZk (w : Bool) (db : ℕ → ℕ) (zeta : EF3) :
    claimsShape (skelClaimsZk w db zeta) = add4 (zkShapeOf w db zeta) := by
  have hS := claimsShape_zkOpening (rowSizes_skel w db) (skel_preRoot w db) zeta
  have hc : ptCounts (zkOpeningClaims (skelShardZk w db) zeta) = hiddenShape (zkShardAirs w) := by
    rw [ptCounts_eq, hS]; exact zkShapeOf_counts _ _ _
  have hh : (skelShardZk w db).proof.hiddenOpenings =
      mkHidden (ptCounts (zkOpeningClaims (skelShardZk w db) zeta)) := by
    rw [hc]; rfl
  obtain ⟨hM, hH⟩ := mergeOK_mkHidden (zkOpeningClaims (skelShardZk w db) zeta)
  rw [← hh] at hM hH
  unfold skelClaimsZk
  rw [mergeHidden_of_ok hM, Option.getD_some, claimsShape_mergeRnd hM hH, hS]
  congr 1
  exact zkShapeOf_congr _ (fun i hi => skel_db_zk w db hi) zeta

/-- **The absorbed shape's claims have the shard's merged shape.** -/
theorem claimsShape_skel_zk {sh : ZkShard} (S : RowSizesZk sh.spec sh.proof)
    (hpre : sh.preRoot.isSome = sh.spec.withInput) (hH : ZkPcs.HidSize sh.proof.hiddenOpenings)
    {zeta : EF3} {rs : List RoundClaim}
    (hm : mergeHidden (zkOpeningClaims sh zeta) sh.proof.hiddenOpenings = some rs) :
    claimsShape (skelClaimsZk sh.spec.withInput (fun i => sh.proof.degreeBits[i]!) zeta) =
      claimsShape rs := by
  rw [claimsShape_skelClaimsZk, claimsShape_merge hm hH, claimsShape_zkOpening S hpre]

theorem dimPart_zkShapeOf (w : Bool) (db : ℕ → ℕ) (z z' : EF3) :
    dimPart (add4 (zkShapeOf w db z)) = dimPart (add4 (zkShapeOf w db z')) := by
  cases w <;> simp [dimPart, add4, zkShapeOf, List.map_flatMap, List.map_replicate]

/-- **The absorbed shape's commitments have the shard's dimensions**, whatever the point. -/
theorem dimPart_skel_zk {sh : ZkShard} (S : RowSizesZk sh.spec sh.proof)
    (hpre : sh.preRoot.isSome = sh.spec.withInput) (hH : ZkPcs.HidSize sh.proof.hiddenOpenings)
    {zeta : EF3} {rs : List RoundClaim}
    (hm : mergeHidden (zkOpeningClaims sh zeta) sh.proof.hiddenOpenings = some rs) (z : EF3) :
    dimPart (claimsShape (skelClaimsZk sh.spec.withInput (fun i => sh.proof.degreeBits[i]!) z)) =
      dimPart (claimsShape rs) := by
  rw [claimsShape_skelClaimsZk, claimsShape_merge hm hH, claimsShape_zkOpening S hpre,
    dimPart_zkShapeOf _ _ z zeta]

/-- The committed rows `inputAtZk` reads depend on the claims only through their dimensions. -/
theorem inputAtZk_dimPart {OC1 OC2 : List RoundClaim}
    (h : dimPart (claimsShape OC1) = dimPart (claimsShape OC2))
    (hist : HashW.Hist 6) (roots : ℕ → HashW.Blk 6) :
    inputAtZk hist OC1 roots = inputAtZk hist OC2 roots := by
  funext a b j
  unfold inputAtZk
  dsimp only
  have ha := congrArg (fun S => S.getD a []) h
  simp only [dimPart] at ha
  rw [show ([] : List (ℕ × ℕ)) = (fun ms : List (ℕ × List (EF3 × ℕ)) =>
      ms.map fun m => (m.1, (m.2.headD (default, 0)).2)) [] from rfl, getD_map', getD_map',
    shape_getD, shape_getD, List.map_map, List.map_map] at ha
  have e1 : ∀ OC : List RoundClaim, dimsOf (OC.getD a default) =
      ((OC.getD a default).mats.map ((fun m => (m.1, (m.2.headD (default, 0)).2)) ∘ matShape)).map
        fun d => (d.2, 2 ^ (d.1 + logBlowup)) := by
    intro OC
    rw [dimsOf_shape, List.map_map, List.map_map]
    rfl
  have e2 : ∀ OC : List RoundClaim, maxLhOf (OC.getD a default) =
      (((OC.getD a default).mats.map ((fun m => (m.1, (m.2.headD (default, 0)).2)) ∘ matShape)).map
        fun d => d.1 + logBlowup).foldl max 0 := by
    intro OC
    rw [maxLhOf_shape, List.map_map, List.map_map]
    rfl
  have e3 : ∀ OC : List RoundClaim, lhOf ((OC.getD a default).mats.getD b default) =
      (((OC.getD a default).mats.map ((fun m => (m.1, (m.2.headD (default, 0)).2)) ∘
        matShape)).getD b (0, 0)).1 + logBlowup := by
    intro OC
    rw [lhOf_shape, ← List.map_map, show ((0, 0) : ℕ × ℕ) =
      (fun m : ℕ × List (EF3 × ℕ) => (m.1, (m.2.headD (default, 0)).2)) (0, []) from rfl,
      getD_map']
  rw [e1, e1 OC2, e2, e2 OC2, e3, e3 OC2, ha]

/-! ## The number of absorbed claimed values -/

theorem length_encClaims_shape (rounds : List RoundClaim) :
    (encClaims rounds).length =
      3 * ((claimsShape rounds).map fun ms => (ms.map fun m => (m.2.map (·.2)).sum).sum).sum := by
  unfold encClaims claimsShape
  simp only [List.length_flatMap, List.map_map, Function.comp_def, matShape]
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun rnd _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun mat _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun pt _ => ?_
  simp [length_encEF, mul_comm]

theorem cObsZk_shape (w : Bool) (db : ℕ → ℕ) (zeta : EF3) :
    3 * ((add4 (zkShapeOf w db zeta)).map fun ms => (ms.map fun m => (m.2.map (·.2)).sum).sum).sum =
      cObsZk w := by
  have e : ∀ w, cObsZk w = if w then 1509 else 1140 := by
    intro w
    cases w <;>
    simp [cObsZk, Finset.sum_range_succ, zkShardAirs, ZkInputAir.air, ZkDerivedAir.air,
      ZkHintAir.air, ZkConflictAir.air, ZkRangeAir.air, permWidth, maskWidth, zkNumChunks,
      ZkDerivedAir.lookups, ZkHintAir.lookups, ZkConflictAir.lookups, ZkRangeAir.lookups,
      ZkInputAir.lookups]
  rw [e]
  cases w <;>
  simp [add4, zkShapeOf, List.range_succ, zkShardAirs, ZkInputAir.air, ZkDerivedAir.air,
    ZkHintAir.air, ZkConflictAir.air, ZkRangeAir.air, permWidth, maskWidth, zkNumChunks,
    numRandomCodewords, ZkDerivedAir.lookups, ZkHintAir.lookups, ZkConflictAir.lookups,
    ZkRangeAir.lookups, ZkInputAir.lookups]

/-- **The claimed values of a ZK shard absorb `cObsZk w` elements.** -/
theorem length_encClaims_zk {sh : ZkShard} (S : RowSizesZk sh.spec sh.proof)
    (hpre : sh.preRoot.isSome = sh.spec.withInput) (hH : ZkPcs.HidSize sh.proof.hiddenOpenings)
    {zeta : EF3} {rs : List RoundClaim}
    (hm : mergeHidden (zkOpeningClaims sh zeta) sh.proof.hiddenOpenings = some rs) :
    (encClaims rs).length = cObsZk sh.spec.withInput := by
  rw [length_encClaims_shape, claimsShape_merge hm hH, claimsShape_zkOpening S hpre, cObsZk_shape]

/-- The merged claims carry at least one value (`cObsZk` is a sum of positive terms). -/
theorem cObsZk_pos (w : Bool) : 0 < cObsZk w := by
  unfold cObsZk
  refine Finset.sum_pos (fun i _ => by dsimp only; positivity) ?_
  rw [Finset.nonempty_range_iff, zkShardAirs_length]; omega

end Verifier.V4.Zk
