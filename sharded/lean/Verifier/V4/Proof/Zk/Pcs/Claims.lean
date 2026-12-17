import Verifier.V4.Proof.Zk.Pcs.Merge
import Verifier.V4.Proof.Zk.Budget

/-!
# The opening claims of one ZK shard, under `zkShapeOK`

`zkOpeningClaims sh ζ` (`V4/Exec/ZkVerify.lean`) has five commitments in shard 0 — random,
main, quotient chunks, preprocessed (`com_F`), permutation — and four elsewhere (no
preprocessed round); one matrix per instance (per quotient chunk; per instance with
preprocessed columns), over the **extended** domain (`logSize = db`, LDE height `db + 1`),
opened at `ζ` (random, quotient chunks) or at `ζ` and `ζ·g` (`g` of the base domain
`2^(db − 1)`).  `HidingFriPcs::verify` appends `4` random-codeword values to every point
(`mergeHidden`).  Under `zkShapeOK`:

* `zkShapeSizes_of`: the widths of every claimed row (`ZkShapeSizes`);
* `card_termsAt_zk`: the number of terms of LDE height `h` is
  `Σ_{i < k, db_i + 1 = h} zkTerms (airs i) pre` with
  `zkTerms a pre = 7 + 2·(mainWidth + 4) + 4·7 + [pre] 2·(preWidth + 4) + 2·(permWidth + 4)`
  (random: 3 columns + 4; each of the 4 quotient chunks: 3 coordinates + 4);
* **the F count**: `zkTerms` is `99, 97, 123, 111, 73` for input, derived, hint, conflict,
  range in shard 0 (the anchored line tables carry the `is_first` column and the anchor
  lookup), so **503** terms in all, and `89, 115, 103, 73`, so **380**, elsewhere
  (`sum_zkTerms_le`).  `503 ≤ 512` fits the batching budget
  (`friBatch_budget_K3`), so `alpha_budget_zk` holds with `2^-140`.
-/

set_option autoImplicit false

namespace Verifier.V4.ZkPcs

open Verifier.V4.Pcs Verifier.Fri Verifier.V4.Fri Finset Soundness.Model

/-! ## The widths `zkShapeOK` fixes -/

/-- The widths of the claimed rows of a ZK shard, as `zkShapeOK` checks them. -/
structure ZkShapeSizes (inputDb : ℕ) (s : ZkShardSpec) (pf : ZkBatchProof) : Prop where
  inst : pf.instances.size = s.zkAirs.length
  db_size : pf.degreeBits.size = s.zkAirs.length
  db_pos : ∀ i < s.zkAirs.length, 1 ≤ pf.degreeBits[i]!
  db_le : ∀ i < s.zkAirs.length, pf.degreeBits[i]! + 1 ≤ 32
  db_input : s.withInput = true → pf.degreeBits[0]! = inputDb
  db_range : pf.degreeBits[s.zkAirs.length - 1]! = zkRangeDb
  hidden : hiddenShapeOK s.zkAirs pf.hiddenOpenings = true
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

theorem zkShapeSizes_of {inputDb : ℕ} {s : ZkShardSpec} {pf : ZkBatchProof}
    (h : zkShapeOK inputDb s pf = true) : ZkShapeSizes inputDb s pf := by
  simp only [zkShapeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Array.all_eq_true, and_assoc, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hdb, hinst, -, -, -, hle, hin, hrng, -, hhid, h12⟩ := h
  have H := fun i (hi : i < s.zkAirs.length) => h12 i hi
  refine ⟨hinst, hdb, fun i hi => ?_, fun i hi => ?_, fun hw => ?_, hrng, hhid, fun i hi => ?_,
    fun i hi => (H i hi).2.2.1, fun i hi => ?_, fun i hi => (H i hi).2.2.2.2.2.1,
    fun i hi ch hch => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => (H i hi).2.2.2.2.2.2.2.2.2.1, fun i hi => (H i hi).2.2.2.2.2.2.2.2.2.2⟩
  · have hi' : i < pf.degreeBits.size := by rw [hdb]; exact hi
    rw [getElem!_pos pf.degreeBits i hi']; exact (hle i hi').1
  · have hi' : i < pf.degreeBits.size := by rw [hdb]; exact hi
    rw [getElem!_pos pf.degreeBits i hi']; exact (hle i hi').2
  · rcases hin with h | h
    · rw [hw] at h; cases h
    · exact h
  · rw [← optLen_eq]; exact (H i hi).2.1
  · rw [← optLen_eq]; exact (H i hi).2.2.2.2.1
  · obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hch
    simpa using (H i hi).2.2.2.2.2.2.1 k hk
  · have := (H i hi).2.2.2.2.2.2.2.1
    rw [← optLen_eq]
    split_ifs at this with hp
    · simp only [Bool.and_eq_true, beq_iff_eq] at this; rw [hp]; exact this.1
    · simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  · have := (H i hi).2.2.2.2.2.2.2.1
    rw [← optLen_eq]
    split_ifs at this with hp
    · simp only [Bool.and_eq_true, beq_iff_eq] at this; rw [hp]; exact this.2
    · simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2

/-! ## Counting terms -/

/-- The number of (column, point) terms of an instance of AIR `a` after the hidden merge:
random (3 columns at `ζ`), main and permutation columns at `ζ`, `ζ·g`, the preprocessed columns
at both when the round is present, and the 3 coordinates of each of the 4 quotient chunks at
`ζ`; every point with its `4` random-codeword values. -/
def zkTerms (a : Air) (pre : Bool) : ℕ :=
  (3 + 4) + 2 * (a.mainWidth + 4) + zkNumChunks * (3 + 4) +
    (if pre = true ∧ a.preWidth ≠ 0 then 2 * (a.preWidth + 4) else 0) + 2 * (permWidth a + 4)

/-- The per-matrix count after the merge. -/
def mergedCols (hh : ℕ) (mat : MatClaim) : ℕ :=
  if mat.logSize + logBlowup = hh then colsOf mat + numRandomCodewords * mat.points.length else 0

theorem sum_chunks_zk (chunks : Array (Array EF3)) (hc : ∀ ch ∈ chunks, ch.size = 3) (d hh : ℕ)
    (zeta : EF3) :
    (chunks.toList.map (mergedCols hh ∘ fun ch => (⟨d, [(zeta, ch)]⟩ : MatClaim))).sum =
      if d + logBlowup = hh then 7 * chunks.size else 0 := by
  have : ∀ ch ∈ chunks.toList, (mergedCols hh ∘ fun ch => (⟨d, [(zeta, ch)]⟩ : MatClaim)) ch =
      if d + logBlowup = hh then 7 else 0 := by
    intro ch hch
    simp [mergedCols, colsOf, hc ch (Array.mem_toList_iff.1 hch), numRandomCodewords]
  rw [List.map_congr_left this, List.map_const', List.sum_replicate, Array.length_toList]
  split_ifs <;> simp [mul_comm]

/-- **The merged term count of each height** of a ZK shard's claims. -/
theorem flat_count_zk {inputDb : ℕ} (sh : ZkShard) (zeta : EF3)
    (S : ZkShapeSizes inputDb sh.spec sh.proof) (hh : ℕ) :
    (((zkOpeningClaims sh zeta).flatMap (·.mats)).map (mergedCols hh)).sum =
      ∑ i ∈ (range sh.spec.zkAirs.length).filter (fun i => sh.proof.degreeBits[i]! + 1 = hh),
        zkTerms (sh.spec.zkAirs.getD i default) sh.preRoot.isSome := by
  set k := sh.spec.zkAirs.length
  set pf := sh.proof
  rw [sum_filter]
  have e0 : ∀ i ∈ range k, (mergedCols hh ∘ fun i => (⟨pf.degreeBits[i]!, [(zeta, (pf.instances[i]!).base.random.getD #[])]⟩ : MatClaim)) i =
      if pf.degreeBits[i]! + 1 = hh then 7 else 0 := by
    intro i hi
    simp [mergedCols, colsOf, S.random i (mem_range.1 hi), logBlowup, numRandomCodewords]
  have e1 : ∀ i ∈ range k, (mergedCols hh ∘ fun i => (⟨pf.degreeBits[i]!, [(zeta, pf.instances[i]!.base.traceLocal),
        (nextPoint (pf.degreeBits[i]! - 1) zeta, pf.instances[i]!.base.traceNext.getD #[])]⟩ :
        MatClaim)) i =
      if pf.degreeBits[i]! + 1 = hh then 2 * ((sh.spec.zkAirs.getD i default).mainWidth + 4)
      else 0 := by
    intro i hi
    have hi' := mem_range.1 hi
    simp only [Function.comp, mergedCols, colsOf, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, S.local_ i hi', S.next i hi', logBlowup, List.length_cons, List.length_nil,
      numRandomCodewords]
    split_ifs <;> ring
  have e2 : ∀ i ∈ range k, (List.map (mergedCols hh ∘ fun ch => (⟨pf.degreeBits[i]!, [(zeta, ch)]⟩ : MatClaim)) pf.instances[i]!.base.quotientChunks.toList).sum =
      if pf.degreeBits[i]! + 1 = hh then 7 * zkNumChunks else 0 := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [sum_chunks_zk _ (S.chunk3 i hi'), S.chunks i hi']
    rfl
  have e3 : ∀ i ∈ range k, (if ((sh.spec.zkAirs.getD i default).preWidth != 0) = true then
      (mergedCols hh ∘ fun i => (⟨pf.degreeBits[i]!, [(zeta, pf.instances[i]!.base.preprocessedLocal.getD #[]),
            (nextPoint (pf.degreeBits[i]! - 1) zeta,
              pf.instances[i]!.base.preprocessedNext.getD #[])]⟩ : MatClaim)) i else 0) =
      if pf.degreeBits[i]! + 1 = hh ∧ (sh.spec.zkAirs.getD i default).preWidth ≠ 0 then
        2 * ((sh.spec.zkAirs.getD i default).preWidth + 4) else 0 := by
    intro i hi
    have hi' := mem_range.1 hi
    by_cases hp : (sh.spec.zkAirs.getD i default).preWidth = 0
    · rw [ite_eq_right (by rw [hp]; decide), ite_eq_right (fun h => h.2 hp)]
    · rw [ite_eq_left (by simpa using hp)]
      simp only [Function.comp, mergedCols, colsOf, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, S.preL i hi', S.preN i hi', logBlowup, List.length_cons, List.length_nil,
        numRandomCodewords]
      by_cases hd : pf.degreeBits[i]! + 1 = hh
      · rw [ite_eq_left hd, ite_eq_left ⟨hd, hp⟩]; ring
      · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.1)]
  have e4 : ∀ i ∈ range k, (mergedCols hh ∘ fun i => (⟨pf.degreeBits[i]!, [(zeta, pf.instances[i]!.permutationLocal),
        (nextPoint (pf.degreeBits[i]! - 1) zeta, pf.instances[i]!.permutationNext)]⟩ :
        MatClaim)) i =
      if pf.degreeBits[i]! + 1 = hh then 2 * (permWidth (sh.spec.zkAirs.getD i default) + 4)
      else 0 := by
    intro i hi
    have hi' := mem_range.1 hi
    simp only [Function.comp, mergedCols, colsOf, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, S.permL i hi', S.permN i hi', logBlowup, List.length_cons, List.length_nil,
      numRandomCodewords]
    split_ifs <;> ring
  cases hpre : sh.preRoot with
  | none =>
    simp only [zkOpeningClaims, hpre, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, List.cons_append, List.map_append, List.sum_append, List.map_flatMap,
      sum_flatMap', List.map_map]
    rw [list_sum_range, list_sum_range, list_sum_range, list_sum_range]
    rw [sum_congr rfl e0, sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e4,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [zkTerms, Option.isSome_none, Bool.false_eq_true, false_and, ite_false]
    split_ifs <;> ring
  | some r =>
    simp only [zkOpeningClaims, hpre, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, List.cons_append, List.map_append, List.sum_append, List.map_flatMap,
      sum_flatMap', List.map_map]
    rw [sum_filter_list, list_sum_range, list_sum_range, list_sum_range, list_sum_range,
      list_sum_range]
    rw [sum_congr rfl e0, sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, sum_congr rfl e4,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [zkTerms, Option.isSome_some, true_and]
    split_ifs <;> simp_all <;> ring

/-- **The merged term count of each height** of a ZK shard's PCS check. -/
theorem card_termsAt_zk {inputDb : ℕ} (sh : ZkShard) (zeta : EF3)
    (S : ZkShapeSizes inputDb sh.spec sh.proof) {rounds : List RoundClaim}
    (hm : mergeHidden (zkOpeningClaims sh zeta) sh.proof.hiddenOpenings = some rounds) (hh : ℕ) :
    (termsAt rounds hh).length =
      ∑ i ∈ (range sh.spec.zkAirs.length).filter (fun i => sh.proof.degreeBits[i]! + 1 = hh),
        zkTerms (sh.spec.zkAirs.getD i default) sh.preRoot.isSome := by
  obtain ⟨hM, rfl⟩ := mergeHidden_eq hm
  rw [length_termsAt_merge hM (hidSize_of_shape S.hidden)]
  exact flat_count_zk sh zeta S hh

/-! ## The total number of terms (the F count) and the batching budget -/

theorem zkTerms_le_true (a : Air) (pre : Bool) : zkTerms a pre ≤ zkTerms a true := by
  unfold zkTerms
  split_ifs <;> simp_all

/-- The per-table counts: `99, 97, 123, 111, 73` (shard 0) and `89, 115, 103, 73`. -/
theorem zkTerms_tables :
    (zkShardAirs true).map (zkTerms · true) = [99, 97, 123, 111, 73] ∧
      (zkShardAirs false).map (zkTerms · true) = [89, 115, 103, 73] := by
  decide

/-- **The F count**: `503` terms in shard 0, `380` in every other shard. -/
theorem sum_zkTerms_tables (w : Bool) :
    ∑ i ∈ range (zkShardAirs w).length, zkTerms ((zkShardAirs w).getD i default) true =
      if w then 503 else 380 := by
  rw [← list_sum_range, sum_range_getD (zkShardAirs w) (zkTerms · true)]
  cases w
  · rw [zkTerms_tables.2]; rfl
  · rw [zkTerms_tables.1]; rfl

/-- **At most `503` terms in shard 0 and `380` elsewhere.** -/
theorem sum_termsAt_zk_le {inputDb : ℕ} (sh : ZkShard) (zeta : EF3)
    (S : ZkShapeSizes inputDb sh.spec sh.proof) {rounds : List RoundClaim}
    (hm : mergeHidden (zkOpeningClaims sh zeta) sh.proof.hiddenOpenings = some rounds)
    (H : Finset ℕ) :
    ∑ h ∈ H, (termsAt rounds h).length ≤ if sh.spec.withInput then 503 else 380 := by
  simp only [card_termsAt_zk sh zeta S hm]
  set t := fun (i : ℕ) => zkTerms (sh.spec.zkAirs.getD i default) sh.preRoot.isSome
  set g := fun (i : ℕ) => sh.proof.degreeBits[i]! + 1
  have h1 : ∑ h ∈ H, ∑ i ∈ (range sh.spec.zkAirs.length).filter (fun i => g i = h), t i =
      ∑ i ∈ (range sh.spec.zkAirs.length).filter (fun i => g i ∈ H), t i := by
    rw [← sum_fiberwise_of_maps_to (s := (range sh.spec.zkAirs.length).filter (fun i => g i ∈ H))
      (t := H) (g := g) (fun i hi => (mem_filter.1 hi).2)]
    refine sum_congr rfl fun h hh => ?_
    rw [filter_filter]
    exact sum_congr (filter_congr fun i _ => ⟨fun h' => ⟨h' ▸ hh, h'⟩, fun h' => h'.2⟩) fun _ _ => rfl
  rw [h1]
  refine (sum_le_sum_of_subset (filter_subset _ _)).trans ?_
  refine (sum_le_sum fun i _ => zkTerms_le_true _ _).trans ?_
  rw [ZkShardSpec.zkAirs, sum_zkTerms_tables]

/-! ## The `503` budget lemmas -/

/-- The ZK batching numerator of shard 0 at `F = 503` (heights `≤ 33`). -/
theorem friBatch_budget_K3_503 : 2 * 503 * 2 ^ 33 * 2 ^ 140 ≤ Fintype.card K3 :=
  friBatch_budget_K3 (by norm_num)

/-- The ZK batching bad set of shard 0 within `|K3| · 2^-140` (`F = 503`). -/
theorem alphaBadSet_budget_K3_503 (o : Openings K3) (s : K3) (H : Finset ℕ)
    (hH : ∀ h ∈ H, h ≤ 33) (hm : ∑ h ∈ H, o.m h ≤ 503) :
    (o.alphaBadSet s H).card * 2 ^ 140 ≤ Fintype.card K3 :=
  alphaBadSet_budget_K3_of o s H hH hm friBatch_budget_K3_503

/-- **FRI batching, shard 0** (`F = 503`): within the guard `2^-134`. -/
theorem friBatch_guard_zk_503 : 2 * 503 * 2 ^ 33 * 2 ^ 134 ≤ Fintype.card K3 :=
  Verifier.V4.Ipm.mul_two_pow_134_le friBatch_budget_K3_503

/-! ## Heights -/

/-- Every matrix of a ZK shard's claims has the extended log-size of one of its instances. -/
theorem logSize_zkOpeningClaims {sh : ZkShard} {zeta : EF3} {mat : MatClaim}
    (hm : mat ∈ (zkOpeningClaims sh zeta).flatMap (·.mats)) :
    ∃ i < sh.spec.zkAirs.length, mat.logSize = sh.proof.degreeBits[i]! := by
  unfold zkOpeningClaims at hm
  cases hpre : sh.preRoot
  · simp only [hpre, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.cons_append, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_filter] at hm
    rcases hm with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, ch, -, rfl⟩ | ⟨i, hi, rfl⟩
    all_goals exact ⟨i, hi, rfl⟩
  · simp only [hpre, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.cons_append, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_filter] at hm
    rcases hm with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, ch, -, rfl⟩ | ⟨i, ⟨hi, -⟩, rfl⟩ |
      ⟨i, hi, rfl⟩
    all_goals exact ⟨i, hi, rfl⟩

/-- The merged claims have the matrices (log-sizes) of the claims. -/
theorem mem_merge_mats {rounds : List RoundClaim} {h : HiddenOpenings} {mat : MatClaim}
    (hm : mat ∈ ((rounds.zip h.toList).map fun p => mergeRnd p.1 p.2).flatMap (·.mats)) :
    ∃ mat₀ ∈ rounds.flatMap (·.mats), mat.logSize = mat₀.logSize := by
  simp only [List.flatMap_map, List.mem_flatMap, mergeRnd, List.mem_map] at hm
  obtain ⟨p, hp, q, hq, rfl⟩ := hm
  exact ⟨q.1, List.mem_flatMap.2 ⟨p.1, mem_of_mem_zip_left hp, mem_of_mem_zip_left hq⟩, rfl⟩

end Verifier.V4.ZkPcs
