import Verifier.V4.Proof.Pcs.Sound

/-!
# The opening claims of one v4 batch (shard), under `shapeOK`

`openingClaims sh zeta` (`V4/Exec/Verify.lean`) has four commitments — main, quotient chunks,
preprocessed, permutation — with one matrix per instance (per quotient chunk; per instance
with preprocessed columns), opened at `ζ` and `ω·ζ` (`ζ` only for the chunks), over the
shard's `k = |sh.spec.airs|` instances (`k = 5` for shard 0, `4` otherwise).  Under `shapeOK`:

* `shapeSizes_of`: the widths of every claimed row (`ShapeSizes`);
* `card_termsAt_openingClaims`: the number of (column, point) terms of LDE height `h` is
  `Σ_{i < k, db_i + 1 = h} friTerms3 (airs i)` with
  `friTerms3 a = 2·mainWidth + 3·#chunks + 2·preWidth + 2·permWidth` (each quotient chunk is
  three base coordinates opened at `ζ`, and `permWidth a = 3·(#lookups + 1)`);
* `sum_termsAt_le`: at most `360` terms in all (`friTerms3 ≤ 72` for each of the AIRs; in fact
  `friTerms3` is `25, 38, 52, 46, 19` for input, derived, hint, conflict, range, so `180` in
  all for shard 0 and fewer for the others);
* `alpha_budget_v4`: hence the batching bad set is within `|K3| · 2^-140`;
* `openingClaims_ne`: some matrix is opened; `maxHeight_le`: every opened height is `≤ 33`.
-/

namespace Verifier.V4.Pcs

open Verifier.Fri Verifier.V4.Fri Finset Soundness.Model

/-! ## The widths `shapeOK` fixes -/

/-- The widths of the claimed rows of a shard, as `shapeOK` checks them. -/
structure ShapeSizes (s : ShardSpec) (pf : BatchProof) : Prop where
  inst : pf.instances.size = s.airs.length
  db_size : pf.degreeBits.size = s.airs.length
  db_le : ∀ i < s.airs.length, pf.degreeBits[i]! ≤ 32
  local_ : ∀ i < s.airs.length,
    (pf.instances[i]!).base.traceLocal.size = (s.airs.getD i default).mainWidth
  next : ∀ i < s.airs.length,
    ((pf.instances[i]!).base.traceNext.getD #[]).size = (s.airs.getD i default).mainWidth
  chunks : ∀ i < s.airs.length,
    (pf.instances[i]!).base.quotientChunks.size = numChunks (s.airs.getD i default)
  chunk3 : ∀ i < s.airs.length, ∀ ch ∈ (pf.instances[i]!).base.quotientChunks, ch.size = 3
  preL : ∀ i < s.airs.length,
    ((pf.instances[i]!).base.preprocessedLocal.getD #[]).size = (s.airs.getD i default).preWidth
  preN : ∀ i < s.airs.length,
    ((pf.instances[i]!).base.preprocessedNext.getD #[]).size = (s.airs.getD i default).preWidth
  permL : ∀ i < s.airs.length,
    (pf.instances[i]!).permutationLocal.size = permWidth (s.airs.getD i default)
  permN : ∀ i < s.airs.length,
    (pf.instances[i]!).permutationNext.size = permWidth (s.airs.getD i default)

theorem optLen_eq (o : Option (Array EF3)) : optLen o = (o.getD #[]).size := by
  cases o <;> rfl

theorem shapeSizes_of {cnf : Cnf} {s : ShardSpec} {pf : BatchProof}
    (h : shapeOK cnf s pf = true) : ShapeSizes s pf := by
  simp only [shapeOK, shapeOKDb, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Array.all_eq_true, and_assoc] at h
  obtain ⟨hdb, hinst, -, -, -, hle, -, -, -, -, h12⟩ := h
  have H := fun i (hi : i < s.airs.length) => h12 i hi
  refine ⟨hinst, hdb, fun i hi => ?_, fun i hi => (H i hi).2.1, fun i hi => ?_,
    fun i hi => (H i hi).2.2.2.2.1, fun i hi ch hch => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => (H i hi).2.2.2.2.2.2.2.2.1, fun i hi => (H i hi).2.2.2.2.2.2.2.2.2⟩
  · have hi' : i < pf.degreeBits.size := by rw [hdb]; exact hi
    rw [getElem!_pos pf.degreeBits i hi']
    exact hle i hi'
  · rw [← optLen_eq]; exact (H i hi).2.2.2.1
  · obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hch
    simpa using (H i hi).2.2.2.2.2.1 k hk
  · have := (H i hi).2.2.2.2.2.2.1
    rw [← optLen_eq]
    split_ifs at this with hp
    · simp only [Bool.and_eq_true, beq_iff_eq] at this; rw [hp]; exact this.1
    · simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  · have := (H i hi).2.2.2.2.2.2.1
    rw [← optLen_eq]
    split_ifs at this with hp
    · simp only [Bool.and_eq_true, beq_iff_eq] at this; rw [hp]; exact this.2
    · simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2

/-! ## Counting terms -/

/-- The number of (column, point) terms of a matrix. -/
def colsOf (mat : MatClaim) : ℕ := (mat.points.map (·.2.size)).sum

theorem length_matTerms (a b : ℕ) (mat : MatClaim) : (matTerms a b mat).length = colsOf mat := by
  simp [matTerms, colsOf, List.length_flatMap]

theorem filter_matTerms (a b : ℕ) (mat : MatClaim) (h : ℕ) :
    ((matTerms a b mat).filter (·.lh == h)).length =
      if mat.logSize + logBlowup = h then colsOf mat else 0 := by
  split_ifs with hh
  · rw [List.filter_eq_self.2 (fun t ht => by simp [matTerms_lh ht, hh]), length_matTerms]
  · rw [List.filter_eq_nil_iff.2 (fun t ht => by simp [matTerms_lh ht, hh])]; rfl

theorem sum_flatMap' {α : Type} (l : List α) (g : α → List ℕ) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_range_getD {α : Type} [Inhabited α] (l : List α) (g : α → ℕ) :
    ((List.range l.length).map fun a => g (l.getD a default)).sum = (l.map g).sum := by
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_eq_getElem_list (by simpa using h1)]

/-- **The number of terms of height `h`**: the columns of the matrices of height `h`. -/
theorem length_termsAt (rounds : List RoundClaim) (h : ℕ) :
    (termsAt rounds h).length = ((rounds.flatMap (·.mats)).map fun mat =>
      if mat.logSize + logBlowup = h then colsOf mat else 0).sum := by
  rw [termsAt, termList, List.filter_flatMap, List.length_flatMap, List.map_flatMap,
    sum_flatMap']
  simp only [roundTerms, List.filter_flatMap, List.length_flatMap, filter_matTerms]
  rw [sum_range_getD rounds (fun rnd => ((List.range rnd.mats.length).map fun b =>
    if (rnd.mats.getD b default).logSize + logBlowup = h then colsOf (rnd.mats.getD b default)
    else 0).sum)]
  congr 1
  apply List.map_congr_left
  intro rnd _
  exact sum_range_getD rnd.mats (fun mat => if mat.logSize + logBlowup = h then colsOf mat else 0)

theorem list_sum_range (n : ℕ) (g : ℕ → ℕ) : ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem sum_chunks (chunks : Array (Array EF3)) (hc : ∀ ch ∈ chunks, ch.size = 3) (d hh : ℕ)
    (zeta : EF3) :
    (chunks.toList.map ((fun mat : MatClaim =>
      if mat.logSize + logBlowup = hh then colsOf mat else 0) ∘
      fun ch => (⟨d, [(zeta, ch)]⟩ : MatClaim))).sum =
      if d + logBlowup = hh then 3 * chunks.size else 0 := by
  have : ∀ ch ∈ chunks.toList, ((fun mat : MatClaim =>
      if mat.logSize + logBlowup = hh then colsOf mat else 0) ∘
      fun ch => (⟨d, [(zeta, ch)]⟩ : MatClaim)) ch = if d + logBlowup = hh then 3 else 0 := by
    intro ch hch
    simp [colsOf, hc ch (Array.mem_toList_iff.1 hch)]
  rw [List.map_congr_left this, List.map_const', List.sum_replicate, Array.length_toList]
  split_ifs <;> simp [mul_comm]

/-- The number of (column, point) terms of an instance of AIR `a`: main and permutation
columns at `ζ` and `ω·ζ`, preprocessed columns at both, and the three coordinates of each
quotient chunk at `ζ`. -/
def friTerms3 (a : Air) : ℕ :=
  2 * a.mainWidth + 3 * numChunks a + 2 * a.preWidth + 2 * permWidth a

theorem sum_filter_list {α : Type} (l : List α) (p : α → Bool) (g : α → ℕ) :
    ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases hp : p x <;> simp [hp, ih]

/-- **The terms of each height** of a shard's opening claims are the `friTerms3` of the
instances of that height. -/
theorem card_termsAt_openingClaims {cnf : Cnf} (sh : Shard) (zeta : EF3)
    (hS : shapeOK cnf sh.spec sh.proof = true) (hh : ℕ) :
    (termsAt (openingClaims sh zeta) hh).length =
      ∑ i ∈ (range sh.spec.airs.length).filter (fun i => sh.proof.degreeBits[i]! + 1 = hh),
        friTerms3 (sh.spec.airs.getD i default) := by
  have S := shapeSizes_of hS
  set k := sh.spec.airs.length
  set pf := sh.proof
  rw [length_termsAt, sum_filter]
  simp only [openingClaims, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.sum_append, List.map_flatMap, sum_flatMap', List.map_map]
  rw [sum_filter_list, list_sum_range, list_sum_range, list_sum_range, list_sum_range]
  have e1 : ∀ i ∈ range k, ((fun mat : MatClaim => if mat.logSize + logBlowup = hh then colsOf mat
      else 0) ∘ fun i => ({ logSize := pf.degreeBits[i]!, points := [(zeta, pf.instances[i]!.base.traceLocal),
        (nextPoint pf.degreeBits[i]! zeta, pf.instances[i]!.base.traceNext.getD #[])] } : MatClaim)) i =
      if pf.degreeBits[i]! + 1 = hh then 2 * (sh.spec.airs.getD i default).mainWidth else 0 := by
    intro i hi
    have hi' := mem_range.1 hi
    simp only [Function.comp, colsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      S.local_ i hi', S.next i hi', logBlowup]
    split_ifs <;> ring
  have e2 : ∀ i ∈ range k, (List.map ((fun mat : MatClaim => if mat.logSize + logBlowup = hh
      then colsOf mat else 0) ∘ fun ch => ({ logSize := pf.degreeBits[i]!, points := [(zeta, ch)] } :
        MatClaim)) pf.instances[i]!.base.quotientChunks.toList).sum =
      if pf.degreeBits[i]! + 1 = hh then 3 * numChunks (sh.spec.airs.getD i default) else 0 := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [sum_chunks _ (S.chunk3 i hi'), S.chunks i hi']; rfl
  have e3 : ∀ i ∈ range k, (if ((sh.spec.airs.getD i default).preWidth != 0) = true then
      ((fun mat : MatClaim => if mat.logSize + logBlowup = hh then colsOf mat else 0) ∘
        fun i => ({ logSize := pf.degreeBits[i]!, points :=
          [(zeta, pf.instances[i]!.base.preprocessedLocal.getD #[]),
            (nextPoint pf.degreeBits[i]! zeta, pf.instances[i]!.base.preprocessedNext.getD #[])] } :
          MatClaim)) i else 0) =
      if pf.degreeBits[i]! + 1 = hh then 2 * (sh.spec.airs.getD i default).preWidth else 0 := by
    intro i hi
    have hi' := mem_range.1 hi
    by_cases hp : (sh.spec.airs.getD i default).preWidth = 0
    · rw [ite_eq_right (by rw [hp]; decide), hp]; simp
    · rw [ite_eq_left (by simpa using hp)]
      simp only [Function.comp, colsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        S.preL i hi', S.preN i hi', logBlowup]
      split_ifs <;> ring
  have e4 : ∀ i ∈ range k, ((fun mat : MatClaim => if mat.logSize + logBlowup = hh then colsOf mat
      else 0) ∘ fun i => ({ logSize := pf.degreeBits[i]!, points := [(zeta, pf.instances[i]!.permutationLocal),
        (nextPoint pf.degreeBits[i]! zeta, pf.instances[i]!.permutationNext)] } : MatClaim)) i =
      if pf.degreeBits[i]! + 1 = hh then 2 * permWidth (sh.spec.airs.getD i default) else 0 := by
    intro i hi
    have hi' := mem_range.1 hi
    simp only [Function.comp, colsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      S.permL i hi', S.permN i hi', logBlowup]
    split_ifs <;> ring
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, sum_congr rfl e4, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [friTerms3]
  split_ifs <;> ring

end Verifier.V4.Pcs

namespace Verifier.V4.Pcs

open Verifier.Fri Verifier.V4.Fri Finset Soundness.Model

/-! ## The total number of terms and the batching budget -/

theorem friTerms3_le : ∀ a ∈ allAirs, friTerms3 a ≤ 72 := by
  decide

theorem mem_allAirs_of_shard (s : ShardSpec) {i : ℕ} (hi : i < s.airs.length) :
    s.airs.getD i default ∈ allAirs := by
  have hsub : ∀ a ∈ s.airs, a ∈ allAirs := by
    intro a ha
    unfold ShardSpec.airs shardAirs at ha
    split_ifs at ha
    · exact ha
    · exact List.mem_of_mem_drop ha
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hsub _ (List.getElem_mem hi)

theorem length_shard_airs_le (s : ShardSpec) : s.airs.length ≤ 5 := by
  unfold ShardSpec.airs shardAirs
  split_ifs <;> simp [allAirs]

theorem length_shard_airs_pos (s : ShardSpec) : 0 < s.airs.length := by
  unfold ShardSpec.airs shardAirs
  split_ifs <;> simp [allAirs]

/-- **At most `360` terms in all** (at most `5` instances, at most `72` terms each). -/
theorem sum_termsAt_le {cnf : Cnf} (sh : Shard) (zeta : EF3)
    (hS : shapeOK cnf sh.spec sh.proof = true) (H : Finset ℕ) :
    ∑ h ∈ H, (termsAt (openingClaims sh zeta) h).length ≤ 360 := by
  simp only [card_termsAt_openingClaims sh zeta hS]
  set t := fun (i : ℕ) => friTerms3 (sh.spec.airs.getD i default)
  set g := fun (i : ℕ) => sh.proof.degreeBits[i]! + 1
  have h1 : ∑ h ∈ H, ∑ i ∈ (range sh.spec.airs.length).filter (fun i => g i = h), t i =
      ∑ i ∈ (range sh.spec.airs.length).filter (fun i => g i ∈ H), t i := by
    rw [← sum_fiberwise_of_maps_to (s := (range sh.spec.airs.length).filter (fun i => g i ∈ H))
      (t := H) (g := g) (fun i hi => (mem_filter.1 hi).2)]
    refine sum_congr rfl fun h hh => ?_
    rw [filter_filter]
    exact sum_congr (filter_congr fun i _ => ⟨fun h' => ⟨h' ▸ hh, h'⟩, fun h' => h'.2⟩) fun _ _ => rfl
  rw [h1]
  refine (sum_le_sum_of_subset (filter_subset _ _)).trans ?_
  calc ∑ i ∈ range sh.spec.airs.length, t i ≤ ∑ _i ∈ range sh.spec.airs.length, 72 :=
        sum_le_sum fun i hi => friTerms3_le _ (mem_allAirs_of_shard _ (mem_range.1 hi))
    _ ≤ 360 := by
        simp only [sum_const, card_range, smul_eq_mul]
        have := length_shard_airs_le sh.spec
        omega

/-- **The batching bad set of a shard's PCS check is within `|K3| · 2^-140`.** -/
theorem alpha_budget_v4 {cnf : Cnf} (sh : Shard) (zeta : EF3)
    (hS : shapeOK cnf sh.spec sh.proof = true) (C : Committed)
    (h32 : maxHeight (openingClaims sh zeta) ≤ 32) :
    ((openingsOf (openingClaims sh zeta) C).alphaBadSet (ι3 7)
      (heightsOf (openingClaims sh zeta))).card * 2 ^ 140 ≤ Fintype.card K3 := by
  refine alphaBadSet_budget_K3 _ _ _ (fun h hh => ?_) ?_
  · obtain ⟨rnd, hr, mat, hm, rfl⟩ := mem_heightsOf.1 hh
    have := le_maxHeight hr hm
    omega
  · exact (sum_termsAt_le sh zeta hS _).trans (by norm_num)

/-! ## Heights -/

theorem foldl_max_le (l : List ℕ) {a M : ℕ} (ha : a ≤ M) (hl : ∀ x ∈ l, x ≤ M) :
    l.foldl max a ≤ M := by
  induction l generalizing a with
  | nil => exact ha
  | cons y l ih =>
    exact ih (max_le ha (hl y List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem _ hx)

/-- Every matrix of a shard's opening claims has the log-height of one of its instances. -/
theorem logSize_openingClaims {sh : Shard} {zeta : EF3} {mat : MatClaim}
    (hm : mat ∈ (openingClaims sh zeta).flatMap (·.mats)) :
    ∃ i < sh.spec.airs.length, mat.logSize = sh.proof.degreeBits[i]! := by
  simp only [openingClaims, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_map, List.mem_flatMap, List.mem_range, List.mem_filter] at hm
  rcases hm with ⟨i, hi, rfl⟩ | ⟨i, hi, ch, -, rfl⟩ | ⟨i, ⟨hi, -⟩, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨i, hi, rfl⟩
  · exact ⟨i, hi, rfl⟩
  · exact ⟨i, hi, rfl⟩
  · exact ⟨i, hi, rfl⟩

/-- Some matrix is opened. -/
theorem openingClaims_ne (sh : Shard) (zeta : EF3) :
    (!(openingClaims sh zeta).all (·.mats.isEmpty)) = true := by
  have hk := length_shard_airs_pos sh.spec
  obtain ⟨k, hk'⟩ : ∃ k, sh.spec.airs.length = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hk).symm⟩
  simp [openingClaims, hk', List.range_succ]

end Verifier.V4.Pcs
