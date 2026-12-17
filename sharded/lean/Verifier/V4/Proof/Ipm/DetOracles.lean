import Verifier.V4.Proof.Ipm.DetDefs

/-!
# Det step: the canonical decodings are the ideal PCS's polynomials (`opens_oraclesOf`,
`preHonest_oraclesOf`)

No trace, no hashing.  When a shard's PCS object is `Close`
(the second outcome of `pcs_sound_v4`), the committed polynomial of each claimed column
(`colPoly`, `Pcs/ColPoly.lean`) has degree `≤ 2^{h−1}` and agrees with the column on more than
`3/4` of `7·H_h` (`colPoly_agree`), so it is the column's canonical decoding (`decCol`,
`Data.lean`) by unique decoding (`decodes_unique`, `decCol_eq` —
two such polynomials agree on more than `2^{h−1}` points).  Hence the canonical decodings
`oraclesOf C w db` open to the claimed values (`colPoly_eval`) and, with honest preprocessed rows,
interpolate the skeletons (`honest_col`): `opens_oraclesOf`,
`preHonest_oraclesOf`.  The shard's matrix positions are those of `Pcs/Ideal.lean`
(`oc_getD_mats_*`, `preIdx`/`preIdxPos` — equal to `preIdxW`/`prePosW` since
`sh.spec.airs = shardAirs sh.spec.withInput`; quotient chunks: `qIdx w i ch` is the position of
chunk `ch` of instance `i` in `oc_getD_mats_quot` (`qIdx_spec`), rather than
`quotIdx`, which is a chosen index; `oc_height_mem`, `oc_height_le`, `shape_pre`).  Heights:
`db i + 1` with `logBlowup = 1`, `sh.shape.db = sh.db = degreeBits[i]!`.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Verifier.Fri Soundness.Model
open Polynomial Verifier.V4.Fri

/-! ## Unique decoding -/

/-- **Unique decoding.** -/
theorem decodes_unique {f : K3 → K3} {h : ℕ} {G G' : Fp[X]} (h1 : 1 ≤ h) (hG : Decodes f h G)
    (hG' : Decodes f h G') : G = G' := by
  classical
  obtain ⟨hd, T, hT, hTc, hTa⟩ := hG
  obtain ⟨hd', T', hT', hTc', hTa'⟩ := hG'
  have hcardU : (T ∪ T').card ≤ 2 ^ h :=
    (Finset.card_le_card (Finset.union_subset hT hT')).trans (card_dom_le h)
  have hI := Finset.card_union_add_card_inter T T'
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hbig : 2 ^ (h - 1) < (T ∩ T').card := by omega
  apply Polynomial.map_injective ι3 ι3_injective
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq (G.map ι3) (G'.map ι3)
    (ι := (T ∩ T' : Finset K3)) (f := fun y => ι3 7 * y.1) ?_ ?_ ?_
  · intro a b hab
    exact Subtype.ext (mul_left_cancel₀ seven_ne_zero_K3 hab)
  · intro y
    have hy := Finset.mem_inter.1 y.2
    rw [← hTa y.1 hy.1, ← hTa' y.1 hy.2]
  · rw [Polynomial.natDegree_map, Polynomial.natDegree_map, Fintype.card_coe]
    exact lt_of_le_of_lt (max_le hd hd') hbig

/-- Any decoding polynomial is the canonical one. -/
theorem decCol_eq {f : K3 → K3} {h : ℕ} {G : Fp[X]} (h1 : 1 ≤ h) (hG : Decodes f h G) :
    decCol f h = G := by
  have hx : ∃ G, Decodes f h G := ⟨G, hG⟩
  unfold decCol
  rw [dite_eq_left hx]
  exact decodes_unique h1 hx.choose_spec hG

/-! ## The quotient-chunk positions -/

theorem length_flatMap_range₀ {β : Type} (g : ℕ → List β) (n : ℕ) :
    ((List.range n).flatMap g).length = ∑ j ∈ Finset.range n, (g j).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih,
      Finset.sum_range_succ]; simp

theorem getD_flatMap_range₀ {β : Type} (g : ℕ → List β) (d : β) :
    ∀ n i ch, i < n → ch < (g i).length →
      ((List.range n).flatMap g).getD ((∑ j ∈ Finset.range i, (g j).length) + ch) d =
        (g i).getD ch d := by
  intro n
  induction n with
  | zero => intro i ch hi; omega
  | succ n ih =>
    intro i ch hi hch
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge i n with h | h
    · have hlt : (∑ j ∈ Finset.range i, (g j).length) + ch <
          ((List.range n).flatMap g).length := by
        rw [length_flatMap_range₀]
        have := Finset.sum_range_succ (fun j => (g j).length) i
        have h2 : ∑ j ∈ Finset.range (i + 1), (g j).length ≤ ∑ j ∈ Finset.range n, (g j).length :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact ih i ch h hch
    · obtain rfl : i = n := by omega
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [length_flatMap_range₀]; omega),
        length_flatMap_range₀, Nat.add_sub_cancel_left]
      simp [List.getD_eq_getElem?_getD]

/-- The quotient chunk `ch` of instance `i` is matrix `qIdx w i ch` of the quotient
commitment. -/
theorem qIdx_spec {cnf : Cnf} (sh : Shard) (zeta : EF3) (hS : shapeOK cnf sh.spec sh.proof = true)
    {i ch : ℕ} (hi : i < sh.spec.airs.length) (hch : ch < numChunks (sh.spec.airs.getD i default)) :
    qIdx sh.spec.withInput i ch < ((openingClaims sh zeta).getD 1 default).mats.length ∧
      ((openingClaims sh zeta).getD 1 default).mats.getD (qIdx sh.spec.withInput i ch) default =
        ⟨sh.proof.degreeBits[i]!,
          [(zeta, (sh.proof.instances[i]!).base.quotientChunks.getD ch #[])]⟩ := by
  have S := shapeSizes_of hS
  rw [oc_getD_mats_quot]
  set g : ℕ → List MatClaim := fun j =>
    (sh.proof.instances[j]!).base.quotientChunks.toList.map fun ch =>
      (⟨sh.proof.degreeBits[j]!, [(zeta, ch)]⟩ : MatClaim)
  have hlen : ∀ j < sh.spec.airs.length, (g j).length = numChunks (sh.spec.airs.getD j default) := by
    intro j hj; simp [g, S.chunks j hj]
  have hq : qIdx sh.spec.withInput i ch = (∑ j ∈ Finset.range i, (g j).length) + ch := by
    unfold qIdx
    congr 1
    exact Finset.sum_congr rfl fun j hj =>
      (hlen j (by have := Finset.mem_range.1 hj; omega)).symm
  have hchi : ch < (g i).length := by rw [hlen i hi]; exact hch
  refine ⟨?_, ?_⟩
  · rw [hq, length_flatMap_range₀]
    have := Finset.sum_range_succ (fun j => (g j).length) i
    have h2 : ∑ j ∈ Finset.range (i + 1), (g j).length ≤
        ∑ j ∈ Finset.range sh.spec.airs.length, (g j).length :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hi)
    omega
  · rw [hq, getD_flatMap_range₀ g default _ i ch hi hchi]
    have hch' : ch < (sh.proof.instances[i]!).base.quotientChunks.size := by
      rw [S.chunks i hi]; exact hch
    simp only [g, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem hch', Option.map_some, Option.getD_some]
    rw [getD_eq_getElem_arr hch']

/-! ## The canonical decodings are `colPoly` -/

section Close

variable {sh : Shard} {zeta : EF3} (f : S12 → S12) (c : Challenger) (C : Committed)

theorem dec_eq_colPoly
    (hclose : Close (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C))
    {h : ℕ} (hh : h ∈ heightsOf (openingClaims sh zeta)) (h1 : 1 ≤ h) (h32 : h ≤ 32) {t : Term}
    (ht : t ∈ termsAt (openingClaims sh zeta) h) :
    decCol (colFun (C.input t.a t.b) h t.c) h =
      colPoly (openingClaims sh zeta) C
        (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C) h t.a t.b t.c :=
  decCol_eq h1 ⟨colPoly_natDegree _ _ _ _, colPoly_agree rfl rfl hclose hh h1 h32 ht⟩

theorem dec_eval
    (hclose : Close (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C))
    {h : ℕ} (hh : h ∈ heightsOf (openingClaims sh zeta)) (h1 : 1 ≤ h) (h32 : h ≤ 32) {t : Term}
    (ht : t ∈ termsAt (openingClaims sh zeta) h) :
    ((decCol (colFun (C.input t.a t.b) h t.c) h).map ι3).eval t.z.toK3 = t.v.toK3 := by
  rw [dec_eq_colPoly f c C hclose hh h1 h32 ht]
  exact colPoly_eval rfl rfl hclose hh h1 h32 ht

end Close

/-- **The canonical decodings open to the claimed values.** -/
theorem opens_oraclesOf {cnf : Cnf} {sh : Shard} {zeta : EF3}
    (hS : shapeOK cnf sh.spec sh.proof = true) (f : S12 → S12) (c : Challenger) (C : Committed)
    (h32 : maxHeight (openingClaims sh zeta) ≤ 32)
    (hclose : Close (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C)) :
    Opens sh zeta (oraclesOf C sh.spec.withInput sh.shape.db) := by
  set pf := sh.proof
  set OC := openingClaims sh zeta with hOC
  have S := shapeSizes_of hS
  have hev : ∀ i < sh.spec.airs.length, ∀ {t : Term},
      t ∈ termsAt OC (pf.degreeBits[i]! + logBlowup) →
      ((decCol (colFun (C.input t.a t.b) (pf.degreeBits[i]! + logBlowup) t.c)
        (pf.degreeBits[i]! + logBlowup)).map ι3).eval t.z.toK3 = t.v.toK3 := fun i hi t ht =>
    dec_eval f c C hclose (oc_height_mem sh zeta hi) (by simp [logBlowup])
      (oc_height_le sh zeta h32 hi) ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- main
    intro i hi c hc
    change i < sh.spec.airs.length at hi
    have hmat := getD_map_range' (n := sh.spec.airs.length) (fun i =>
      (⟨pf.degreeBits[i]!, [(zeta, (pf.instances[i]!).base.traceLocal),
        (nextPoint pf.degreeBits[i]! zeta, (pf.instances[i]!).base.traceNext.getD #[])]⟩ :
        MatClaim)) hi
    rw [← oc_getD_mats_main] at hmat
    have hb : i < ((OC.getD 0 default).mats).length := by rw [oc_getD_mats_main]; simpa using hi
    constructor
    · have ht := term_mem (rounds := OC) (a := 0) (by simp [OC, openingClaims]) hb hmat
        (p := (zeta, (pf.instances[i]!).base.traceLocal)) List.mem_cons_self
        (c := c) (by rw [S.local_ i hi]; exact hc)
      exact (hev i hi ht).symm
    · have ht := term_mem (rounds := OC) (a := 0) (by simp [OC, openingClaims]) hb hmat
        (p := (nextPoint pf.degreeBits[i]! zeta, (pf.instances[i]!).base.traceNext.getD #[]))
        (by simp) (c := c) (by rw [S.next i hi]; exact hc)
      have := hev i hi ht
      simp only [nextPoint_toK3] at this
      exact this.symm
  · -- preprocessed
    intro i hi c hc
    change i < sh.spec.airs.length at hi
    have hp : (sh.spec.airs.getD i default).preWidth ≠ 0 := by
      intro h0; change c < (sh.spec.airs.getD i default).preWidth at hc; omega
    obtain ⟨hb, hmat⟩ := oc_mat_pre sh zeta hi hp
    have hpos : preIdxPos sh i = prePosW sh.spec.withInput i := rfl
    constructor
    · have ht := term_mem (rounds := OC) (a := 2) (by simp [OC, openingClaims]) hb hmat
        (p := (zeta, (pf.instances[i]!).base.preprocessedLocal.getD #[])) List.mem_cons_self
        (c := c) (by rw [S.preL i hi]; exact hc)
      have := (hev i hi ht).symm
      rw [hpos] at this
      exact this
    · have ht := term_mem (rounds := OC) (a := 2) (by simp [OC, openingClaims]) hb hmat
        (p := (nextPoint pf.degreeBits[i]! zeta,
          (pf.instances[i]!).base.preprocessedNext.getD #[]))
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (c := c) (by rw [S.preN i hi]; exact hc)
      have := hev i hi ht
      simp only [nextPoint_toK3] at this
      rw [hpos] at this
      exact this.symm
  · -- permutation
    intro i hi c hc
    change i < sh.spec.airs.length at hi
    have hmat := getD_map_range' (n := sh.spec.airs.length) (fun i =>
      (⟨pf.degreeBits[i]!, [(zeta, (pf.instances[i]!).permutationLocal),
        (nextPoint pf.degreeBits[i]! zeta, (pf.instances[i]!).permutationNext)]⟩ :
        MatClaim)) hi
    rw [← oc_getD_mats_perm] at hmat
    have hb : i < ((OC.getD 3 default).mats).length := by rw [oc_getD_mats_perm]; simpa using hi
    constructor
    · have ht := term_mem (rounds := OC) (a := 3) (by simp [OC, openingClaims]) hb hmat
        (p := (zeta, (pf.instances[i]!).permutationLocal)) List.mem_cons_self
        (c := c) (by rw [S.permL i hi]; exact hc)
      exact (hev i hi ht).symm
    · have ht := term_mem (rounds := OC) (a := 3) (by simp [OC, openingClaims]) hb hmat
        (p := (nextPoint pf.degreeBits[i]! zeta, (pf.instances[i]!).permutationNext))
        (by simp) (c := c) (by rw [S.permN i hi]; exact hc)
      have := hev i hi ht
      simp only [nextPoint_toK3] at this
      exact this.symm
  · -- quotient chunks
    intro i hi ch hch k hk
    change i < sh.spec.airs.length at hi
    have hch' : ch < (pf.instances[i]!).base.quotientChunks.size := by
      rw [S.chunks i hi]; exact hch
    obtain ⟨hb, hmat⟩ := qIdx_spec sh zeta hS hi hch
    have hsz : ((pf.instances[i]!).base.quotientChunks.getD ch #[]).size = 3 := by
      apply S.chunk3 i hi
      rw [getD_eq_getElem_arr hch']; exact Array.getElem_mem hch'
    have ht := term_mem (rounds := OC) (a := 1) (by simp [OC, openingClaims]) hb hmat
      (p := (zeta, (pf.instances[i]!).base.quotientChunks.getD ch #[])) List.mem_cons_self
      (c := k) (by rw [hsz]; exact hk)
    exact (hev i hi ht).symm

/-- A preprocessed canonical decoding is the ideal PCS's polynomial. -/
theorem pre_oraclesOf_eq {cnf : Cnf} {sh : Shard} {zeta : EF3}
    (hS : shapeOK cnf sh.spec sh.proof = true) (f : S12 → S12) (c : Challenger) (C : Committed)
    (h32 : maxHeight (openingClaims sh zeta) ≤ 32)
    (hclose : Close (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C))
    {i col : ℕ} (hi : i < sh.spec.airs.length) (hc : col < (sh.spec.airs.getD i default).preWidth) :
    (oraclesOf C sh.spec.withInput sh.shape.db).pre i col =
      (idealOracles sh zeta C (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C)).pre
        i col :=
  dec_eq_colPoly f c C hclose (oc_height_mem sh zeta hi) (by simp [logBlowup])
    (oc_height_le sh zeta h32 hi) (oc_pre_term sh zeta hS hi hc)

/-- **With honest preprocessed rows, the canonical decodings interpolate the skeletons.** -/
theorem preHonest_oraclesOf {cnf : Cnf} {sh : Shard} {zeta : EF3}
    (hS : shapeOK cnf sh.spec sh.proof = true) (f : S12 → S12) (c : Challenger) (C : Committed)
    (h32 : maxHeight (openingClaims sh zeta) ≤ 32)
    (hclose : Close (pcsOf f c (openingClaims sh zeta) sh.proof.openingProof C))
    (hpreIn : sh.spec.withInput = true → ∀ m < 2 ^ (inputDb cnf + 1), C.input 2 0 m =
      Pcs.rowF ((ldeMatrix (inputPreprocessed cnf) 4 (inputDb cnf)).getD m #[]))
    (hpreRng : ∀ m < 2 ^ (rangeBits + 1), C.input 2 (if sh.spec.withInput then 1 else 0) m =
      Pcs.rowF ((ldeMatrix rngPreprocessed 1 rangeBits).getD m #[])) :
    PreHonest cnf sh (oraclesOf C sh.spec.withInput sh.shape.db) := by
  have H := (pcs_ideal_v4 hS f c C h32 hclose).2.2 hpreIn hpreRng
  constructor
  · intro hw j hj col hc
    have hk : 0 < sh.spec.airs.length := length_shard_airs_pos _
    rw [pre_oraclesOf_eq hS f c C h32 hclose hk (by rw [airs_input sh hw]; exact hc)]
    exact H.input hw j hj col hc
  · intro j hj
    have hk : sh.spec.airs.length - 1 < sh.spec.airs.length := by
      have := length_shard_airs_pos sh.spec; omega
    have e := pre_oraclesOf_eq hS f c C h32 hclose hk (col := 0) (by rw [airs_rng]; norm_num)
    change (oraclesOf C sh.spec.withInput sh.shape.db).pre (sh.spec.airs.length - 1) 0 = _ at e
    change ((oraclesOf C sh.spec.withInput sh.shape.db).pre (sh.spec.airs.length - 1) 0).eval _ = _
    rw [e]
    exact H.rng j hj

end Verifier.V4.Ipm
