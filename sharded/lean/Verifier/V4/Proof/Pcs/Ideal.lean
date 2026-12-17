import Verifier.V4.Proof.Pcs.Skeleton

/-!
# Math ⟹ ideal PCS for one v4 shard

When every opened height of a shard's PCS check is close (`Close`), `colPoly` gives one
base-field polynomial per committed column.  This file assembles them into the `Oracles` of
`Verifier/V4/Proof/Model.lean` for the shard's claims and proves:

* `ideal_of_close_v4`: `LowDegree sh.numInst sh.db` and `Opens sh ζ`;
* `preHonest_of_close_v4`: `PreHonest cnf sh`, when the preprocessed commitment holds the
  honest LDEs of the public skeletons (the verifier recomputes its root:
  `preRootWithInput`, `preRootRngOnly`).

The preprocessed commitment holds one matrix per instance with preprocessed columns, in
instance order (`preIdx`): `[input, range]` in shard `0`, `[range]` elsewhere.
-/

namespace Verifier.V4.Pcs

open Verifier.Fri Verifier.V4.Fri Finset Polynomial Soundness.Model

/-! ## The shard's claims, matrix by matrix -/

section Claims

variable (sh : Shard) (zeta : EF3)

/-- The instances with preprocessed columns, in order (the matrices of the preprocessed
commitment). -/
def preIdx : List ℕ :=
  (List.range sh.spec.airs.length).filter fun i => (sh.spec.airs.getD i default).preWidth != 0

/-- The position of instance `i`'s matrix in the preprocessed commitment. -/
def preIdxPos (i : ℕ) : ℕ := (preIdx sh).idxOf i

theorem oc_getD_mats_main :
    ((openingClaims sh zeta).getD 0 default).mats = (List.range sh.spec.airs.length).map fun i =>
      (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.traceLocal),
        (nextPoint sh.proof.degreeBits[i]! zeta,
          (sh.proof.instances[i]!).base.traceNext.getD #[])]⟩ : MatClaim) := rfl

theorem oc_getD_mats_quot :
    ((openingClaims sh zeta).getD 1 default).mats =
      (List.range sh.spec.airs.length).flatMap fun i =>
        (sh.proof.instances[i]!).base.quotientChunks.toList.map fun ch =>
          (⟨sh.proof.degreeBits[i]!, [(zeta, ch)]⟩ : MatClaim) := rfl

theorem oc_getD_mats_pre :
    ((openingClaims sh zeta).getD 2 default).mats = (preIdx sh).map fun i =>
      (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.preprocessedLocal.getD #[]),
        (nextPoint sh.proof.degreeBits[i]! zeta,
          (sh.proof.instances[i]!).base.preprocessedNext.getD #[])]⟩ : MatClaim) := rfl

theorem oc_getD_mats_perm :
    ((openingClaims sh zeta).getD 3 default).mats = (List.range sh.spec.airs.length).map fun i =>
      (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).permutationLocal),
        (nextPoint sh.proof.degreeBits[i]! zeta, (sh.proof.instances[i]!).permutationNext)]⟩ :
        MatClaim) := rfl

theorem oc_length : (openingClaims sh zeta).length = 4 := rfl

theorem getD_map_range' {α : Type} [Inhabited α] (g : ℕ → α) {i n : ℕ} (hi : i < n) :
    ((List.range n).map g).getD i default = g i := by
  rw [getD_eq_getElem_list (by simpa using hi)]; simp

theorem preIdxPos_spec {i : ℕ} (hi : i < sh.spec.airs.length)
    (hp : (sh.spec.airs.getD i default).preWidth ≠ 0) :
    preIdxPos sh i < (preIdx sh).length ∧ (preIdx sh).getD (preIdxPos sh i) 0 = i := by
  have hmem : i ∈ preIdx sh := List.mem_filter.2 ⟨List.mem_range.2 hi, by simpa using hp⟩
  have hlt : preIdxPos sh i < (preIdx sh).length := List.idxOf_lt_length_iff.2 hmem
  refine ⟨hlt, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_idxOf hlt

theorem oc_mat_pre {i : ℕ} (hi : i < sh.spec.airs.length)
    (hp : (sh.spec.airs.getD i default).preWidth ≠ 0) :
    preIdxPos sh i < ((openingClaims sh zeta).getD 2 default).mats.length ∧
      ((openingClaims sh zeta).getD 2 default).mats.getD (preIdxPos sh i) default =
      (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.preprocessedLocal.getD #[]),
        (nextPoint sh.proof.degreeBits[i]! zeta,
          (sh.proof.instances[i]!).base.preprocessedNext.getD #[])]⟩ : MatClaim) := by
  obtain ⟨hlt, heq⟩ := preIdxPos_spec sh hi hp
  rw [oc_getD_mats_pre]
  refine ⟨by simpa using hlt, ?_⟩
  rw [getD_eq_getElem_list (by simpa using hlt), List.getElem_map]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at heq
  rw [heq]

open Classical in
/-- The index of chunk `ch` of instance `i` among the quotient-chunk matrices. -/
noncomputable def quotIdx (i ch : ℕ) : ℕ :=
  if h : ∃ b, b < ((openingClaims sh zeta).getD 1 default).mats.length ∧
      ((openingClaims sh zeta).getD 1 default).mats.getD b default =
        ⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.quotientChunks.getD ch #[])]⟩
  then Classical.choose h
  else 0

theorem quotIdx_spec {i ch : ℕ} (hi : i < sh.spec.airs.length)
    (hch : ch < (sh.proof.instances[i]!).base.quotientChunks.size) :
    quotIdx sh zeta i ch < ((openingClaims sh zeta).getD 1 default).mats.length ∧
      ((openingClaims sh zeta).getD 1 default).mats.getD (quotIdx sh zeta i ch) default =
        ⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.quotientChunks.getD ch #[])]⟩ := by
  have hex : ∃ b, b < ((openingClaims sh zeta).getD 1 default).mats.length ∧
      ((openingClaims sh zeta).getD 1 default).mats.getD b default =
        ⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.quotientChunks.getD ch #[])]⟩ := by
    have hmem : (⟨sh.proof.degreeBits[i]!,
        [(zeta, (sh.proof.instances[i]!).base.quotientChunks.getD ch #[])]⟩ : MatClaim) ∈
        ((openingClaims sh zeta).getD 1 default).mats := by
      rw [oc_getD_mats_quot, List.mem_flatMap]
      refine ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨_, ?_, rfl⟩⟩
      rw [getD_eq_getElem_arr hch]; exact Array.getElem_mem_toList hch
    obtain ⟨b, hb, hbe⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨b, hb, by rw [getD_eq_getElem_list hb, hbe]⟩
  unfold quotIdx
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

end Claims

/-! ## The ideal oracles -/

/-- **The committed polynomials** of a shard's claims, as `Oracles`: column `c` of the
main trace and base coordinate `k` of the permutation trace of instance `i`, coordinate `k`
of each quotient chunk, and the preprocessed columns. -/
noncomputable def idealOracles (sh : Shard) (zeta : EF3) (C : Committed) (P : Pcs K3) :
    Oracles :=
  let OC := openingClaims sh zeta
  let db := fun i => sh.proof.degreeBits[i]!
  { main := fun i c => colPoly OC C P (db i + logBlowup) 0 i c
    pre := fun i c => colPoly OC C P (db i + logBlowup) 2 (preIdxPos sh i) c
    perm := fun i k => colPoly OC C P (db i + logBlowup) 3 i k
    quot := fun i ch k => colPoly OC C P (db i + logBlowup) 1 (quotIdx sh zeta i ch) k }

theorem nextPoint_toK3 (db : ℕ) (z : EF3) : (nextPoint db z).toK3 = ι3 (ωF db) * z.toK3 :=
  EF3.toK3_smul _ _

theorem oc_height_mem (sh : Shard) (zeta : EF3) {i : ℕ} (hi : i < sh.spec.airs.length) :
    sh.proof.degreeBits[i]! + logBlowup ∈ heightsOf (openingClaims sh zeta) := by
  rw [mem_heightsOf]
  set OC := openingClaims sh zeta
  have hb : i < ((OC.getD 0 default).mats).length := by rw [oc_getD_mats_main]; simpa using hi
  have hm : (OC.getD 0 default).mats.getD i default ∈ (OC.getD 0 default).mats := by
    rw [getD_eq_getElem_list hb]; exact List.getElem_mem _
  have hls : ((OC.getD 0 default).mats.getD i default).logSize = sh.proof.degreeBits[i]! := by
    rw [oc_getD_mats_main, getD_map_range' _ hi]
  exact ⟨_, by simp [OC, openingClaims], _, hm, by rw [hls]⟩

theorem oc_height_le (sh : Shard) (zeta : EF3) (h32 : maxHeight (openingClaims sh zeta) ≤ 32)
    {i : ℕ} (hi : i < sh.spec.airs.length) : sh.proof.degreeBits[i]! + logBlowup ≤ 32 := by
  refine le_trans ?_ h32
  obtain ⟨rnd, hr, mat, hm, he⟩ := mem_heightsOf.1 (oc_height_mem sh zeta hi)
  rw [← he]; exact le_maxHeight hr hm

/-- **Math ⟹ ideal PCS (degrees and openings), one shard.**  If every opened height of the
shard's claims is close (`Close`, the second outcome of `Pcs.sound`) for a `Pcs` whose openings
are those of the claims (shift `7`, heights the opened ones), and the opened heights are at
most `32`, the committed polynomials have degree `≤ 2^db` and the claimed values are their
values. -/
theorem ideal_of_close_v4 {cnf : Cnf} {sh : Shard} {zeta : EF3}
    (hS : shapeOK cnf sh.spec sh.proof = true) (C : Committed) (P : Pcs K3)
    (hop : P.op = openingsOf (openingClaims sh zeta) C) (hs : P.shift = ι3 7)
    (hH : P.H = heightsOf (openingClaims sh zeta))
    (h32 : maxHeight (openingClaims sh zeta) ≤ 32) (hclose : Close P) :
    LowDegree sh.numInst sh.db (idealOracles sh zeta C P) ∧
      Opens sh zeta (idealOracles sh zeta C P) := by
  set pf := sh.proof
  set OC := openingClaims sh zeta with hOC
  have S := shapeSizes_of hS
  have hdeg : ∀ (i a b c : ℕ), (colPoly OC C P (pf.degreeBits[i]! + logBlowup) a b c).natDegree ≤
      2 ^ pf.degreeBits[i]! := fun i a b c => colPoly_natDegree _ a b c
  have hmemH : ∀ i < sh.spec.airs.length, pf.degreeBits[i]! + logBlowup ∈ P.H := fun i hi => by
    rw [hH]; exact oc_height_mem sh zeta hi
  have hev : ∀ i < sh.spec.airs.length, ∀ {t : Term},
      t ∈ termsAt OC (pf.degreeBits[i]! + logBlowup) →
      ((colPoly OC C P (pf.degreeBits[i]! + logBlowup) t.a t.b t.c).map ι3).eval t.z.toK3 =
        t.v.toK3 := fun i hi t ht =>
    colPoly_eval hop hs hclose (hmemH i hi) (by simp [logBlowup]) (oc_height_le sh zeta h32 hi) ht
  refine ⟨⟨fun i _ c => hdeg i _ _ _, fun i _ c => hdeg i _ _ _, fun i _ k => hdeg i _ _ _,
    fun i _ ch k => hdeg i _ _ _⟩, ⟨?_, ?_, ?_, ?_⟩⟩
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
    constructor
    · have ht := term_mem (rounds := OC) (a := 2) (by simp [OC, openingClaims]) hb hmat
        (p := (zeta, (pf.instances[i]!).base.preprocessedLocal.getD #[])) List.mem_cons_self
        (c := c) (by rw [S.preL i hi]; exact hc)
      exact (hev i hi ht).symm
    · have ht := term_mem (rounds := OC) (a := 2) (by simp [OC, openingClaims]) hb hmat
        (p := (nextPoint pf.degreeBits[i]! zeta,
          (pf.instances[i]!).base.preprocessedNext.getD #[]))
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (c := c) (by rw [S.preN i hi]; exact hc)
      have := hev i hi ht
      simp only [nextPoint_toK3] at this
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
    obtain ⟨hb, hmat⟩ := quotIdx_spec sh zeta hi hch'
    have hsz : ((pf.instances[i]!).base.quotientChunks.getD ch #[]).size = 3 := by
      apply S.chunk3 i hi
      rw [getD_eq_getElem_arr hch']; exact Array.getElem_mem hch'
    have ht := term_mem (rounds := OC) (a := 1) (by simp [OC, openingClaims]) hb hmat
      (p := (zeta, (pf.instances[i]!).base.quotientChunks.getD ch #[])) List.mem_cons_self
      (c := k) (by rw [hsz]; exact hk)
    exact (hev i hi ht).symm


/-! ## Honest preprocessed polynomials -/

/-- The preprocessed heights `shapeOK` fixes: the input table has the formula's height, the
range table (the last instance) height `2^rangeBits` (`rangeBits = 20`). -/
theorem shape_pre {cnf : Cnf} {s : ShardSpec} {pf : BatchProof} (hS : shapeOK cnf s pf = true) :
    (s.withInput = true → pf.degreeBits[0]! = inputDb cnf) ∧
      pf.degreeBits[s.airs.length - 1]! = rangeBits := by
  simp only [shapeOK, shapeOKDb, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Array.all_eq_true, and_assoc, Bool.or_eq_true, Bool.not_eq_true'] at hS
  obtain ⟨-, -, -, -, -, -, -, hin, hrng, -⟩ := hS
  refine ⟨fun hw => ?_, hrng⟩
  rcases hin with h | h
  · rw [hw] at h; cases h
  · exact h

theorem preIdx_withInput (sh : Shard) (h : sh.spec.withInput = true) : preIdx sh = [0, 4] := by
  unfold preIdx ShardSpec.airs shardAirs; rw [ite_eq_left h]; rfl

theorem preIdx_rngOnly (sh : Shard) (h : sh.spec.withInput = false) : preIdx sh = [3] := by
  unfold preIdx ShardSpec.airs shardAirs; rw [ite_eq_right (by simp [h])]; rfl

theorem preIdxPos_input (sh : Shard) (h : sh.spec.withInput = true) : preIdxPos sh 0 = 0 := by
  rw [preIdxPos, preIdx_withInput sh h]; rfl

theorem numInst_eq (sh : Shard) :
    sh.spec.airs.length = if sh.spec.withInput then 5 else 4 := by
  unfold ShardSpec.airs shardAirs; split_ifs <;> rfl

theorem preIdxPos_rng (sh : Shard) :
    preIdxPos sh (sh.spec.airs.length - 1) = if sh.spec.withInput then 1 else 0 := by
  cases h : sh.spec.withInput
  · rw [preIdxPos, preIdx_rngOnly sh h, numInst_eq, h]; rfl
  · rw [preIdxPos, preIdx_withInput sh h, numInst_eq, h]; rfl

theorem airs_input (sh : Shard) (h : sh.spec.withInput = true) :
    (sh.spec.airs.getD 0 default).preWidth = 4 := by
  unfold ShardSpec.airs shardAirs; rw [ite_eq_left h]; rfl

theorem airs_rng (sh : Shard) :
    (sh.spec.airs.getD (sh.spec.airs.length - 1) default).preWidth = 1 := by
  cases h : sh.spec.withInput <;>
    (unfold ShardSpec.airs shardAirs; simp only [h]; rfl)

/-- The term of preprocessed column `c` of instance `i` at `ζ`. -/
theorem oc_pre_term {cnf : Cnf} (sh : Shard) (zeta : EF3)
    (hS : shapeOK cnf sh.spec sh.proof = true) {i c : ℕ} (hi : i < sh.spec.airs.length)
    (hc : c < (sh.spec.airs.getD i default).preWidth) :
    (⟨2, preIdxPos sh i, c, sh.proof.degreeBits[i]! + logBlowup, zeta,
      ((sh.proof.instances[i]!).base.preprocessedLocal.getD #[]).getD c EF3.zero⟩ : Term) ∈
      termsAt (openingClaims sh zeta) (sh.proof.degreeBits[i]! + logBlowup) := by
  have S := shapeSizes_of hS
  obtain ⟨hb, hmat⟩ := oc_mat_pre sh zeta hi (by omega)
  exact term_mem (rounds := openingClaims sh zeta) (a := 2) (by simp [openingClaims]) hb hmat
    (p := (zeta, (sh.proof.instances[i]!).base.preprocessedLocal.getD #[])) List.mem_cons_self
    (c := c) (by rw [S.preL i hi]; exact hc)

/-- **Math ⟹ ideal PCS (honest preprocessing), one shard.**  If moreover the preprocessed
commitment's rows are the honest LDEs of the public skeletons — matrix `0` the input table
(shard `0` only), and the range column at position `1` (shard `0`) or `0` (other shards), as
`preRootWithInput` / `preRootRngOnly` commit them — the preprocessed polynomials interpolate the
skeletons. -/
theorem preHonest_of_close_v4 {cnf : Cnf} {sh : Shard} {zeta : EF3}
    (hS : shapeOK cnf sh.spec sh.proof = true) (C : Committed) (P : Pcs K3)
    (hop : P.op = openingsOf (openingClaims sh zeta) C) (hs : P.shift = ι3 7)
    (hH : P.H = heightsOf (openingClaims sh zeta))
    (h32 : maxHeight (openingClaims sh zeta) ≤ 32) (hclose : Close P)
    (hpreIn : sh.spec.withInput = true → ∀ m < 2 ^ (inputDb cnf + 1), C.input 2 0 m =
      rowF ((ldeMatrix (inputPreprocessed cnf) 4 (inputDb cnf)).getD m #[]))
    (hpreRng : ∀ m < 2 ^ (rangeBits + 1), C.input 2 (if sh.spec.withInput then 1 else 0) m =
      rowF ((ldeMatrix rngPreprocessed 1 rangeBits).getD m #[])) :
    PreHonest cnf sh (idealOracles sh zeta C P) := by
  obtain ⟨hdb0, hdbr⟩ := shape_pre hS
  constructor
  · intro hw j hj c hc
    have hk : 0 < sh.spec.airs.length := length_shard_airs_pos _
    have hpw := airs_input sh hw
    have ht := oc_pre_term sh zeta hS (i := 0) (c := c) hk (by rw [hpw]; exact hc)
    have hh : sh.proof.degreeBits[0]! + logBlowup ∈ P.H := by
      rw [hH]; exact oc_height_mem sh zeta hk
    have hle := oc_height_le sh zeta h32 hk
    rw [preIdxPos_input sh hw] at ht
    have := honest_col hop hs hclose (logN := sh.proof.degreeBits[0]!)
      (by simp only [logBlowup] at hle; omega) hh ht (rows := inputPreprocessed cnf) (width := 4)
      hc (by rw [hdb0 hw]; exact hpreIn hw) j hj
    have hO : (idealOracles sh zeta C P).pre 0 c =
        colPoly (openingClaims sh zeta) C P (sh.proof.degreeBits[0]! + 1) 2 0 c := by
      simp only [idealOracles, logBlowup, preIdxPos_input sh hw]
    rw [hO]
    exact this.trans (inputPreprocessed_entry cnf j hc)
  · intro j hj
    have hk : sh.spec.airs.length - 1 < sh.spec.airs.length := by
      have := length_shard_airs_pos sh.spec; omega
    have ht := oc_pre_term sh zeta hS (i := sh.spec.airs.length - 1) (c := 0) hk
      (by rw [airs_rng]; norm_num)
    have hh : sh.proof.degreeBits[sh.spec.airs.length - 1]! + logBlowup ∈ P.H := by
      rw [hH]; exact oc_height_mem sh zeta hk
    rw [preIdxPos_rng, hdbr] at ht
    rw [hdbr] at hh
    have := honest_col hop hs hclose (logN := rangeBits) (by decide) hh ht
      (rows := rngPreprocessed) (width := 1) (by norm_num) hpreRng j hj
    have hO : (idealOracles sh zeta C P).pre (sh.numInst - 1) 0 =
        colPoly (openingClaims sh zeta) C P (rangeBits + 1) 2 (if sh.spec.withInput then 1 else 0) 0 := by
      simp only [idealOracles, logBlowup, Shard.numInst, preIdxPos_rng, hdbr]
    have hdb : sh.db (sh.numInst - 1) = rangeBits := hdbr
    rw [hO, hdb]
    exact this.trans (rngPreprocessed_entry hj)

end Verifier.V4.Pcs
