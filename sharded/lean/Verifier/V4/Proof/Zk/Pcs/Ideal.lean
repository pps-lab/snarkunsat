import Verifier.V4.Proof.Zk.Pcs.Star
import Verifier.V4.Proof.Ipm.DetOracles
import Verifier.V4.Proof.Zk.Interleave

/-!
# Math ⟹ ideal PCS for one ZK shard: `pcs_ideal_zk`, `inputBound_of_close`

When every opened height of a ZK shard's PCS check is close (`Close`, the second outcome of
`pcs_sound_zk`), the canonical decodings of the committed columns (`oraclesOfZk`,
`Zk/Ipm/Data.lean`: `decAt` at LDE log-height `db + 1`, rounds random `0`, main `1`,
quotient `2`, preprocessed `3` in shard 0, permutation last) have degree `≤ 2^db`
(`LowDegree`) and open to the claimed values (`ZkOpens`): the merged claim of column `c < w`
at a point is `(v ++ r)[c] = v[c]`, the random-codeword values `r` are never read; the next
point is over the base domain (`nextPoint (db − 1)`, `ω` of `tdb = db − 1`).

`inputBound_of_close`: when moreover T_input's committed rows are the opening's exact LDE
(`o.lde`, from `zkCommit_binding`), its decoded preprocessed polynomials are the interpolants of
the committed matrix `o.committed` over `⟨ω_{lh+1}⟩` (`honest_col`), whose values at
`ω_{lh+1}^{2j} = ω_lh^j` are the skeleton cells `o.skelRow j` (no zero-interleaving argument).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.ZkPcs

open Verifier.V4.Pcs Verifier.V4.Ipm Verifier.V4.Zk Verifier.Fri Verifier.V4.Fri Finset
  Polynomial Soundness.Model

/-! ## Unique decoding, any claims -/

section Close

variable {rounds : List RoundClaim} {proof : FriProof} {f : S12 → S12} {c : Challenger}
  {C : Committed}

theorem dec_eq_colPolyG (hclose : Close (pcsOf f c rounds proof C)) {h : ℕ}
    (hh : h ∈ heightsOf rounds) (h1 : 1 ≤ h) (h32 : h ≤ 32) {t : Term} (ht : t ∈ termsAt rounds h) :
    decCol (colFun (C.input t.a t.b) h t.c) h =
      colPoly rounds C (pcsOf f c rounds proof C) h t.a t.b t.c :=
  decCol_eq h1 ⟨colPoly_natDegree _ _ _ _, colPoly_agree rfl rfl hclose hh h1 h32 ht⟩

theorem dec_evalG (hclose : Close (pcsOf f c rounds proof C)) {h : ℕ}
    (hh : h ∈ heightsOf rounds) (h1 : 1 ≤ h) (h32 : h ≤ 32) {t : Term} (ht : t ∈ termsAt rounds h) :
    ((decCol (colFun (C.input t.a t.b) h t.c) h).map ι3).eval t.z.toK3 = t.v.toK3 := by
  rw [dec_eq_colPolyG hclose hh h1 h32 ht]
  exact colPoly_eval rfl rfl hclose hh h1 h32 ht

end Close

/-! ## The merged claims, matrix by matrix -/

theorem merge_getD_rnd {rounds : List RoundClaim} {h : HiddenOpenings} (hM : MergeOK rounds h)
    {a : ℕ} (ha : a < rounds.length) :
    ((rounds.zip h.toList).map fun p => mergeRnd p.1 p.2).getD a default =
      mergeRnd (rounds.getD a default) (h.getD a #[]) := by
  have ha' : a < (rounds.zip h.toList).length := by simp [hM.size, ha]
  rw [getD_eq_getElem_list (by simpa using ha'), getD_eq_getElem_list ha,
    getD_eq_getElem_arr (by rw [hM.size]; exact ha)]
  simp

theorem mem_zip_getD {rounds : List RoundClaim} {h : HiddenOpenings} (hM : MergeOK rounds h)
    {a : ℕ} (ha : a < rounds.length) :
    (rounds.getD a default, h.getD a #[]) ∈ rounds.zip h.toList := by
  rw [List.mem_iff_getElem]
  refine ⟨a, by simp [hM.size, ha], ?_⟩
  rw [getD_eq_getElem_list ha, getD_eq_getElem_arr (by rw [hM.size]; exact ha)]
  simp

theorem mergeRnd_getD_mat {rnd : RoundClaim} {hr : Array (Array (Array EF3))}
    (hsz : hr.size = rnd.mats.length) {b : ℕ} (hb : b < rnd.mats.length) :
    (mergeRnd rnd hr).mats.getD b default = mergeMat (rnd.mats.getD b default) (hr.getD b #[]) := by
  have hb' : b < (rnd.mats.zip hr.toList).length := by simp [hsz, hb]
  rw [mergeRnd, getD_eq_getElem_list (by simpa using hb'), getD_eq_getElem_list hb,
    getD_eq_getElem_arr (by rw [hsz]; exact hb)]
  simp

theorem mem_zip_getD_mat {rnd : RoundClaim} {hr : Array (Array (Array EF3))}
    (hsz : hr.size = rnd.mats.length) {b : ℕ} (hb : b < rnd.mats.length) :
    (rnd.mats.getD b default, hr.getD b #[]) ∈ rnd.mats.zip hr.toList := by
  rw [List.mem_iff_getElem]
  refine ⟨b, by simp [hsz, hb], ?_⟩
  rw [getD_eq_getElem_list hb, getD_eq_getElem_arr (by rw [hsz]; exact hb)]
  simp

theorem mem_mergeMat_points {mat : MatClaim} {hm : Array (Array EF3)}
    (hsz : hm.size = mat.points.length) {j : ℕ} (hj : j < mat.points.length) :
    ((mat.points[j]).1, (mat.points[j]).2 ++ hm.getD j #[]) ∈ (mergeMat mat hm).points := by
  unfold mergeMat
  simp only [List.mem_map]
  refine ⟨(mat.points[j], hm.getD j #[]), ?_, rfl⟩
  rw [List.mem_iff_getElem]
  refine ⟨j, by simp [hsz, hj], ?_⟩
  rw [getD_eq_getElem_arr (by rw [hsz]; exact hj)]
  simp

/-- **A claimed column of the merged claims is a term**: column `c < |v|` of point `j` of
matrix `b` of round `a` (of the unmerged claims), with its merged value. -/
theorem claim_term {rounds : List RoundClaim} {h : HiddenOpenings} (hM : MergeOK rounds h)
    {a b : ℕ} (ha : a < rounds.length) (hb : b < (rounds.getD a default).mats.length)
    {mat : MatClaim} (hmat : (rounds.getD a default).mats.getD b default = mat)
    {j : ℕ} (hj : j < mat.points.length) {col : ℕ} (hc : col < (mat.points[j]).2.size) :
    ∃ t ∈ termsAt ((rounds.zip h.toList).map fun p => mergeRnd p.1 p.2) (mat.logSize + logBlowup),
      t.a = a ∧ t.b = b ∧ t.c = col := by
  set R := (rounds.zip h.toList).map fun p => mergeRnd p.1 p.2 with hR
  have hsz := hM.mats _ (mem_zip_getD hM ha)
  simp only at hsz
  have hmat' : (R.getD a default).mats.getD b default =
      mergeMat mat ((h.getD a #[]).getD b #[]) := by
    rw [hR, merge_getD_rnd hM ha, mergeRnd_getD_mat hsz hb, hmat]
  have hpsz : ((h.getD a #[]).getD b #[]).size = mat.points.length := by
    have := hM.points _ (mem_zip_getD hM ha) _ (mem_zip_getD_mat hsz hb)
    simp only at this
    rw [this, hmat]
  have hRa : a < R.length := by rw [hR, merge_length hM]; exact ha
  have hRb : b < (R.getD a default).mats.length := by
    rw [hR, merge_getD_rnd hM ha]
    simp only [mergeRnd, List.length_map, List.length_zip, Array.length_toList, hsz]
    omega
  have hp := mem_mergeMat_points hpsz hj
  exact ⟨_, term_mem (rounds := R) hRa hRb hmat' hp (c := col) (by simp; omega), rfl, rfl, rfl⟩

/-- **A claimed column of the merged claims decodes to its claimed value**: column `c < |v|`
of point `j` of matrix `b` of round `a` (of the unmerged claims). -/
theorem claim_eval {rounds : List RoundClaim} {h : HiddenOpenings} (hM : MergeOK rounds h)
    {proof : FriProof} {f : S12 → S12} {c : Challenger} {C : Committed}
    (hclose : Close (pcsOf f c ((rounds.zip h.toList).map fun p => mergeRnd p.1 p.2) proof C))
    {a b : ℕ} (ha : a < rounds.length) (hb : b < (rounds.getD a default).mats.length)
    {mat : MatClaim} (hmat : (rounds.getD a default).mats.getD b default = mat)
    {j : ℕ} (hj : j < mat.points.length) {col : ℕ} (hc : col < (mat.points[j]).2.size)
    (h32 : mat.logSize + 1 ≤ 32) :
    ((decAt C a b col (mat.logSize + 1)).map ι3).eval (mat.points[j]).1.toK3 =
      ((mat.points[j]).2.getD col EF3.zero).toK3 := by
  set R := (rounds.zip h.toList).map fun p => mergeRnd p.1 p.2 with hR
  have hsz := hM.mats _ (mem_zip_getD hM ha)
  simp only at hsz
  have hmat' : (R.getD a default).mats.getD b default =
      mergeMat mat ((h.getD a #[]).getD b #[]) := by
    rw [hR, merge_getD_rnd hM ha, mergeRnd_getD_mat hsz hb, hmat]
  have hpsz : ((h.getD a #[]).getD b #[]).size = mat.points.length := by
    have := hM.points _ (mem_zip_getD hM ha) _ (mem_zip_getD_mat hsz hb)
    simp only at this
    rw [this, hmat]
  have hRa : a < R.length := by rw [hR, merge_length hM]; exact ha
  have hRb : b < (R.getD a default).mats.length := by
    rw [hR, merge_getD_rnd hM ha]
    simp only [mergeRnd, List.length_map, List.length_zip, Array.length_toList, hsz]
    omega
  have hp := mem_mergeMat_points hpsz hj
  have ht := term_mem (rounds := R) hRa hRb hmat' hp (c := col) (by simp; omega)
  have hlh : (mergeMat mat ((h.getD a #[]).getD b #[])).logSize = mat.logSize := rfl
  rw [hlh] at ht
  have hev := dec_evalG hclose (height_of_term (termsAt_lh ht).1).1 (by simp [logBlowup])
    (by simpa [logBlowup] using h32) ht
  simp only at hev
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_left hc,
    ← Array.getD_eq_getD_getElem?] at hev
  exact hev

/-! ## The claims of a ZK shard, round by round -/

section Claims

variable (sh : ZkShard) (zeta : EF3)

theorem zoc_mats_random : ((zkOpeningClaims sh zeta).getD 0 default).mats =
    (List.range sh.spec.zkAirs.length).map fun i =>
      (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.random.getD #[])]⟩ :
        MatClaim) := by
  unfold zkOpeningClaims; cases sh.preRoot <;> rfl

theorem zoc_mats_main : ((zkOpeningClaims sh zeta).getD 1 default).mats =
    (List.range sh.spec.zkAirs.length).map fun i =>
      (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.traceLocal),
        (nextPoint (sh.proof.degreeBits[i]! - 1) zeta,
          (sh.proof.instances[i]!).base.traceNext.getD #[])]⟩ : MatClaim) := by
  unfold zkOpeningClaims; cases sh.preRoot <;> rfl

theorem zoc_mats_quot : ((zkOpeningClaims sh zeta).getD 2 default).mats =
    (List.range sh.spec.zkAirs.length).flatMap fun i =>
      (sh.proof.instances[i]!).base.quotientChunks.toList.map fun ch =>
        (⟨sh.proof.degreeBits[i]!, [(zeta, ch)]⟩ : MatClaim) := by
  unfold zkOpeningClaims; cases sh.preRoot <;> rfl

theorem zoc_mats_pre {r : Digest} (hp : sh.preRoot = some r) :
    ((zkOpeningClaims sh zeta).getD 3 default).mats =
    ((List.range sh.spec.zkAirs.length).filter fun i =>
      (sh.spec.zkAirs.getD i default).preWidth != 0).map fun i =>
      (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).base.preprocessedLocal.getD #[]),
        (nextPoint (sh.proof.degreeBits[i]! - 1) zeta,
          (sh.proof.instances[i]!).base.preprocessedNext.getD #[])]⟩ : MatClaim) := by
  unfold zkOpeningClaims; rw [hp]; rfl

theorem zoc_mats_perm (hpre : sh.preRoot.isSome = sh.spec.withInput) :
    ((zkOpeningClaims sh zeta).getD (permRoundZk sh.spec.withInput) default).mats =
    (List.range sh.spec.zkAirs.length).map fun i =>
      (⟨sh.proof.degreeBits[i]!, [(zeta, (sh.proof.instances[i]!).permutationLocal),
        (nextPoint (sh.proof.degreeBits[i]! - 1) zeta, (sh.proof.instances[i]!).permutationNext)]⟩ :
        MatClaim) := by
  unfold zkOpeningClaims permRoundZk
  cases hp : sh.preRoot <;> rw [hp] at hpre <;> simp only [Option.isSome_none,
    Option.isSome_some] at hpre <;> rw [← hpre] <;> rfl

theorem zoc_length (hpre : sh.preRoot.isSome = sh.spec.withInput) :
    (zkOpeningClaims sh zeta).length = permRoundZk sh.spec.withInput + 1 := by
  unfold zkOpeningClaims permRoundZk
  cases hp : sh.preRoot <;> rw [hp] at hpre <;> simp only [Option.isSome_none,
    Option.isSome_some] at hpre <;> rw [← hpre] <;> rfl

end Claims

theorem permRoundZk_ge (w : Bool) : 3 ≤ permRoundZk w := by
  unfold permRoundZk; split_ifs <;> omega

/-- Only T_input (instance `0` of shard `0`) has preprocessed columns. -/
theorem zk_preWidth (w : Bool) : ∀ i < (zkShardAirs w).length,
    ((zkShardAirs w).getD i default).preWidth ≠ 0 → w = true ∧ i = 0 := by
  cases w <;> decide

theorem zk_preIdx : ((List.range (zkShardAirs true).length).filter fun i =>
    ((zkShardAirs true).getD i default).preWidth != 0) = [0] := by
  decide

/-! ## Math ⟹ ideal PCS -/

/-- **Direction 2: math ⟹ ideal PCS, one ZK shard.**  For a ZK shard passing `zkShapeOK`, with
the preprocessed round exactly in the shard with T_input, whose claims merge into `rounds`: if
the `Pcs` of its PCS check (any `f`, `c`) is `Close`, the canonical decodings `oraclesOfZk`
have degree `≤ 2^db` and open to the claimed values. -/
theorem pcs_ideal_zk {db0 : ℕ} {sh : ZkShard} {zeta : EF3} {rounds : List RoundClaim}
    (hS : zkShapeOK db0 sh.spec sh.proof = true) (hpre : sh.preRoot.isSome = sh.spec.withInput)
    (hm : mergeHidden (zkOpeningClaims sh zeta) sh.proof.hiddenOpenings = some rounds)
    (f : S12 → S12) (c : Challenger) (C : Committed)
    (hclose : Close (pcsOf f c rounds sh.proof.openingProof.toFri C)) :
    LowDegree sh.numInst sh.db (oraclesOfZk C sh.spec.withInput sh.db) ∧
      ZkOpens sh zeta (oraclesOfZk C sh.spec.withInput sh.db) := by
  have S := zkShapeSizes_of hS
  obtain ⟨hM, rfl⟩ := mergeHidden_eq hm
  set pf := sh.proof
  set w := sh.spec.withInput with hw
  have hdeg : ∀ (i a b col : ℕ), (decAt C a b col (sh.db i + 1)).natDegree ≤ 2 ^ sh.db i := by
    intro i a b col
    have := decCol_natDegree (colFun (C.input a b) (sh.db i + 1) col) (sh.db i + 1)
    rw [Nat.add_sub_cancel] at this
    exact this
  have hlen : (zkOpeningClaims sh zeta).length = permRoundZk w + 1 := zoc_length sh zeta hpre
  have hpr := permRoundZk_ge w
  refine ⟨⟨fun i _ col => hdeg i _ _ _, fun i _ col => by
      show (if w = true then decAt C 3 i col (sh.db i + 1) else 0).natDegree ≤ _
      split_ifs
      · exact hdeg i _ _ _
      · simp, fun i _ k => hdeg i _ _ _,
    fun i _ ch k => hdeg i _ _ _⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- main
    intro i hi col hcol
    change i < sh.spec.zkAirs.length at hi
    have hmat := getD_map_range' (n := sh.spec.zkAirs.length) (fun i =>
      (⟨pf.degreeBits[i]!, [(zeta, (pf.instances[i]!).base.traceLocal),
        (nextPoint (pf.degreeBits[i]! - 1) zeta, (pf.instances[i]!).base.traceNext.getD #[])]⟩ :
        MatClaim)) hi
    rw [← zoc_mats_main] at hmat
    have hb : i < ((zkOpeningClaims sh zeta).getD 1 default).mats.length := by
      rw [zoc_mats_main]; simpa using hi
    have e0 := claim_eval hM hclose (a := 1) (by omega) hb hmat (j := 0) (by simp) (col := col)
      (by simp [S.local_ i hi]; exact hcol) (S.db_le i hi)
    have e1 := claim_eval hM hclose (a := 1) (by omega) hb hmat (j := 1) (by simp) (col := col)
      (by simp [S.next i hi]; exact hcol) (S.db_le i hi)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, nextPoint_toK3] at e0 e1
    exact ⟨e0.symm, e1.symm⟩
  · -- preprocessed
    intro i hi col hcol
    change i < sh.spec.zkAirs.length at hi
    change col < (sh.spec.zkAirs.getD i default).preWidth at hcol
    have hpw : (sh.spec.zkAirs.getD i default).preWidth ≠ 0 := by omega
    obtain ⟨hw1, rfl⟩ := zk_preWidth w i hi hpw
    obtain ⟨r, hp⟩ : ∃ r, sh.preRoot = some r := by
      rw [hw1] at hpre; exact Option.isSome_iff_exists.1 hpre
    have hO : (oraclesOfZk C w sh.db).pre 0 col = decAt C 3 0 col (sh.db 0 + 1) := by
      simp [oraclesOfZk, hw1]
    rw [hO]
    have hpidx : ((List.range sh.spec.zkAirs.length).filter fun i =>
        (sh.spec.zkAirs.getD i default).preWidth != 0) = [0] := by
      unfold ZkShardSpec.zkAirs; rw [← hw, hw1]; exact zk_preIdx
    have hmats := zoc_mats_pre sh zeta hp
    rw [hpidx] at hmats
    have hb : 0 < ((zkOpeningClaims sh zeta).getD 3 default).mats.length := by rw [hmats]; simp
    have hmat : ((zkOpeningClaims sh zeta).getD 3 default).mats.getD 0 default =
        (⟨pf.degreeBits[0]!, [(zeta, (pf.instances[0]!).base.preprocessedLocal.getD #[]),
          (nextPoint (pf.degreeBits[0]! - 1) zeta,
            (pf.instances[0]!).base.preprocessedNext.getD #[])]⟩ : MatClaim) := by
      rw [hmats]; rfl
    have ha : 3 < (zkOpeningClaims sh zeta).length := by
      rw [hlen]; unfold permRoundZk; rw [hw1]; simp
    have e0 := claim_eval hM hclose ha hb hmat (j := 0) (by simp) (col := col)
      (by simp [S.preL 0 hi]; exact hcol) (S.db_le 0 hi)
    have e1 := claim_eval hM hclose ha hb hmat (j := 1) (by simp) (col := col)
      (by simp [S.preN 0 hi]; exact hcol) (S.db_le 0 hi)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, nextPoint_toK3] at e0 e1
    exact ⟨e0.symm, e1.symm⟩
  · -- permutation
    intro i hi col hcol
    change i < sh.spec.zkAirs.length at hi
    have hmat := getD_map_range' (n := sh.spec.zkAirs.length) (fun i =>
      (⟨pf.degreeBits[i]!, [(zeta, (pf.instances[i]!).permutationLocal),
        (nextPoint (pf.degreeBits[i]! - 1) zeta, (pf.instances[i]!).permutationNext)]⟩ :
        MatClaim)) hi
    rw [← zoc_mats_perm sh zeta hpre] at hmat
    have hb : i < ((zkOpeningClaims sh zeta).getD (permRoundZk w) default).mats.length := by
      rw [zoc_mats_perm sh zeta hpre]; simpa using hi
    have e0 := claim_eval hM hclose (a := permRoundZk w) (by omega) hb hmat (j := 0) (by simp)
      (col := col) (by simp [S.permL i hi]; exact hcol) (S.db_le i hi)
    have e1 := claim_eval hM hclose (a := permRoundZk w) (by omega) hb hmat (j := 1) (by simp)
      (col := col) (by simp [S.permN i hi]; exact hcol) (S.db_le i hi)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, nextPoint_toK3] at e0 e1
    exact ⟨e0.symm, e1.symm⟩
  · -- quotient chunks
    intro i hi ch hch k hk
    change i < sh.spec.zkAirs.length at hi
    set g : ℕ → List MatClaim := fun j =>
      (pf.instances[j]!).base.quotientChunks.toList.map fun ch =>
        (⟨pf.degreeBits[j]!, [(zeta, ch)]⟩ : MatClaim) with hg
    have hglen : ∀ j < sh.spec.zkAirs.length, (g j).length = zkNumChunks := by
      intro j hj; simp [g, S.chunks j hj]
    have hsum : ∀ n ≤ sh.spec.zkAirs.length, ∑ j ∈ range n, (g j).length = zkNumChunks * n := by
      intro n hn
      rw [sum_congr rfl fun j hj => hglen j (by have := mem_range.1 hj; omega)]
      simp [mul_comm]
    have hchi : ch < (g i).length := by rw [hglen i hi]; exact hch
    have hb : zkNumChunks * i + ch < ((zkOpeningClaims sh zeta).getD 2 default).mats.length := by
      rw [zoc_mats_quot, length_flatMap_range₀, hsum _ le_rfl]
      have : zkNumChunks * (i + 1) ≤ zkNumChunks * sh.spec.zkAirs.length :=
        Nat.mul_le_mul_left _ hi
      rw [mul_add] at this; omega
    have hch' : ch < (pf.instances[i]!).base.quotientChunks.size := by
      rw [S.chunks i hi]; exact hch
    have hmat : ((zkOpeningClaims sh zeta).getD 2 default).mats.getD (zkNumChunks * i + ch)
        default = (⟨pf.degreeBits[i]!,
          [(zeta, (pf.instances[i]!).base.quotientChunks.getD ch #[])]⟩ : MatClaim) := by
      rw [zoc_mats_quot, ← hsum i (le_of_lt hi), getD_flatMap_range₀ g default _ i ch hi hchi]
      simp only [g, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
        Array.getElem?_eq_getElem hch', Option.map_some, Option.getD_some]
      rw [getD_eq_getElem_arr hch']
    have hsz : ((pf.instances[i]!).base.quotientChunks.getD ch #[]).size = 3 := by
      apply S.chunk3 i hi
      rw [getD_eq_getElem_arr hch']; exact Array.getElem_mem hch'
    have e0 := claim_eval hM hclose (a := 2) (by omega) hb hmat (j := 0) (by simp) (col := k)
      (by rw [List.getElem_cons_zero]; dsimp only; rw [hsz]; exact hk) (S.db_le i hi)
    simp only [List.getElem_cons_zero] at e0
    exact e0.symm

/-! ## T_input is the opening's skeleton -/

theorem fe_toF_canon (x : FE) : ((x.canon.toNat : ℕ) : Fp) = x.toF := by
  rw [Verifier.FE.canon_toNat, ZMod.natCast_zmod_val]

theorem committed_cell (o : ZkOpening) {r col : ℕ} (hr : r < 2 ^ (o.logHeight + 1))
    (hc : col < zkCommittedWidth) :
    (o.committed.getD r #[]).getD col FE.zero = o.cell r col := by
  have hr' : r < o.committed.size := by simp [ZkOpening.committed, hr]
  rw [getD_eq_getElem_arr hr']
  have hc' : col < (o.committed[r]'hr').size := by simp [ZkOpening.committed]; exact hc
  rw [getD_eq_getElem_arr hc']
  simp [ZkOpening.committed]

theorem skelRow_getD (o : ZkOpening) (j : ℕ) {col : ℕ} (hc : col < zkSkelWidth) :
    (o.skelRow j).getD col 0 = (o.cell (2 * j) col).canon.toNat := by
  rw [getD_eq_getElem_arr (by simp [ZkOpening.skelRow, hc])]
  simp [ZkOpening.skelRow]

/-- **T_input's decodings are the opening's skeleton.**  For the shard with T_input whose PCS
object is `Close`: if T_input's committed rows (round `3`, matrix `0`) are the opening's exact
LDE `o.lde` (from `zkCommit_binding`), its decoded preprocessed polynomials take, at row `j` of
the trace domain `2^lh`, the skeleton cells `o.skelRow j`. -/
theorem inputBound_of_close {o : ZkOpening} {sh : ZkShard} {zeta : EF3} {rounds : List RoundClaim}
    (hS : zkShapeOK (o.logHeight + 1) sh.spec sh.proof = true)
    (hpre : sh.preRoot.isSome = sh.spec.withInput) (hw : sh.spec.withInput = true)
    (hm : mergeHidden (zkOpeningClaims sh zeta) sh.proof.hiddenOpenings = some rounds)
    (f : S12 → S12) (c : Challenger) (C : Committed)
    (hclose : Close (pcsOf f c rounds sh.proof.openingProof.toFri C))
    (hlh : o.logHeight + 1 < 32)
    (hrows : ∀ m < 2 ^ (o.logHeight + 2), C.input 3 0 m = Pcs.rowF (o.lde.getD m #[])) :
    InputBound o (oraclesOfZk C sh.spec.withInput sh.db) := by
  have S := zkShapeSizes_of hS
  obtain ⟨hM, rfl⟩ := mergeHidden_eq hm
  set pf := sh.proof
  have hk : 0 < sh.spec.zkAirs.length := by
    unfold ZkShardSpec.zkAirs zkShardAirs; split_ifs <;> simp
  have hdb0 : pf.degreeBits[0]! = o.logHeight + 1 := S.db_input hw
  obtain ⟨r, hp⟩ : ∃ r, sh.preRoot = some r := by
    rw [hw] at hpre; exact Option.isSome_iff_exists.1 hpre
  have hpidx : ((List.range sh.spec.zkAirs.length).filter fun i =>
      (sh.spec.zkAirs.getD i default).preWidth != 0) = [0] := by
    unfold ZkShardSpec.zkAirs; rw [hw]; exact zk_preIdx
  have hmats := zoc_mats_pre sh zeta hp
  rw [hpidx] at hmats
  have hb : 0 < ((zkOpeningClaims sh zeta).getD 3 default).mats.length := by rw [hmats]; simp
  have hmat : ((zkOpeningClaims sh zeta).getD 3 default).mats.getD 0 default =
      (⟨pf.degreeBits[0]!, [(zeta, (pf.instances[0]!).base.preprocessedLocal.getD #[]),
        (nextPoint (pf.degreeBits[0]! - 1) zeta,
          (pf.instances[0]!).base.preprocessedNext.getD #[])]⟩ : MatClaim) := by
    rw [hmats]; rfl
  have ha : 3 < (zkOpeningClaims sh zeta).length := by
    rw [zoc_length sh zeta hpre]; unfold permRoundZk; rw [hw]; simp
  have hpw : (sh.spec.zkAirs.getD 0 default).preWidth = zkSkelWidth := by
    unfold ZkShardSpec.zkAirs; rw [hw]; decide
  intro j hj col hcol
  have hcl : col < ((⟨pf.degreeBits[0]!, [(zeta, (pf.instances[0]!).base.preprocessedLocal.getD #[]),
      (nextPoint (pf.degreeBits[0]! - 1) zeta,
        (pf.instances[0]!).base.preprocessedNext.getD #[])]⟩ : MatClaim).points[0]'(by simp)).2.size := by
    simp only [List.getElem_cons_zero]; rw [S.preL 0 hk, hpw]; exact hcol
  obtain ⟨t, ht, hta, htb, htc⟩ := claim_term hM ha hb hmat (j := 0) (by simp) hcl
  simp only [hdb0, logBlowup] at ht
  set R := ((zkOpeningClaims sh zeta).zip pf.hiddenOpenings.toList).map fun p => mergeRnd p.1 p.2
  have hH : o.logHeight + 1 + 1 ∈ (pcsOf f c R pf.openingProof.toFri C).H :=
    (height_of_term (termsAt_lh ht).1).1 |> fun h => by
      have := (termsAt_lh ht).2; rw [this] at h; exact h
  have hrows' : ∀ m < 2 ^ (o.logHeight + 1 + 1), C.input t.a t.b m =
      Pcs.rowF ((ldeMatrix o.committed zkCommittedWidth (o.logHeight + 1)).getD m #[]) := by
    intro m hm'; rw [hta, htb]; exact hrows m hm'
  have hcw : t.c < zkCommittedWidth := by rw [htc]; unfold zkCommittedWidth; omega
  have hcol' := honest_col rfl rfl hclose hlh hH ht hcw hrows' (2 * j) (by
    rw [pow_succ]; omega)
  have hO : (oraclesOfZk C sh.spec.withInput sh.db).pre 0 col =
      decAt C 3 0 col (sh.db 0 + 1) := by simp [oraclesOfZk, hw]
  have hdb : sh.db 0 + 1 = o.logHeight + 1 + 1 := by
    show pf.degreeBits[0]! + 1 = _; rw [hdb0]
  rw [hO, hdb]
  have hdec := dec_eq_colPolyG hclose hH (by omega) (by omega) ht
  rw [hta, htb, htc] at hdec
  unfold decAt
  rw [hdec, ← ωF_succ_pow_two_mul (by omega) j]
  rw [hta, htb, htc] at hcol'
  rw [hcol', committed_cell o (by rw [pow_succ]; omega) (by unfold zkCommittedWidth; omega),
    skelRow_getD o j hcol, fe_toF_canon]

end Verifier.V4.ZkPcs
