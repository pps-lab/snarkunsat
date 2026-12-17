import Verifier.V4.Proof.Ipm.DetDefs

/-!
# Det step: the preprocessed rows are honest (`pre_rows`)

Shard `k`'s preprocessed root is the one the verifier computed
itself: `(preRootWithInput cnf).eval f` in the shard with `withInput` (shard `0`), else
`preRootRngOnly.eval f` — the latter only computed when there is more than one shard
(`R.hrootRng`), which holds since `withInput = (k == 0)` (`shardSpecs.go`: spec `i` has
`withInput = (i == 0)`; `X.R.hspecs`, `AcceptRun.specs_eq`).  Their calls are in the trace
(`R.hlogIn`, `R.hlogRng`, `X.hW`).  `extractC_merkleRoot` (`RootHonest.lean`) extracts the
honest rows `honestRows mats idx` at the root's creation, and `leafRow_eq` (`ExtractRow.lean`)
reads matrix `b`'s row `m` from leaf `m <<< s_b`; `X.C k`'s `input 2 b m` is exactly that
`leafRow` (`cStar`, `committedAt`, `inputAt`), once the claims' preprocessed dimensions
(`dimsOf ((X.OC k).getD 2 default)`) are shown to be `matDims mats`: one matrix per instance
with preprocessed columns — `[input (width 4, log-height inputDb+1), range (width 1,
log-height rangeBits+1 = 21)]` in shard `0`, `[range]` elsewhere — by `shapeOK` (`shape_pre`: `db 0 = inputDb`, `db last = rangeBits`;
`ShapeSizes.preL`: widths).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp
open Verifier.Hash (mgeom widthAt matDims honestRows matDims_heights isPow2_iff log2_pow')

/-! ## The shard layout: only shard `0` has the input table -/

theorem shardSpecs_go_withInput : ∀ (es : List ℕ) (start i : ℕ) (specs : List ShardSpec),
    shardSpecs.go start i es = some specs →
      ∀ j (hj : j < specs.length), specs[j].withInput = (i + j == 0)
  | [], start, i, specs, h => by
    simp only [shardSpecs.go, Option.some.injEq] at h; subst h; intro j hj; simp at hj
  | e :: es, start, i, specs, h => by
    simp only [shardSpecs.go] at h
    split_ifs at h
    rcases hg : shardSpecs.go (e + 1) (i + 1) es with _ | specs'
    · rw [hg] at h; simp at h
    · rw [hg] at h
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
      subst h
      intro j hj
      rcases j with _ | j
      · simp
      · simp only [List.getElem_cons_succ]
        rw [shardSpecs_go_withInput es _ _ _ hg j (by simpa using hj),
          show i + 1 + j = i + (j + 1) by omega]

namespace Ctx

variable (X : Ctx)

/-- Shard `k` has the input table iff `k = 0` (`shardSpecs.go`). -/
theorem withInput_eq {k : ℕ} (hk : k < X.n) : (X.sh k).spec.withInput = (k == 0) := by
  have hS := X.R.hspecs
  unfold shardSpecs at hS
  split_ifs at hS
  have hk' : k < X.R.shards.length := hk
  have hl : k < X.R.specs.length := by rw [← X.R.specs_eq, List.length_map]; exact hk'
  have h1 := shardSpecs_go_withInput _ _ _ _ hS k hl
  rw [zero_add] at h1
  rw [← h1]
  have e : X.sh k = X.R.shards[k]'hk' := by
    show X.R.shards.getD k default = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
  have h2 : X.R.specs[k]? = some (X.R.shards[k]'hk').spec := by
    rw [← X.R.specs_eq, List.getElem?_map, List.getElem?_eq_getElem hk']; rfl
  rw [List.getElem?_eq_getElem hl] at h2
  rw [e, Option.some.inj h2]

/-- Shard `k`'s preprocessed root is the one the verifier computed. -/
theorem preRoot_eq {k : ℕ} (hk : k < X.n) : (X.sh k).preRoot =
    if (X.sh k).spec.withInput then (preRootWithInput X.R.cnf).eval X.f else X.R.rootRng := by
  have h := X.sh_mem hk
  simp only [AcceptRun.shards, shardsOf, List.mem_map] at h
  obtain ⟨p, -, hp⟩ := h
  rw [← hp]
  rfl

theorem length_pairs : (X.R.specs.zip (X.R.certs.toList.map (·.proof))).length = X.n := by
  show _ = (List.map _ _).length
  rw [List.length_map]
  rfl

end Ctx

/-! ## Honest rows, read from a leaf -/

theorem ldeMatrix_size (rows : Array (Array FE)) (w n : ℕ) :
    (ldeMatrix rows w n).size = 2 ^ (n + 1) := by
  simp [ldeMatrix]

theorem ldeMatrix_row (rows : Array (Array FE)) (w n : ℕ) :
    ∀ row ∈ ldeMatrix rows w n, row.size = w := by
  intro row hrow
  simp only [ldeMatrix, Array.mem_map] at hrow
  obtain ⟨i, -, rfl⟩ := hrow
  simp

theorem ldeMatrix_row0 (rows : Array (Array FE)) (w n : ℕ) :
    ((ldeMatrix rows w n).getD 0 #[]).size = w := by
  have h0 : 0 < (ldeMatrix rows w n).size := by rw [ldeMatrix_size]; positivity
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0, Option.getD_some]
  exact ldeMatrix_row rows w n _ (Array.getElem_mem h0)

theorem max_pow2 (a b : ℕ) : max (2 ^ a) (2 ^ b) = 2 ^ max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_right (by norm_num) h)]
  · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_right (by norm_num) h)]

theorem lde_pow (rows : Array (Array FE)) (w n : ℕ) : isPow2 (ldeMatrix rows w n).size = true := by
  rw [ldeMatrix_size]; exact isPow2_iff.2 (by rw [log2_pow'])

theorem lde_wid (rows : Array (Array FE)) (w n : ℕ) :
    ∀ r ∈ ldeMatrix rows w n, r.size = ((ldeMatrix rows w n).getD 0 #[]).size := by
  intro r hr; rw [ldeMatrix_row0]; exact ldeMatrix_row _ _ _ r hr

section Trace

variable {t : Hist 6} {π : Equiv.Perm St12} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **Row `m` of matrix `b` of a verifier-computed tree, read from the leaves extracted at the
root's creation, is the honest row.** -/
theorem leafRow_honest {mats : List (Array (Array FE))} (hne : mats ≠ [])
    (hpow : ∀ m ∈ mats, isPow2 m.size = true)
    (hwid : ∀ m ∈ mats, ∀ r ∈ m, r.size = (m.getD 0 #[]).size)
    (hlog : ∀ e ∈ (merkleRoot mats).log (liftPerm12 π), logEntry12 e ∈ t)
    (hG : 0 < widthAt (matDims mats) (mgeom (matDims mats)).2.1)
    {L : ℕ} (hmax : (mats.map (·.size)).foldl max 0 = 2 ^ L)
    {b lb : ℕ} (hb : b < mats.length) (hsize : (mats.getD b #[]).size = 2 ^ lb) (hlb : lb ≤ L)
    {m : ℕ} (hm : m < 2 ^ lb) :
    leafRow t (digestBlk ((merkleRoot mats).eval (liftPerm12 π))) (matDims mats) (L - lb) b m =
      Pcs.rowF ((mats.getD b #[]).getD m #[]) := by
  have hpow2 : 2 ^ L = 2 ^ lb * 2 ^ (L - lb) := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (L - lb) := by positivity
  have hidx : m * 2 ^ (L - lb) < 2 ^ L := by
    rw [hpow2]; exact Nat.mul_lt_mul_of_pos_right hm hpos
  obtain ⟨-, he⟩ := extractC_merkleRoot ht hnc hne hpow hwid hlog (index := m * 2 ^ (L - lb))
    (by rw [hmax]; exact hidx) hG
  have hgeom : (mgeom (matDims mats)).2.1 = 2 ^ L := by
    show ((matDims mats).map (·.2)).foldl max 0 = _
    rw [matDims_heights, hmax]
  have hgb : mats[b] = mats.getD b #[] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl
  have hdb : ((matDims mats).getD b (0, 0)).2 = 2 ^ lb := by
    rw [matDims, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hb,
      Option.map_some, Option.getD_some, hgb, hsize]
  have key := leafRow_eq he (b := b) (s := L - lb) (by simpa [matDims] using hb)
    (by rw [hdb, hgeom, ← pow_add]; congr 1; omega) (by rw [hgeom, log2_pow']; omega)
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ hpos] at key
  rw [key]
  unfold honestRows
  dsimp only
  rw [hmax, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hb,
    Option.map_some, Option.getD_some, hgb, hsize, Nat.pow_div hlb (by norm_num),
    Nat.mul_div_cancel _ hpos]
  rfl

end Trace

/-- **Shard `k`'s preprocessed commitment holds the honest LDEs** of the public skeletons. -/
theorem pre_rows (X : Ctx) {k : ℕ} (hk : k < X.n) :
    ((X.sh k).spec.withInput = true → ∀ m < 2 ^ (inputDb X.R.run.cnf + 1),
        (X.C k).input 2 0 m =
          Pcs.rowF ((ldeMatrix (inputPreprocessed X.R.run.cnf) 4 (inputDb X.R.run.cnf)).getD m #[])) ∧
      ∀ m < 2 ^ (rangeBits + 1), (X.C k).input 2 (if (X.sh k).spec.withInput then 1 else 0) m =
        Pcs.rowF ((ldeMatrix rngPreprocessed 1 rangeBits).getD m #[]) := by
  have hS := X.shape hk
  have SZ := shapeSizes_of hS
  have hP := shape_pre hS
  set pre := (X.OC k).getD 2 default with hpre
  have hOC : X.OC k = openingClaims (X.sh k) (X.ch k).zeta := rfl
  have hin : ∀ b m, (X.C k).input 2 b m = leafRow X.t (digestBlk (X.sh k).preRoot) (dimsOf pre)
      (maxLhOf pre - lhOf (pre.mats.getD b default)) b m := fun b m => rfl
  have hpowL : ∀ (l : List (Array (Array FE))), (∀ m ∈ l, ∃ rows w n, m = ldeMatrix rows w n) →
      (∀ m ∈ l, isPow2 m.size = true) ∧ ∀ m ∈ l, ∀ r ∈ m, r.size = (m.getD 0 #[]).size := by
    intro l hl
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · obtain ⟨rows, w, n, rfl⟩ := hl m hm; exact lde_pow _ _ _
    · obtain ⟨rows, w, n, rfl⟩ := hl m hm; exact lde_wid _ _ _
  cases hw : (X.sh k).spec.withInput with
  | true =>
    have hroot : (X.sh k).preRoot = (merkleRoot [ldeMatrix (inputPreprocessed X.R.cnf) 4
        (inputDb X.R.cnf), ldeMatrix rngPreprocessed 1 rangeBits]).eval (liftPerm12 X.π) := by
      rw [X.preRoot_eq hk, hw]; rfl
    have hn : (X.sh k).spec.airs.length = 5 := by rw [numInst_eq, hw]; rfl
    have hdb0 : (X.sh k).proof.degreeBits[0]! = inputDb X.R.cnf := hP.1 hw
    have hdb4 : (X.sh k).proof.degreeBits[4]! = rangeBits := by have := hP.2; rw [hn] at this; exact this
    have hpl0 : (((X.sh k).proof.instances[0]!).base.preprocessedLocal.getD #[]).size = 4 := by
      rw [SZ.preL 0 (by omega)]; exact airs_input _ hw
    have hpl4 : (((X.sh k).proof.instances[4]!).base.preprocessedLocal.getD #[]).size = 1 := by
      rw [SZ.preL 4 (by omega)]; have := airs_rng (X.sh k); rw [hn] at this; exact this
    have hm : pre.mats = [⟨(X.sh k).proof.degreeBits[0]!, [((X.ch k).zeta,
          ((X.sh k).proof.instances[0]!).base.preprocessedLocal.getD #[]),
        (nextPoint (X.sh k).proof.degreeBits[0]! (X.ch k).zeta,
          ((X.sh k).proof.instances[0]!).base.preprocessedNext.getD #[])]⟩,
        ⟨(X.sh k).proof.degreeBits[4]!, [((X.ch k).zeta,
          ((X.sh k).proof.instances[4]!).base.preprocessedLocal.getD #[]),
        (nextPoint (X.sh k).proof.degreeBits[4]! (X.ch k).zeta,
          ((X.sh k).proof.instances[4]!).base.preprocessedNext.getD #[])]⟩] := by
      rw [hpre, hOC, oc_getD_mats_pre, preIdx_withInput _ hw]; rfl
    have hdims : dimsOf pre = matDims [ldeMatrix (inputPreprocessed X.R.cnf) 4 (inputDb X.R.cnf),
        ldeMatrix rngPreprocessed 1 rangeBits] := by
      rw [dimsOf, hm]
      simp only [List.map_cons, List.map_nil, matDims, ldeMatrix_size, ldeMatrix_row0,
        List.headD_cons, hpl0, hpl4, hdb0, hdb4]
      rfl
    have hmaxLh : maxLhOf pre = max (inputDb X.R.cnf + 1) (rangeBits + 1) := by
      rw [maxLhOf, hm]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.zero_max,
        hdb0, hdb4]
      rfl
    have hlh0 : lhOf (pre.mats.getD 0 default) = inputDb X.R.cnf + 1 := by
      rw [hm]; show (X.sh k).proof.degreeBits[0]! + logBlowup = _; rw [hdb0]; rfl
    have hlh1 : lhOf (pre.mats.getD 1 default) = rangeBits + 1 := by
      rw [hm]; show (X.sh k).proof.degreeBits[4]! + logBlowup = _; rw [hdb4]; rfl
    have hmax : ([ldeMatrix (inputPreprocessed X.R.cnf) 4 (inputDb X.R.cnf),
        ldeMatrix rngPreprocessed 1 rangeBits].map (·.size)).foldl max 0 =
          2 ^ max (inputDb X.R.cnf + 1) (rangeBits + 1) := by
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.zero_max,
        ldeMatrix_size, max_pow2]
    obtain ⟨hpow, hwid⟩ := hpowL [ldeMatrix (inputPreprocessed X.R.cnf) 4 (inputDb X.R.cnf),
        ldeMatrix rngPreprocessed 1 rangeBits] (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact ⟨_, _, _, rfl⟩)
    have hG : 0 < widthAt (matDims [ldeMatrix (inputPreprocessed X.R.cnf) 4 (inputDb X.R.cnf),
        ldeMatrix rngPreprocessed 1 rangeBits]) (mgeom (matDims [ldeMatrix (inputPreprocessed X.R.cnf) 4
          (inputDb X.R.cnf), ldeMatrix rngPreprocessed 1 rangeBits])).2.1 := by
      refine widthAt_pos (by simp [matDims]) fun d hd => ?_
      simp only [matDims, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        ldeMatrix_row0] at hd
      rcases hd with rfl | rfl <;> norm_num
    have hlog : ∀ e ∈ (merkleRoot [ldeMatrix (inputPreprocessed X.R.cnf) 4 (inputDb X.R.cnf),
        ldeMatrix rngPreprocessed 1 rangeBits]).log (liftPerm12 X.π), logEntry12 e ∈ X.t :=
      fun e he => X.hW e (X.R.hlogIn e he)
    refine ⟨fun _ m hm' => ?_, fun m hm' => ?_⟩
    · rw [hin, hroot, hdims, hmaxLh, hlh0]
      have key := leafRow_honest X.ht X.hnc (List.cons_ne_nil _ _) hpow hwid hlog hG hmax (b := 0)
        (lb := inputDb X.R.cnf + 1) (by simp only [List.length_cons]; omega)
        (by rw [List.getD_cons_zero]; exact ldeMatrix_size _ _ _) (le_max_left _ _) hm'
      rw [List.getD_cons_zero] at key
      exact key
    · show (X.C k).input 2 1 m = _
      rw [hin, hroot, hdims, hmaxLh, hlh1]
      have key := leafRow_honest X.ht X.hnc (List.cons_ne_nil _ _) hpow hwid hlog hG hmax (b := 1)
        (lb := rangeBits + 1) (by simp only [List.length_cons]; omega)
        (by rw [List.getD_cons_succ, List.getD_cons_zero]; exact ldeMatrix_size _ _ _)
        (le_max_right _ _) hm'
      rw [List.getD_cons_succ, List.getD_cons_zero] at key
      exact key
  | false =>
    have hk0 : k ≠ 0 := by
      have := X.withInput_eq hk; rw [hw] at this
      intro h0; rw [h0] at this; cases this
    have hgt : (X.R.specs.zip (X.R.certs.toList.map (·.proof))).length > 1 := by
      rw [X.length_pairs]; omega
    have hroot : (X.sh k).preRoot =
        (merkleRoot [ldeMatrix rngPreprocessed 1 rangeBits]).eval (liftPerm12 X.π) := by
      rw [X.preRoot_eq hk, hw]; exact X.R.hrootRng hgt
    have hn : (X.sh k).spec.airs.length = 4 := by rw [numInst_eq, hw]; rfl
    have hdb3 : (X.sh k).proof.degreeBits[3]! = rangeBits := by have := hP.2; rw [hn] at this; exact this
    have hpl3 : (((X.sh k).proof.instances[3]!).base.preprocessedLocal.getD #[]).size = 1 := by
      rw [SZ.preL 3 (by omega)]; have := airs_rng (X.sh k); rw [hn] at this; exact this
    have hm : pre.mats = [⟨(X.sh k).proof.degreeBits[3]!, [((X.ch k).zeta,
          ((X.sh k).proof.instances[3]!).base.preprocessedLocal.getD #[]),
        (nextPoint (X.sh k).proof.degreeBits[3]! (X.ch k).zeta,
          ((X.sh k).proof.instances[3]!).base.preprocessedNext.getD #[])]⟩] := by
      rw [hpre, hOC, oc_getD_mats_pre, preIdx_rngOnly _ hw]; rfl
    have hdims : dimsOf pre = matDims [ldeMatrix rngPreprocessed 1 rangeBits] := by
      rw [dimsOf, hm]
      simp only [List.map_cons, List.map_nil, matDims, ldeMatrix_size, ldeMatrix_row0,
        List.headD_cons, hpl3, hdb3]
      rfl
    have hmaxLh : maxLhOf pre = rangeBits + 1 := by
      rw [maxLhOf, hm]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.zero_max, hdb3]
      rfl
    have hlh0 : lhOf (pre.mats.getD 0 default) = rangeBits + 1 := by
      rw [hm]; show (X.sh k).proof.degreeBits[3]! + logBlowup = _; rw [hdb3]; rfl
    have hmax : ([ldeMatrix rngPreprocessed 1 rangeBits].map (·.size)).foldl max 0 = 2 ^ (rangeBits + 1) := by
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.zero_max,
        ldeMatrix_size]
    obtain ⟨hpow, hwid⟩ := hpowL [ldeMatrix rngPreprocessed 1 rangeBits] (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; exact ⟨_, _, _, rfl⟩)
    have hG : 0 < widthAt (matDims [ldeMatrix rngPreprocessed 1 rangeBits])
        (mgeom (matDims [ldeMatrix rngPreprocessed 1 rangeBits])).2.1 := by
      refine widthAt_pos (by simp [matDims]) fun d hd => ?_
      simp only [matDims, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        ldeMatrix_row0] at hd
      subst hd; norm_num
    have hlog : ∀ e ∈ (merkleRoot [ldeMatrix rngPreprocessed 1 rangeBits]).log (liftPerm12 X.π),
        logEntry12 e ∈ X.t :=
      fun e he => X.hW e (X.R.hlogRng hgt e he)
    refine ⟨fun h => absurd h Bool.false_ne_true, fun m hm' => ?_⟩
    show (X.C k).input 2 0 m = _
    rw [hin, hroot, hdims, hmaxLh, hlh0]
    have key := leafRow_honest X.ht X.hnc (List.cons_ne_nil _ _) hpow hwid hlog hG hmax (b := 0)
      (lb := rangeBits + 1) (by simp only [List.length_cons]; omega)
      (by rw [List.getD_cons_zero]; exact ldeMatrix_size _ _ _) le_rfl hm'
    rw [List.getD_cons_zero] at key
    exact key

end Verifier.V4.Ipm
