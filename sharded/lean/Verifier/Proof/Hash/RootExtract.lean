import Verifier.Proof.Hash.Root
import Verifier.Proof.Hash.Open

/-!
# The verifier-computed root extracts to the honest rows

`merkleRoot_extract'`: if the verifier computed `root = merkleRoot mats` (all its calls in the
trace) and `root` is absorbed by the duplex call `x'`, then from the history before `x'`
first occurs, `extractRows` at any leaf index returns the honest rows of `mats`.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.Hash

open OracleComp

section Geometry

variable {mats : List (Array (Array FE))}

theorem matDims_heights (mats : List (Array (Array FE))) :
    (matDims mats).map (·.2) = mats.map (·.size) := by
  simp [matDims]

theorem mrMax_pow (hne : mats ≠ []) (hpow : ∀ m ∈ mats, isPow2 m.size = true) :
    mrMax mats = 2 ^ log2 (mrMax mats) ∧ mrMax mats ∈ mats.map (·.size) := by
  have hne' : mats.map (·.size) ≠ [] := by simpa using hne
  have hpow' : ∀ h ∈ mats.map (·.size), isPow2 h = true := by
    intro h hh; obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hh; exact hpow m hm
  have hmem := maxH_mem hne' hpow'
  exact ⟨isPow2_iff.1 (hpow' _ hmem), hmem⟩

/-- Below a power of two `M = 2^L`, the leaf index divided by `2^l` is a valid node index. -/
theorem idx_lt {M L index l : ℕ} (hM : M = 2 ^ L) (hidx : index < M) (hl : l ≤ L) :
    index / 2 ^ l < M / 2 ^ l := by
  apply Nat.div_lt_div_of_lt_of_dvd _ hidx
  rw [hM]; exact Nat.pow_dvd_pow 2 hl

/-- A matrix of height `h = 2^a ≤ M = 2^L`: row `index / (M / h)` exists. -/
theorem row_lt {M L h index : ℕ} (hM : M = 2 ^ L) (hidx : index < M) (hh : isPow2 h = true)
    (hle : h ≤ M) : index / (M / h) < h ∧ M / h = 2 ^ (L - log2 h) := by
  have ha := isPow2_iff.1 hh
  set a := log2 h
  have hal : a ≤ L := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (by rw [← ha, ← hM]; exact hle)
  have hdiv : M / h = 2 ^ (L - a) := by rw [hM, ha, Nat.pow_div hal (by norm_num)]
  refine ⟨?_, hdiv⟩
  rw [hdiv]
  have := idx_lt hM hidx (show L - a ≤ L by omega)
  rw [hM, Nat.pow_div (by omega) (by norm_num), show L - (L - a) = a by omega] at this
  rw [ha]; exact this

theorem mrSteps_eq (π : Equiv.Perm St) (mats : List (Array (Array FE))) (index n : ℕ) :
    mrSteps π mats index n = (List.range n).reverse.map fun k =>
      (index / 2 ^ k % 2 == 1,
       mrNode π mats k (if index / 2 ^ k % 2 = 0 then index / 2 ^ k + 1 else index / 2 ^ k - 1),
       if (mats.map (·.size)).contains (mrMax mats / 2 ^ (k + 1)) then
         some ((mrRows mats (mrMax mats / 2 ^ (k + 1)) (index / 2 ^ (k + 1))).map FE.toF)
       else none) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mrSteps, ih, List.range_succ, List.reverse_append]; rfl

theorem matDims_getD {i : ℕ} (hi : i < mats.length) :
    (matDims mats).getD i (0, 0) = ((mats.getD i #[]).getD 0 #[] |>.size, (mats.getD i #[]).size) := by
  simp [matDims, List.getD_eq_getElem?_getD, hi]

/-- A row of a matrix has the matrix's width. -/
theorem rowsize (hwid : ∀ m ∈ mats, ∀ r ∈ m, r.size = (m.getD 0 #[]).size) {i r : ℕ}
    (hi : i < mats.length) (hr : r < (mats.getD i #[]).size) :
    ((mats.getD i #[]).getD r #[]).size = ((matDims mats).getD i (0, 0)).1 := by
  rw [matDims_getD hi]
  have hm : mats.getD i #[] ∈ mats := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  apply hwid _ hm
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr]
  exact Array.getElem_mem hr

theorem length_mrRows (hwid : ∀ m ∈ mats, ∀ r ∈ m, r.size = (m.getD 0 #[]).size) {h r : ℕ}
    (hr : r < h) : (mrRows mats h r).length = widthAt (matDims mats) h := by
  unfold mrRows widthAt mgeom
  rw [matDims_heights]
  simp only [List.length_flatMap, Array.length_toList]
  congr 1
  refine List.map_congr_left fun ih hih => ?_
  obtain ⟨hm, hh⟩ := List.mem_filter.1 hih
  obtain ⟨h1, h2⟩ := mem_tallestFirst.1 hm
  simp only [List.length_map] at h1
  have hsz : (mats.getD ih.1 #[]).size = ih.2 := by
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some,
      Option.some.injEq] at h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some, h2]
  simp only [beq_iff_eq] at hh
  exact rowsize hwid h1 (by rw [hsz, hh]; exact hr)

end Geometry

section Trace

variable {t : Hist} {π : Equiv.Perm St} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **The verifier-computed root extracts to the honest rows.** -/
theorem merkleRoot_extract' {mats : List (Array (Array FE))} (hne : mats ≠ [])
    (hpow : ∀ m ∈ mats, isPow2 m.size = true)
    (hwid : ∀ m ∈ mats, ∀ r ∈ m, r.size = (m.getD 0 #[]).size)
    (hlog : ∀ e ∈ (merkleRoot mats).log (liftPerm π), logEntry e ∈ t)
    {index : ℕ} (hidx : index < (mats.map (·.size)).foldl max 0) {x' : St}
    (hx' : AbsorbedIn π t (digestBlk ((merkleRoot mats).eval (liftPerm π))) x') :
    extractRows (t.take (firstIdx t x')) (digestBlk ((merkleRoot mats).eval (liftPerm π)))
      (matDims mats) index = some (honestRows mats index) := by
  -- the geometry
  obtain ⟨hM, hMmem⟩ := mrMax_pow hne hpow
  have hidx' : index < mrMax mats := hidx
  have hpowH : ∀ h ∈ mats.map (·.size), isPow2 h = true := by
    intro h hh; obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hh; exact hpow m hm
  -- the program
  obtain ⟨-, -, hnode, hcalls⟩ := mr_fold π mats (log2 (mrMax mats))
  have heval : digestBlk ((merkleRoot mats).eval (liftPerm π)) = mrNode π mats (log2 (mrMax mats)) 0 := by
    rw [merkleRoot_eq, Prog.eval_bind, Prog.eval_pure]
    exact hnode 0 (by nth_rewrite 1 [hM]; rw [Nat.div_self (by positivity)]; norm_num)
  have hlogsub : ∀ l ≤ log2 (mrMax mats), ∀ i < mrMax mats / 2 ^ l, ∀ y ∈ mrCalls π mats l i,
      y ∈ ((merkleRoot mats).log (liftPerm π)).map (·.1.toSt) := by
    intro l hl i hi y hy
    rw [merkleRoot_eq, Prog.log_bind, List.map_append]
    exact List.mem_append_left _ (hcalls l hl i hi y hy)
  -- the path
  set G0 := (mrRows mats (mrMax mats) index).map FE.toF with hG0
  set ss := mrSteps π mats index (log2 (mrMax mats)) with hss
  have hroot : digestBlk ((merkleRoot mats).eval (liftPerm π)) = mroot π G0 ss := by
    rw [heval, mroot_mrSteps, Nat.div_eq_of_lt (lt_of_lt_of_eq hidx' hM)]
  have hin : ∀ y ∈ mcalls π G0 ss, y ∈ t.map inp := by
    intro y hy
    obtain ⟨l, hl, hy⟩ := mcalls_mrSteps π mats index (log2 (mrMax mats)) y hy
    exact mem_inputs_of_log hlog (hlogsub l hl _ (idx_lt hM hidx' hl) y hy)
  rw [hroot] at hx' ⊢
  have hext := mroot_extract' ht hnc hin (m := firstIdx t x')
    (fun y hy => mcalls_before' ht hnc hin hx' y hy)
  -- the shape and the split
  have hhts := matDims_heights mats
  have hneD : (matDims mats).map (·.2) ≠ [] := by rw [hhts]; simpa using hne
  have hpowD : ∀ h ∈ (matDims mats).map (·.2), isPow2 h = true := by rw [hhts]; exact hpowH
  have hW : widthAt (matDims mats) (mgeom (matDims mats)).2.1 = G0.length := by
    rw [hG0, List.length_map, length_mrRows hwid hidx']
    simp only [mgeom, hhts]; rfl
  have hS : mshape (matDims mats) index = ss.map fun s => (s.1, s.2.2.map List.length) := by
    rw [mshape_eq, hhts, hss, mrSteps_eq, List.map_map,
      show (mats.map (·.size)).foldl max 0 = mrMax mats from rfl]
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_reverse, List.mem_range] at hk
    simp only [Function.comp_apply]
    split_ifs
    · simp only [Option.map_some, List.length_map]
      rw [length_mrRows hwid (idx_lt hM hidx' (show k + 1 ≤ log2 (mrMax mats) by omega))]
    · rfl
  -- the rows of matrix `i` at the leaf
  set rowOf : ℕ → List Fp := fun i => ((mats.getD i #[]).getD
    (index / (mrMax mats / (mats.getD i #[]).size)) #[]).toList.map FE.toF with hrowOf
  have hsizeOf : ∀ ih ∈ tallestFirst (mats.map (·.size)), (mats.getD ih.1 #[]).size = ih.2 := by
    intro ih hm
    obtain ⟨h1, h2⟩ := mem_tallestFirst.1 hm
    simp only [List.length_map] at h1
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some,
      Option.some.injEq] at h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some, h2]
  have hA : assemble (matDims mats) G0 (ss.map fun s => s.2.2) = honestRows mats index := by
    refine (assemble_gen rowOf ?_ hneD hpowD ?_ ?_).trans ?_
    · -- widths
      intro i hi
      simp only [List.length_map, matDims] at hi
      have hle : (mats.getD i #[]).size ≤ mrMax mats := by
        have : (mats.getD i #[]).size ∈ mats.map (·.size) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩
        exact (foldl_max_spec _ 0).2.1 _ this
      have hp : isPow2 (mats.getD i #[]).size = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hpow _ (List.getElem_mem hi)
      simp only [hrowOf, List.length_map, Array.length_toList]
      exact rowsize hwid hi (row_lt hM hidx' hp hle).1
    · -- the leaf group
      rw [hG0, hhts]
      unfold mrRows
      rw [List.map_flatMap]
      refine List.flatMap_congr fun ih hih => ?_
      obtain ⟨hm, hh⟩ := List.mem_filter.1 hih
      simp only [beq_iff_eq] at hh
      simp only [hrowOf, hsizeOf ih hm, hh]
      rw [Nat.div_self (by rw [hM]; positivity), Nat.div_one]
    · -- the injected groups
      intro h hh hmax
      rw [hhts] at hh hmax ⊢
      obtain ⟨k, hk, hkh⟩ := getD_steps (by simpa using hne) hpowH hh hmax
        (fun k => (if (mats.map (·.size)).contains (mrMax mats / 2 ^ (k + 1)) then
          some ((mrRows mats (mrMax mats / 2 ^ (k + 1)) (index / 2 ^ (k + 1))).map FE.toF)
          else none))
      have hmx : (mats.map (·.size)).foldl max 0 = mrMax mats := rfl
      rw [hmx] at hk hkh hmax ⊢
      rw [hss, mrSteps_eq, List.map_map]
      refine hk.trans ?_
      have hkL : 2 ^ (k + 1) ∣ mrMax mats := by
        have h0 : 0 < h := by
          have := isPow2_iff.1 (hpowH h hh); rw [this]; positivity
        have : 2 ^ (k + 1) ≤ mrMax mats := by
          by_contra hc
          rw [Nat.div_eq_of_lt (by omega)] at hkh; omega
        have hkle : k + 1 ≤ log2 (mrMax mats) := by
          rw [hM] at this
          exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
        rw [hM]; exact Nat.pow_dvd_pow 2 hkle
      have hMh : mrMax mats / h = 2 ^ (k + 1) := by
        rw [← hkh, Nat.div_div_self hkL (by rw [hM]; positivity)]

      rw [hkh, ite_eq_left (List.elem_iff.2 hh)]
      congr 1
      unfold mrRows
      rw [List.map_flatMap]
      refine List.flatMap_congr fun ih hih => ?_
      obtain ⟨hm, hh'⟩ := List.mem_filter.1 hih
      simp only [beq_iff_eq] at hh'
      simp only [hrowOf, hsizeOf ih hm, hh', hMh]
    · apply List.ext_getElem
      · simp [matDims, honestRows]
      intro i h1 h2
      simp only [List.length_map, List.length_range, matDims] at h1
      simp [hrowOf, honestRows, List.getD_eq_getElem?_getD, h1, mrMax]
  unfold extractRows
  rw [hW, hS, hext]
  simp only [Option.map_some]
  rw [hA]

end Trace

end Verifier.Hash
