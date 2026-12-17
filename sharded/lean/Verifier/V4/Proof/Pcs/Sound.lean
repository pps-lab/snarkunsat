import Verifier.V4.Proof.Pcs.Exec

/-!
# Exec ⟹ math: an accepting PCS check gives the hypotheses of the FRI analysis

`pcs_consistent_pass`: if `pcsVerify rounds proof` accepts from challenger state `c` against
any `f`, and the committed rows `C` are what the Merkle checks of the run open
(`Committed.Agrees`), then the `Fri.Pcs` built from the run (`pcsOf`) is `Consistent`, and every
sampled query index passes (`passIdx omegaK3`).
-/

namespace Verifier.V4.Pcs

open Verifier.Fri Verifier.V4.Fri Finset Soundness.Model _root_.Verifier.V4.Challenger

/-! ## Terms and heights -/

theorem mem_termList {rounds : List RoundClaim} {t : Term} (ht : t ∈ termList rounds) :
    t.a < rounds.length ∧ t.b < (rounds.getD t.a default).mats.length ∧
      t.lh = ((rounds.getD t.a default).mats.getD t.b default).logSize + logBlowup := by
  simp only [termList, roundTerms, matTerms, List.mem_flatMap, List.mem_range, List.mem_map] at ht
  obtain ⟨a, ha, b, hb, p, -, c, -, rfl⟩ := ht
  exact ⟨ha, hb, rfl⟩

theorem le_foldl_max (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih (max a y)
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

theorem mem_heightsOf {rounds : List RoundClaim} {h : ℕ} :
    h ∈ heightsOf rounds ↔ ∃ rnd ∈ rounds, ∃ mat ∈ rnd.mats, mat.logSize + logBlowup = h := by
  simp only [heightsOf, List.mem_toFinset, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨mat, ⟨rnd, hr, hm⟩, rfl⟩; exact ⟨rnd, hr, mat, hm, rfl⟩
  · rintro ⟨rnd, hr, mat, hm, rfl⟩; exact ⟨mat, ⟨rnd, hr, hm⟩, rfl⟩

/-- The largest opened height. -/
def maxHeight (rounds : List RoundClaim) : ℕ :=
  List.foldl max 0 (rounds.flatMap fun r => r.mats.map (·.logSize + logBlowup))

theorem le_maxHeight {rounds : List RoundClaim} {rnd : RoundClaim} (hr : rnd ∈ rounds)
    {mat : MatClaim} (hm : mat ∈ rnd.mats) : mat.logSize + logBlowup ≤ maxHeight rounds :=
  (le_foldl_max _ 0).2 _ (List.mem_flatMap.2 ⟨rnd, hr, List.mem_map.2 ⟨mat, hm, rfl⟩⟩)

theorem maxLhOf_le_maxHeight {rounds : List RoundClaim} {rnd : RoundClaim} (hr : rnd ∈ rounds) :
    maxLhOf rnd ≤ maxHeight rounds := by
  suffices h : ∀ (l : List ℕ) (a : ℕ), a ≤ maxHeight rounds → (∀ x ∈ l, x ≤ maxHeight rounds) →
      l.foldl max a ≤ maxHeight rounds from
    h _ 0 (Nat.zero_le _) fun x hx => by
      obtain ⟨mat, hm, rfl⟩ := List.mem_map.1 hx
      exact le_maxHeight hr hm
  intro l
  induction l with
  | nil => intro a ha _; exact ha
  | cons y l ih =>
    intro a ha hl
    exact ih _ (max_le ha (hl y List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem _ hx)

theorem lh_le_maxLhOf {rnd : RoundClaim} {mat : MatClaim} (hm : mat ∈ rnd.mats) :
    mat.logSize + logBlowup ≤ maxLhOf rnd :=
  (le_foldl_max _ 0).2 _ (List.mem_map.2 ⟨mat, hm, rfl⟩)

theorem termsAt_lh {rounds : List RoundClaim} {h : ℕ} {t : Term} (ht : t ∈ termsAt rounds h) :
    t ∈ termList rounds ∧ t.lh = h := by
  simp only [termsAt, List.mem_filter, beq_iff_eq] at ht; exact ht

theorem height_of_term {rounds : List RoundClaim} {t : Term} (ht : t ∈ termList rounds) :
    t.lh ∈ heightsOf rounds ∧ t.lh ≤ maxHeight rounds ∧
      t.lh ≤ maxLhOf (rounds.getD t.a default) := by
  obtain ⟨ha, hb, hlh⟩ := mem_termList ht
  have hr : rounds.getD t.a default ∈ rounds := by
    rw [getD_eq_getElem_list ha]; exact List.getElem_mem _
  have hm : (rounds.getD t.a default).mats.getD t.b default ∈ (rounds.getD t.a default).mats := by
    rw [getD_eq_getElem_list hb]; exact List.getElem_mem _
  rw [hlh]
  exact ⟨mem_heightsOf.2 ⟨_, hr, _, hm, rfl⟩, le_maxHeight hr hm, lh_le_maxLhOf hm⟩

theorem foldl_add_eq_sum (l : List ℕ) (a : ℕ) :
    l.foldl (· + ·) a = a + ∑ t ∈ range l.length, l.getD t 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-! ## The reduced openings are the batched quotients of `Proof/Fri` -/

theorem xAt_eq {L h : ℕ} (hh : h ≤ L) (hL : L ≤ 32) (i : ℕ) :
    xAt L i h = ι3 7 * ptTop omegaK3 L i ^ 2 ^ (L - h) := queryPoint_eq_ptTop3 hh hL i

/-- **The reduced opening of height `h`**, computed by `openInput` from the opened rows, is
the batched quotient at the query's point, when the opened rows are the committed ones. -/
theorem accSum_eq_batched {rounds : List RoundClaim} (C : Committed) {input : Array BatchOpening}
    {L i h : ℕ} (alpha : K3) (hL : L ≤ 32) (hhL : h ≤ L)
    (hrow : ∀ t ∈ termsAt rounds h, pxOf input t = entryK (C.input t.a t.b (i >>> (L - h))) t.c)
    (hi : i < 2 ^ L) :
    accSum alpha (qt L i input) (termsAt rounds h) =
      (openingsOf rounds C).batched (ι3 7) alpha h (ptTop omegaK3 L i ^ 2 ^ (L - h)) := by
  rw [accSum_eq_sum, Openings.batched]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < (termsAt rounds h).length := mem_range.1 hk
  set t := (termsAt rounds h).getD k default with ht
  have htm : t ∈ termsAt rounds h := by
    rw [ht, getD_eq_getElem_list hk']; exact List.getElem_mem _
  obtain ⟨-, htlh⟩ := termsAt_lh htm
  have hj : i >>> (L - h) < 2 ^ h := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      Nat.add_sub_cancel' hhL]
    exact hi
  have hpt := pt_pow hhL hL i
  simp only [qt, Openings.quot, openingsOf, ← ht]
  rw [htlh, xAt_eq hhL hL, hpt, colFun_pt (by omega) _ _ hj, hrow t htm]

/-! ## The theorem -/

theorem array_foldl_add_eq_sum (A : Array ℕ) :
    A.foldl (· + ·) 0 = ∑ t ∈ range A.size, A.getD t 0 := by
  rw [← Array.foldl_toList, foldl_add_eq_sum, zero_add, Array.length_toList]
  refine sum_congr rfl fun t ht => ?_
  rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_toList]

/-- The facts about the arities and the log-sizes that `pcsVerify` checks, in the terms of `Proof/Fri`. -/
theorem run_facts {f : S12 → S12} {c : Challenger} {rounds : List RoundClaim} {proof : FriProof}
    (A : PcsAccepts f c rounds proof) (C : Committed) :
    let d := (pcsOf f c rounds proof C).run
    d.Valid ∧ (logAritiesOf proof).size = proof.commitPhaseCommits.size ∧
      ∀ q ∈ proof.queryProofs, ∀ r < d.R, (q.commitPhaseOpenings[r]!).logArity = d.la r := by
  intro d
  have hn : 0 < proof.queryProofs.size := by rw [A.num_queries]; decide
  have hq0 : proof.queryProofs[0] ∈ proof.queryProofs := Array.getElem_mem hn
  have hLA := A.arities _ hq0
  have hsz : (logAritiesOf proof).size = proof.commitPhaseCommits.size := by
    rw [← hLA, Array.size_map, A.rounds_size _ hq0]
  refine ⟨?_, hsz, fun q hq r hr => ?_⟩
  · show (∑ t ∈ range proof.commitPhaseCommits.size, laOf proof t) + 1 = logMaxOf proof
    rw [logMaxOf, array_foldl_add_eq_sum, hsz]
    rfl
  · have hr' : r < q.commitPhaseOpenings.size := by rw [A.rounds_size q hq]; exact hr
    show (q.commitPhaseOpenings[r]!).logArity = (logAritiesOf proof).getD r 0
    rw [← A.arities q hq, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_eq_getElem hr', getElem!_pos q.commitPhaseOpenings r hr']
    rfl

/-- **Exec ⟹ math.**  If `pcsVerify rounds proof` accepts from challenger state `c` against
`f` (some matrix opened), and the committed rows `C` are what the run's Merkle checks open,
then the `Fri.Pcs` of the run is `Consistent` and every sampled query index passes. -/
theorem pcs_consistent_pass {f : S12 → S12} {c : Challenger} {rounds : List RoundClaim}
    {proof : FriProof} (hacc : (((pcsVerify rounds proof).run c).eval f).1 = true)
    (hne : (!rounds.all (·.mats.isEmpty)) = true) (C : Committed)
    (hC : C.Agrees f (pcsLog f c rounds proof) rounds proof) :
    (pcsOf f c rounds proof C).Consistent ∧
      ∀ j < numQueries, (pcsChallenges f c rounds proof).idxs.getD j 0 ∈
        (pcsOf f c rounds proof C).passIdx omegaK3 := by
  have A := pcsVerify_spec hacc
  obtain ⟨hv, -, hla⟩ := run_facts A C
  set ch := pcsChallenges f c rounds proof with hch
  set P := pcsOf f c rounds proof C with hP
  have hL : logMaxOf proof = maxHeight rounds := A.logMax_eq hne
  have hL32 : logMaxOf proof ≤ 32 := A.logMax_le
  refine ⟨⟨hv, seven_ne_zero_K3, fun _ _ => rfl⟩, fun j hj => ?_⟩
  obtain ⟨ro, folded, hoi, hoiW, hvq, hvqW, hfin⟩ := A.query j hj
  set i := ch.idxs.getD j 0 with hi_def
  set q := proof.queryProofs.getD j default with hq_def
  have hqmem : q ∈ proof.queryProofs := by
    have hj' : j < proof.queryProofs.size := by rw [A.num_queries]; exact hj
    rw [hq_def, getD_eq_getElem_arr hj']; exact Array.getElem_mem hj'
  have hi : i < 2 ^ logMaxOf proof := sampleIdxs_lt f _ hj _
  have OI := openInput_spec hoi hoiW
  -- the opened rows are the committed ones
  have hrow : ∀ h, ∀ t ∈ termsAt rounds h,
      pxOf q.inputProof t = entryK (C.input t.a t.b (i >>> (logMaxOf proof - h))) t.c := by
    intro h t ht
    obtain ⟨htl, rfl⟩ := termsAt_lh ht
    obtain ⟨ha, hb, hlh⟩ := mem_termList htl
    obtain ⟨-, -, hM⟩ := height_of_term htl
    have hr : rounds.getD t.a default ∈ rounds := by
      rw [getD_eq_getElem_list ha]; exact List.getElem_mem _
    have hML := maxLhOf_le_maxHeight hr
    obtain ⟨hmv, hmW⟩ := OI.merkle t.a ha
    have := hC.input t.a ha _ _ _ hmv hmW t.b (by rw [OI.osize t.a ha]; exact hb)
    rw [pxOf, this, ← Nat.shiftRight_add]
    congr 3
    rw [lhOf, ← hlh]
    omega
  have hhL : ∀ p ∈ ro, p.1 ≤ logMaxOf proof := by
    intro p hp
    obtain ⟨rnd, hr, mat, hm, hh⟩ := mem_heightsOf.1 ((OI.heights p.1).2 ⟨p.2, hp⟩)
    rw [hL, ← hh]; exact le_maxHeight hr hm
  have hval : ∀ p ∈ ro, p.2.toK3 =
      P.run.input p.1 (ptTop omegaK3 (logMaxOf proof) i ^ 2 ^ (logMaxOf proof - p.1)) := by
    intro p hp
    rw [OI.value p hp]
    exact accSum_eq_batched C _ hL32 (hhL p hp) (hrow p.1) hi
  have hzero : ∀ hh, (∀ v, (hh, v) ∉ ro) → ∀ y, P.run.input hh y = 0 := by
    intro hh hno y
    have hnil : termsAt rounds hh = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro t ht
      obtain ⟨htl, rfl⟩ := termsAt_lh ht
      obtain ⟨v, hv'⟩ := (OI.heights t.lh).1 (height_of_term htl).1
      exact hno v hv'
    show (openingsOf rounds C).batched (ι3 7) ch.alpha.toK3 hh y = 0
    simp [Openings.batched, openingsOf, hnil]
  obtain ⟨hpass, hlast, hreach⟩ := verifyQuery_spec (d := P.run) C.fri hvq hvqW rfl hL32 hv
    (A.rounds_size q hqmem).symm (fun r hr => hla q hqmem r hr) (fun r _ => rfl) (fun r _ => rfl)
    (fun r hr => hC.fri r hr) hi OI.sorted hval hzero
  classical
  simp only [Pcs.passIdx, Finset.mem_filter]
  refine ⟨mem_range.2 hi, ⟨?_, ?_, hpass, ?_⟩⟩
  · intro h hh
    obtain ⟨v, hv'⟩ := (OI.heights h).1 hh
    exact hreach _ hv'
  · intro h hh k hk
    have hk' : k < (termsAt rounds h).length := hk
    set t := (termsAt rounds h).getD k default with ht
    have htm : t ∈ termsAt rounds h := by
      rw [ht, getD_eq_getElem_list hk']; exact List.getElem_mem _
    obtain ⟨htl, htlh⟩ := termsAt_lh htm
    have hhL' : h ≤ logMaxOf proof := by
      rw [hL, ← htlh]; exact (height_of_term htl).2.1
    have := OI.avoid t htl
    rw [htlh, xAt_eq hhL' hL32] at this
    exact this
  · exact hlast.symm.trans hfin

end Verifier.V4.Pcs
