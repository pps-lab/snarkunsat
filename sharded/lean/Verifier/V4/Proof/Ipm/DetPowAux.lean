import Verifier.V4.Proof.Ipm.DetOps

/-!
# Det step `not_far`: helpers (the proof-of-work call's absorbed list, `passIdx` congruence)

* `PowAux.passIdx_congr`: the passing query indices depend on the commit phase only up to its
  last round;
* the shape of shard `k`'s proof-of-work transcript `X.encP k`: its length
  `lenFri m + 7R + 4`, the rounds, arities, commit-phase roots and final polynomial `pcsAt`
  reads off it;
* the fields of `pcsAt` and of `X.P k` (definitional).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Verifier.Fri Finset

namespace PowAux

/-! ## The passing indices depend on the rounds before `R` only -/

section Congr

variable {K : Type*} [Field K] [DecidableEq K]

/-- The layers up to round `R` only depend on the rounds before `R`. -/
theorem layer_congr {d1 d2 : Fri.Run K} (hL : d1.L = d2.L) (hla : ∀ r, d1.la r = d2.la r)
    (hin : d1.input = d2.input) (hR : d1.R = d2.R) (hg : ∀ r < d1.R, d1.g r = d2.g r)
    (hb : ∀ r < d1.R, d1.beta r = d2.beta r) : ∀ r ≤ d1.R, d1.layer r = d2.layer r := by
  have he : ∀ r, d1.e r = d2.e r := fun r => Finset.sum_congr rfl fun t _ => hla t
  have hh : ∀ r, d1.height r = d2.height r := fun r => by unfold Fri.Run.height; rw [hL, he]
  intro r
  induction r with
  | zero => intro _; simp only [Fri.Run.layer, hin, hL]
  | succ r _ =>
    intro hr
    funext y
    simp only [Fri.Run.layer, hg r (by omega), hh, hla, hb r (by omega), hin]

/-- **The passing indices** only depend on the commit phase up to its last round. -/
theorem passIdx_congr {P1 P2 : Pcs K} (hL : P1.run.L = P2.run.L)
    (hla : ∀ r, P1.run.la r = P2.run.la r) (hin : P1.run.input = P2.run.input)
    (hR : P1.run.R = P2.run.R) (hg : ∀ r < P1.run.R, P1.run.g r = P2.run.g r)
    (hb : ∀ r < P1.run.R, P1.run.beta r = P2.run.beta r) (hf : P1.run.final = P2.run.final)
    (hop : P1.op = P2.op) (hs : P1.shift = P2.shift) (hH : P1.H = P2.H) (ω : ℕ → K) :
    P1.passIdx ω = P2.passIdx ω := by
  classical
  have he : ∀ r, P1.run.e r = P2.run.e r := fun r => Finset.sum_congr rfl fun t _ => hla t
  have hh : ∀ r, P1.run.height r = P2.run.height r := fun r => by
    unfold Fri.Run.height; rw [hL, he]
  have hlay := layer_congr hL hla hin hR hg hb
  unfold Pcs.passIdx
  rw [hL]
  refine Finset.filter_congr fun i _ => ?_
  unfold Pcs.QueryPass Fri.Run.Pass
  rw [← hL, hH, hop, hs, ← hR, hf]
  simp only [hh, he]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun r hr => ?_, ?_⟩
    · rw [← hg r hr, ← hlay r hr.le]; exact h3 r hr
    · rw [← hlay _ le_rfl]; exact h4
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun r hr => ?_, ?_⟩
    · rw [hg r hr, hlay r hr.le]; exact h3 r hr
    · rw [hlay _ le_rfl]; exact h4

end Congr

/-! ## Small encodings -/

theorem airs_len (s : ShardSpec) : s.airs.length = 4 ∨ s.airs.length = 5 := by
  unfold ShardSpec.airs; cases s.withInput
  · left; rfl
  · right; rfl

theorem airs_w (s : ShardSpec) : (s.airs.length == 5) = s.withInput := by
  unfold ShardSpec.airs; cases s.withInput <;> rfl

theorem len_encCommit_one {cm : Array Digest} (h : cm.size = 1) : (encCommit cm).length = 6 := by
  rw [encCommit_one h]; rfl

theorem cpc_getElem! {pf : FriProof} {j : ℕ} (hj : j < pf.commitPhaseCommits.size) :
    pf.commitPhaseCommits[j]! = pf.commitPhaseCommits.getD j #[] := by
  rw [getElem!_pos pf.commitPhaseCommits j hj, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hj, Option.getD_some]

theorem encQs_split {pf : FriProof} (hfin : pf.finalPoly.size = 1) :
    encQs pf = encEF (pf.finalPoly.getD 0 EF3.zero) ++
      ((logAritiesOf pf).toList.map fun a => (FE.ofNat a).toF) ++ [pf.queryPowWitness.toF] := by
  have h1 : pf.finalPoly.toList.length = 1 := by simp [hfin]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h1
  have hga : pf.finalPoly.getD 0 EF3.zero = a := by
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ha]; rfl
  unfold encQs
  rw [ha, hga]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, encEF]
  congr 2
  induction (logAritiesOf pf).toList with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl


/-! ## The proof-of-work call's absorbed list -/

section Enc

variable (X : Ctx) {k : ℕ} (hk : k < X.n)
include hk

theorem acc_facts : (X.pf k).finalPoly.size = 1 ∧ (logAritiesOf (X.pf k)).size = X.nR k ∧
    ∀ a ∈ logAritiesOf (X.pf k), a ≤ 3 := by
  have A := pcsVerify_spec (X.pcs_acc hk)
  exact ⟨A.final_size, (run_facts A (X.C k)).2.1, fun a ha => (A.arity_range a ha).2⟩

theorem len_encF : (X.encF k).length = lenFri (X.sh k).spec.airs.length := by
  have hS := X.shape hk
  have hco := X.commits hk
  have F := shapeFacts_of hS
  have hlen := len_encPreAlpha (X.sh k) X.R.shared (main_size hco) (perm_size hco) F.term_size
    (terms_some hS)
  unfold Ctx.encF Ctx.encZ Ctx.encA Ctx.OC
  rw [List.length_append, List.length_append, hlen, len_encCommit_one (quot_size hco),
    length_encClaims (shapeSizes_of hS)]
  unfold lenFri lenZeta
  rw [airs_w]

theorem len_roots : ∀ n ≤ X.nR k,
    ((List.range n).flatMap fun j => encCommit (X.pf k).commitPhaseCommits[j]!).length = 6 * n
  | 0, _ => rfl
  | n + 1, hn => by
    have hc1 : ((X.pf k).commitPhaseCommits.getD n #[]).size = 1 :=
      fri_commit_size (X.commits hk) n hn
    rw [List.range_succ, List.flatMap_append, List.length_append, len_roots n (by omega),
      List.flatMap_singleton, cpc_getElem! hn, len_encCommit_one hc1]
    ring

omit hk in
theorem encA_prefix_encP : X.encA k <+: X.encP k := by
  simp only [Ctx.encP, Ctx.encF, Ctx.encZ, List.append_assoc]
  exact List.prefix_append _ _

omit hk in
theorem encF_prefix_encP : X.encF k <+: X.encP k := by
  simp only [Ctx.encP, List.append_assoc]
  exact List.prefix_append _ _

theorem bK_encP : bK (X.encP k) 0 = (X.sh k).spec.airs.length :=
  (batch_fields X hk [] (bs := [X.encP k]) (by simpa using encA_prefix_encP X)).2.1

theorem len_encQs : (encQs (X.pf k)).length = X.nR k + 4 := by
  obtain ⟨hfin, hsz, -⟩ := acc_facts X hk
  rw [encQs_split hfin, List.length_append, List.length_append, length_encEF, List.length_map,
    Array.length_toList, hsz, List.length_singleton]
  omega

theorem len_encFR : (X.encF k ++ (List.range (X.nR k)).flatMap
    (fun j => encCommit (X.pf k).commitPhaseCommits[j]!)).length =
      lenFri (X.sh k).spec.airs.length + 6 * X.nR k := by
  rw [List.length_append, len_encF X hk, len_roots X hk _ le_rfl]

theorem len_encP : (X.encP k).length = lenFri (X.sh k).spec.airs.length + 7 * X.nR k + 4 := by
  unfold Ctx.encP
  rw [List.length_append, len_encFR X hk, len_encQs X hk]
  ring

theorem roundsOf_encP : roundsOf (X.encP k) = X.nR k := by
  unfold roundsOf
  rw [len_encP X hk, bK_encP X hk]
  omega

theorem rd_encP_qs (j : ℕ) :
    rd (X.encP k) (lenFri (X.sh k).spec.airs.length + 6 * X.nR k + j) = rd (encQs (X.pf k)) j := by
  unfold Ctx.encP
  rw [← len_encFR X hk, rd_append_right]

theorem efAt_encP_final :
    efAt (X.encP k) (lenFri (X.sh k).spec.airs.length + 6 * X.nR k) =
      ((X.pf k).finalPoly.getD 0 EF3.zero).toK3 := by
  obtain ⟨hfin, -, -⟩ := acc_facts X hk
  have e : X.encP k = (X.encF k ++ (List.range (X.nR k)).flatMap
      (fun j => encCommit (X.pf k).commitPhaseCommits[j]!)) ++ encQs (X.pf k) := rfl
  have h0 := efAt_append (X.encF k ++ (List.range (X.nR k)).flatMap
      (fun j => encCommit (X.pf k).commitPhaseCommits[j]!)) (encQs (X.pf k)) 0
  rw [Nat.add_zero] at h0
  rw [e, ← len_encFR X hk, h0, encQs_split hfin, List.append_assoc, efAt_encEF]

theorem lasOf_encP {r : ℕ} (hr : r < X.nR k) : lasOf (X.encP k) r = laOf (X.pf k) r := by
  obtain ⟨hfin, hsz, har⟩ := acc_facts X hk
  unfold lasOf
  rw [roundsOf_encP X hk, bK_encP X hk, Nat.add_assoc, rd_encP_qs X hk, encQs_split hfin,
    rd_append_left (by rw [List.length_append, length_encEF, List.length_map,
      Array.length_toList, hsz]; omega), show 3 + r = (encEF
      ((X.pf k).finalPoly.getD 0 EF3.zero)).length + r from rfl, rd_append_right]
  have hr' : r < (logAritiesOf (X.pf k)).size := by rw [hsz]; exact hr
  unfold rd laOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem hr', Option.map_some, Option.getD_some, FE.toF_ofNat,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr', Option.getD_some]
  have : (logAritiesOf (X.pf k))[r] ≤ 3 := har _ (Array.getElem_mem hr')
  exact val_small (by omega)

theorem friRoot_encP {r : ℕ} (hr : r < X.nR k) :
    friRootAt (X.encP k) r = rootOf ((X.pf k).commitPhaseCommits.getD r #[]) := by
  have hc1 : ((X.pf k).commitPhaseCommits.getD r #[]).size = 1 :=
    fri_commit_size (X.commits hk) r hr
  have hsplit : List.range (X.nR k) =
      List.range r ++ [r] ++ (List.range (X.nR k - (r + 1))).map ((r + 1) + ·) := by
    rw [← List.range_succ, ← List.range_add, Nat.add_sub_cancel' hr]
  have e : X.encP k = X.encF k ++ ((List.range r).flatMap
      (fun j => encCommit (X.pf k).commitPhaseCommits[j]!) ++
      (encCommit (X.pf k).commitPhaseCommits[r]! ++
      (((List.range (X.nR k - (r + 1))).map ((r + 1) + ·)).flatMap
        (fun j => encCommit (X.pf k).commitPhaseCommits[j]!) ++ encQs (X.pf k)))) := by
    unfold Ctx.encP
    rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  have h0 := blkAt_append ((List.range r).flatMap
      (fun j => encCommit (X.pf k).commitPhaseCommits[j]!))
    (encCommit (X.pf k).commitPhaseCommits[r]! ++
      (((List.range (X.nR k - (r + 1))).map ((r + 1) + ·)).flatMap
        (fun j => encCommit (X.pf k).commitPhaseCommits[j]!) ++ encQs (X.pf k))) 0
  simp only [Nat.add_zero] at h0
  unfold friRootAt
  rw [bK_encP X hk, e, ← len_encF X hk, blkAt_append, ← len_roots X hk r hr.le, h0,
    cpc_getElem! hr, encCommit_one hc1, blkAt_digest, rootOf_one hc1]

theorem len_encB {r : ℕ} (hr : r < X.nR k) :
    (X.encB k r).length = lenFri (X.sh k).spec.airs.length + 6 * (r + 1) := by
  unfold Ctx.encB
  rw [List.length_append, len_encF X hk, len_roots X hk _ hr]

end Enc

/-! ## The fields of `pcsAt` and of `X.P k` -/

section Fields

variable (h : Hist 6) (bs : List (List Fp))

theorem pcsAt_R : (pcsAt h bs).run.R = roundsOf bs.flatten := rfl

theorem pcsAt_la (r : ℕ) : (pcsAt h bs).run.la r =
    if r < roundsOf bs.flatten then lasOf bs.flatten r else 0 := rfl

theorem pcsAt_L : (pcsAt h bs).run.L =
    (∑ r ∈ range (roundsOf bs.flatten), (pcsAt h bs).run.la r) + logBlowup := rfl

theorem pcsAt_g (r : ℕ) : (pcsAt h bs).run.g r =
    readG (fun j => friAt h (friRootAt bs.flatten r) ((pcsAt h bs).run.la r)
      ((pcsAt h bs).run.L - ∑ t ∈ range (r + 1), (pcsAt h bs).run.la t) j)
      ((pcsAt h bs).run.L - ∑ t ∈ range r, (pcsAt h bs).run.la t) ((pcsAt h bs).run.la r) := rfl

theorem pcsAt_beta (r : ℕ) : (pcsAt h bs).run.beta r =
    chalOf (outAt h bs (lenFri (bK bs.flatten 0) + 6 * (r + 1))) := rfl

theorem pcsAt_final : (pcsAt h bs).run.final =
    efAt bs.flatten (lenFri (bK bs.flatten 0) + 6 * roundsOf bs.flatten) := rfl

theorem pcsAt_input : (pcsAt h bs).run.input =
    fun hh => (pcsAt h bs).op.batched (ι3 7) (pcsAt h bs).alpha hh := by
  unfold pcsAt; dsimp only

theorem pcsAt_op : (pcsAt h bs).op = (batchData h bs).ops ((batchData h bs).C h) := rfl

theorem pcsAt_alpha : (pcsAt h bs).alpha = chalOf (outAt h bs (lenFri (bK bs.flatten 0))) := rfl

theorem pcsAt_H : (pcsAt h bs).H = heightsOf (batchData h bs).OC := rfl

theorem pcsAt_shift : (pcsAt h bs).shift = ι3 7 := rfl

variable (X : Ctx) (k : ℕ)

theorem P_L : (X.P k).run.L = logMaxOf (X.pf k) := rfl

theorem P_R : (X.P k).run.R = X.nR k := rfl

theorem P_la (r : ℕ) : (X.P k).run.la r = laOf (X.pf k) r := rfl

theorem P_g (r : ℕ) : (X.P k).run.g r =
    readG (fun j => friAt X.t (rootOf ((X.pf k).commitPhaseCommits.getD r #[])) (laOf (X.pf k) r)
      (heightOf (X.pf k) (r + 1)) j) (heightOf (X.pf k) r) (laOf (X.pf k) r) := rfl

theorem P_beta (r : ℕ) : (X.P k).run.beta r =
    ((pcsChallenges X.f (X.c k) (X.OC k) (X.pf k)).betas.getD r EF3.zero).toK3 := rfl

theorem P_final : (X.P k).run.final = ((X.pf k).finalPoly.getD 0 EF3.zero).toK3 := rfl

theorem P_input : (X.P k).run.input =
    fun hh => (X.P k).op.batched (ι3 7) (X.P k).alpha hh := by
  unfold Ctx.P pcsOf runOf; dsimp only

theorem P_op : (X.P k).op = openingsOf (X.OC k) (X.C k) := rfl

theorem P_alpha : (X.P k).alpha = (pcsChallenges X.f (X.c k) (X.OC k) (X.pf k)).alpha.toK3 := rfl

theorem P_H : (X.P k).H = heightsOf (X.OC k) := rfl

theorem P_shift : (X.P k).shift = ι3 7 := rfl

end Fields

theorem friAt_prefix {h t : Hist 6} (hp : h <+: t) {root : Blk 6} {i : ℕ}
    (hr : rootIdx h root = some i) (la n j : ℕ) : friAt h root la n j = friAt t root la n j := by
  unfold friAt; rw [extractC_prefix hp hr]

end PowAux

end Verifier.V4.Ipm
