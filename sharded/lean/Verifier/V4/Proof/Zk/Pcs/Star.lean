import Verifier.V4.Proof.Zk.Pcs.ExecFacts
import Verifier.V4.Proof.Zk.Pcs.Salted
import Verifier.V4.Proof.Ipm.Star

/-!
# The committed contents of a ZK shard agree with its hiding Merkle checks

`agrees_star_zk`: the contents `committedAtZk` (`Zk/Ipm/Data.lean`: each root's tree read
off the trace at its creation at the **salted** dims, salts dropped by `take`) agree with every
accepted hiding Merkle check of the shard's PCS run (`Committed.AgreesZk`), outside the
collision event.  The ZK form of `agrees_star` (`Ipm/Star.lean`), from
`agrees_input_zk` / `agrees_fri_zk`: `hidingMerkleVerify` is `merkleVerify` on `row ‖ salt`
at `saltDims` (`hidingMerkleVerify_true`), so the Hash layer's extraction (`extractC_merkleVerify`,
`leafRow_eq`) reads the salted leaf, and the opened row is its first `w` entries
(`rowF_of_salted`).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.ZkPcs

open Verifier.V4.Pcs Verifier.V4.Ipm OracleComp Verifier.HashW Verifier.V4.Hash
open Verifier.V4.Zk (saltDims inputAtZk friAtZk committedAtZk)
open Verifier.Hash (mgeom widthAt)

theorem mgeom_saltDims (d : List (ℕ × ℕ)) : mgeom (saltDims d) = mgeom d := by
  have : (saltDims d).map (·.2) = d.map (·.2) := by simp [saltDims, List.map_map, Function.comp_def]
  unfold mgeom
  rw [this]

theorem saltDims_length (d : List (ℕ × ℕ)) : (saltDims d).length = d.length := by
  simp [saltDims]

theorem saltDims_getD_snd (d : List (ℕ × ℕ)) (b : ℕ) :
    ((saltDims d).getD b (0, 0)).2 = (d.getD b (0, 0)).2 := by
  unfold saltDims
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases d[b]? <;> rfl

theorem saltDims_pos (d : List (ℕ × ℕ)) : ∀ x ∈ saltDims d, 0 < x.1 := by
  intro x hx
  simp only [saltDims, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  simp [saltElems]

section Trace

variable {t : Hist 6} {π : Equiv.Perm St12} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **An accepted hiding input opening reads the extracted salted rows, salt dropped.** -/
theorem agrees_input_zk {rnd : RoundClaim} {root : Digest} (hroot : rnd.commit[0]? = some root)
    {idx : ℕ} {bo : ZkBatchOpening}
    (hacc : (hidI rnd.commit (dimsOf rnd) idx bo).eval (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (hidI rnd.commit (dimsOf rnd) idx bo).log (liftPerm12 π), logEntry12 e ∈ t)
    {b : ℕ} (hb : b < bo.openedValues.size) :
    Pcs.rowF (bo.openedValues.getD b #[]) =
      (leafRow t (digestBlk root) (saltDims (dimsOf rnd))
        (maxLhOf rnd - lhOf (rnd.mats.getD b default)) b
        (idx >>> (maxLhOf rnd - lhOf (rnd.mats.getD b default)))).take
          ((dimsOf rnd).getD b (0, 0)).1 := by
  obtain ⟨hlen, hrw⟩ := rowF_of_salted hacc
  obtain ⟨hs, hm⟩ := hidingMerkleVerify_true.1 hacc
  have hlog' : ∀ e ∈ (merkleVerify rnd.commit (saltDims (dimsOf rnd)) idx
      (saltRows bo.openedValues bo.salts) bo.openingProof).log (liftPerm12 π), logEntry12 e ∈ t := by
    rw [← hidingMerkleVerify_of_shape hs]; exact hlog
  have hbm : b < rnd.mats.length := by rw [← dimsOf_length, ← hlen]; exact hb
  have hne : rnd.mats ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hdne : saltDims (dimsOf rnd) ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [saltDims_length, dimsOf_length, List.length_nil] at this
    omega
  obtain ⟨-, he⟩ := extractC_merkleVerify ht hnc hm hlog' hroot
    (widthAt_pos hdne (saltDims_pos _))
  rw [leafRow_eq he (by rw [saltDims_length, dimsOf_length]; exact hbm)
    (by rw [saltDims_getD_snd, mgeom_saltDims]; exact dims_pow hbm)
    (by rw [mgeom_saltDims]; exact dims_log hne b)]
  exact (hrw b hb).2.1

/-- **An accepted hiding commit-phase opening reads the extracted salted leaf, salt dropped.** -/
theorem agrees_fri_zk {cm : Array Digest} {root : Digest} (hroot : cm[0]? = some root)
    {la n idx : ℕ} {row : Array FE} {st : ZkCommitPhaseStep}
    (hacc : (hidS cm [(3 * 2 ^ la, 2 ^ n)] idx #[row] st).eval (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (hidS cm [(3 * 2 ^ la, 2 ^ n)] idx #[row] st).log (liftPerm12 π),
      logEntry12 e ∈ t) :
    Pcs.rowF row = friAtZk t (digestBlk root) la n idx := by
  obtain ⟨-, hrw⟩ := rowF_of_salted hacc
  obtain ⟨hs, hm⟩ := hidingMerkleVerify_true.1 hacc
  have hlog' : ∀ e ∈ (merkleVerify cm (saltDims [(3 * 2 ^ la, 2 ^ n)]) idx
      (saltRows #[row] st.salts) st.openingProof).log (liftPerm12 π), logEntry12 e ∈ t := by
    rw [← hidingMerkleVerify_of_shape hs]; exact hlog
  obtain ⟨-, he⟩ := extractC_merkleVerify ht hnc hm hlog' hroot
    (widthAt_pos (by simp [saltDims]) (saltDims_pos _))
  have hd : saltDims [(3 * 2 ^ la, 2 ^ n)] = [(3 * 2 ^ la + saltElems, 2 ^ n)] := rfl
  unfold friAtZk
  rw [← hd, he, Option.getD_some, Verifier.V4.Ipm.rowsF_getD]
  have := (hrw 0 (by simp)).2.1
  rw [rowsF_getD] at this
  simpa using this

end Trace

/-! ## The commitments of a ZK shard hold one root -/

theorem zk_commit_size {sh : ZkShard} (hco : zkCommitsOK sh.proof = true) (zeta : EF3) {a : ℕ}
    (ha : a < (zkOpeningClaims sh zeta).length) :
    ((zkOpeningClaims sh zeta).getD a default).commit.size = 1 := by
  unfold zkCommitsOK at hco
  simp only [Bool.and_eq_true, beq_iff_eq] at hco
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := hco
  unfold zkOpeningClaims at ha ⊢
  cases hp : sh.preRoot with
  | none =>
    simp only [hp] at ha ⊢
    rcases a with _ | _ | _ | _ | a
    · exact h4
    · exact h1
    · exact h2
    · exact h3
    · simp at ha; omega
  | some r =>
    simp only [hp] at ha ⊢
    rcases a with _ | _ | _ | _ | _ | a
    · exact h4
    · exact h1
    · exact h2
    · rfl
    · exact h3
    · simp at ha; omega

theorem zk_fri_commit_size {sh : ZkShard} (hco : zkCommitsOK sh.proof = true) (r : ℕ)
    (hr : r < sh.proof.openingProof.commitPhaseCommits.size) :
    (sh.proof.openingProof.commitPhaseCommits.getD r #[]).size = 1 := by
  unfold zkCommitsOK at hco
  simp only [Bool.and_eq_true, beq_iff_eq] at hco
  have := Array.all_eq_true.1 hco.2 r hr
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr]
  simpa using this

/-- The merged claims keep the commitments. -/
theorem merge_getD_commit {rounds : List RoundClaim} {h : HiddenOpenings} (hM : MergeOK rounds h)
    {a : ℕ} (ha : a < rounds.length) :
    (((rounds.zip h.toList).map fun p => mergeRnd p.1 p.2).getD a default).commit =
      (rounds.getD a default).commit := by
  have ha' : a < (rounds.zip h.toList).length := by simp [hM.size, ha]
  rw [getD_eq_getElem_list (by simpa using ha'), getD_eq_getElem_list ha]
  simp [mergeRnd]

theorem merge_length {rounds : List RoundClaim} {h : HiddenOpenings} (hM : MergeOK rounds h) :
    ((rounds.zip h.toList).map fun p => mergeRnd p.1 p.2).length = rounds.length := by
  simp [hM.size]

section Trace

variable {t : Hist 6} {π : Equiv.Perm St12} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **The extracted contents of a ZK shard agree with every accepted hiding Merkle check of its
PCS run** (the ZK `agrees_star`). -/
theorem agrees_star_zk {sh : ZkShard} (hco : zkCommitsOK sh.proof = true) {zeta : EF3}
    {rounds : List RoundClaim}
    (hm : mergeHidden (zkOpeningClaims sh zeta) sh.proof.hiddenOpenings = some rounds)
    (W : List (S12 × S12)) (hW : ∀ e ∈ W, logEntry12 e ∈ t) :
    (committedAtZk t rounds (fun a => rootOf (rounds.getD a default).commit)
      (fun r => rootOf (sh.proof.openingProof.commitPhaseCommits.getD r #[]))
      (laOf sh.proof.openingProof.toFri) (heightOf sh.proof.openingProof.toFri)).AgreesZk
      (liftPerm12 π) W rounds sh.proof.openingProof := by
  obtain ⟨hM, rfl⟩ := mergeHidden_eq hm
  refine ⟨fun a ha idx bo hacc hlog b hb => ?_, fun r hr idx row st hacc hlog => ?_⟩
  · have ha0 : a < (zkOpeningClaims sh zeta).length := by rwa [merge_length hM] at ha
    have hc1 : ((((zkOpeningClaims sh zeta).zip sh.proof.hiddenOpenings.toList).map
        fun p => mergeRnd p.1 p.2).getD a default).commit.size = 1 := by
      rw [merge_getD_commit hM ha0]; exact zk_commit_size hco zeta ha0
    exact agrees_input_zk ht hnc (commit_one hc1) hacc (fun e he => hW e (hlog e he)) hb
  · have hc1 := zk_fri_commit_size hco r hr
    exact agrees_fri_zk ht hnc (commit_one hc1) hacc (fun e he => hW e (hlog e he))

end Trace

end Verifier.V4.ZkPcs
