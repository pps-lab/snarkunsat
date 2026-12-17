import Verifier.V4.Proof.Ipm.Dims
import Verifier.V4.Proof.Ipm.RunFacts
import Verifier.V4.Proof.Ipm.PcsLogs

/-!
# The committed contents of a shard

`cStar t sh ζ`: the contents of a shard's commitments read off the trace at each root's
creation; `agrees_star`: they agree with every accepted Merkle check (`Committed.Agrees`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.V4.Pcs

theorem allAirs_main_pos : ∀ a ∈ allAirs, 0 < a.mainWidth := by decide

theorem allAirs_perm_pos : ∀ a ∈ allAirs, 0 < permWidth a := by
  intro a _; unfold permWidth; omega

theorem dims_pos {sh : Shard} (S : ShapeSizes sh.spec sh.proof) (zeta : EF3) (a : ℕ) :
    ∀ d ∈ dimsOf ((openingClaims sh zeta).getD a default), 0 < d.1 := by
  intro d hd
  rw [dimsOf_shape, ← shape_getD, claimsShape_eq S] at hd
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hd
  have hair : ∀ i, i < (shardAirs sh.spec.withInput).length →
      (shardAirs sh.spec.withInput).getD i default ∈ allAirs :=
    fun i hi => mem_allAirs_of_shard sh.spec hi
  unfold shapeOf at hm
  rcases a with _ | _ | _ | _ | a <;> simp only [List.getD_cons_zero, List.getD_cons_succ,
    List.getD_nil] at hm
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    exact allAirs_main_pos _ (hair i (List.mem_range.1 hi))
  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 hm
    rw [List.eq_of_mem_replicate hm]; norm_num
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    have := (List.mem_filter.1 hi).2
    simp only [bne_iff_ne, ne_eq] at this
    simp only [List.headD_cons]; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    exact allAirs_perm_pos _ (hair i (List.mem_range.1 hi))
  · simp at hm

/-- The root of a commitment (its first digest). -/
def rootOf (cm : Array Digest) : HashW.Blk 6 := Hash.digestBlk (cm[0]?.getD default)

/-- **The committed contents of a shard**, extracted from the trace at each root's creation. -/
noncomputable def cStar (t : HashW.Hist 6) (sh : Shard) (zeta : EF3) : Committed :=
  committedAt t (openingClaims sh zeta) (fun a => rootOf ((openingClaims sh zeta).getD a default).commit)
    (fun r => rootOf (sh.proof.openingProof.commitPhaseCommits.getD r #[]))
    (laOf sh.proof.openingProof) (heightOf sh.proof.openingProof)

theorem commit_one {cm : Array Digest} (h : cm.size = 1) : cm[0]? = some (cm[0]?.getD default) := by
  rw [Array.getElem?_eq_getElem (by omega)]; rfl

theorem oc_commit_size {sh : Shard} (hco : commitsOK sh.proof = true) (zeta : EF3) {a : ℕ}
    (ha : a < (openingClaims sh zeta).length) :
    ((openingClaims sh zeta).getD a default).commit.size = 1 := by
  unfold commitsOK at hco
  simp only [Bool.and_eq_true, beq_iff_eq] at hco
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hco
  rcases a with _ | _ | _ | _ | a
  · exact h1
  · exact h2
  · rfl
  · exact h3
  · have : (openingClaims sh zeta).length = 4 := rfl
    omega

theorem fri_commit_size {sh : Shard} (hco : commitsOK sh.proof = true) (r : ℕ) (hr : r <
    sh.proof.openingProof.commitPhaseCommits.size) :
    (sh.proof.openingProof.commitPhaseCommits.getD r #[]).size = 1 := by
  unfold commitsOK at hco
  simp only [Bool.and_eq_true, beq_iff_eq] at hco
  have := Array.all_eq_true.1 hco.2 r hr
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr]
  simpa using this

section Trace

open Verifier.HashW Verifier.V4.Hash OracleComp

variable {t : Hist 6} {π : Equiv.Perm St12} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **The extracted contents agree with every accepted Merkle check of the PCS.** -/
theorem agrees_star {cnf : Cnf} {sh : Shard} (hS : shapeOK cnf sh.spec sh.proof = true)
    (hco : commitsOK sh.proof = true) (zeta : EF3) (W : List (S12 × S12))
    (hW : ∀ e ∈ W, logEntry12 e ∈ t) :
    (cStar t sh zeta).Agrees (liftPerm12 π) W (openingClaims sh zeta) sh.proof.openingProof := by
  have S := shapeSizes_of hS
  refine ⟨fun a ha idx rows path hacc hlog b hb => ?_, fun r hr idx row path hacc hlog => ?_⟩
  · have hc1 := oc_commit_size hco zeta ha
    obtain ⟨hlen, hne, -⟩ := merkleVerify_true π hacc
    have hmats : ((openingClaims sh zeta).getD a default).mats ≠ [] := by
      intro h0; apply hne; unfold dimsOf; rw [h0]; rfl
    show _ = leafRow t _ _ _ _ _
    exact agrees_input ht hnc (commit_one hc1) (dims_pos S zeta a) hmats hacc
      (fun e he => hW e (hlog e he)) hb
  · have hc1 := fri_commit_size hco r hr
    obtain ⟨-, he⟩ := extractC_merkleVerify ht hnc hacc (fun e he => hW e (hlog e he))
      (commit_one hc1) (widthAt_pos (by simp) (by intro d hd; simp at hd; subst hd; positivity))
    show Pcs.rowF row = ((extractC t _ _ idx).getD []).getD 0 []
    unfold rootOf
    rw [he, Option.getD_some, rowsF_getD]
    rfl

end Trace

end Verifier.V4.Ipm
