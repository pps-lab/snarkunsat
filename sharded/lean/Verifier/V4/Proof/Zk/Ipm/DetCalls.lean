import Verifier.V4.Proof.Zk.Ipm.DetDefs
import Verifier.V4.Proof.Zk.Ipm.DetCallsPcs
import Verifier.V4.Proof.Zk.Ipm.DetCallsShared

/-!
# The ZK challenge calls and the roots before them

ZK copies of `Ipm/DetBatchCalls.lean` + `Ipm/DetPcsCalls.lean` (`shard_calls_zk`: `α` after the
binding with `com_F` and the shared triple; `ζ` after the quotient **and randomization**
roots; FRI, `β_r`, proof of work as in the non-ZK core over `(X.pf k).toFri`),
`Ipm/DetShared.lean` (`shared_call_zk`: nine samples over two calls of one chain, `γ` at
samples `6..8`), `Ipm/DetRoots.lean` (`roots_before_zk`, `shared_roots_before_zk`: every root a
round reads was created before the round's call, from the accepted hiding Merkle checks,
`hidingMerkleVerify` = `merkleVerify` on `row ‖ salt`).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Ipm Verifier Verifier.V4

open Verifier.V4.Pcs Verifier.V4.ZkPcs Verifier.V4.Zk.Calls in
/-- Shard `k`'s merged claims absorb something (FRI's `α` is read from a fresh call). -/
theorem Calls.encClaims_OC_ne (X : CtxZk) {k : ℕ} (hk : k < X.n) : encClaims (X.OC k) ≠ [] := by
  have hS := CtxZkFacts.run_shard_pair X hk
  have SS := zkShapeSizes_of hS.1
  intro he
  have hl := length_encClaims_zk (rowSizesZk_of SS) hS.2.2 (hidSize_of_shape SS.hidden)
    (CtxZkFacts.batch_merge X hk)
  rw [he] at hl
  exact (cObsZk_pos _).ne hl

/-- **The challenge calls of ZK shard `k`** (`batch_calls`, `pcs_calls` copies). -/
theorem shard_calls_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) : Nonempty (ShardCallsZk X k) := by
  open Calls in
  have hco := zkCommits_sizes (ZkPcs.CtxZkFacts.run_shard_pair X hk).2.1
  have hq : encCommit (X.sh k).proof.quotientCommit ≠ [] := encCommit_ne hco.2.1
  obtain ⟨alpha, zeta, hbef, hva, hvz, habs, habz, bsT, hinv, htot⟩ :=
    batch_calls_zk_gen X.ht X.hnc (X.sh k) X.R.run.shared hq (batchLog_inT X hk)
  obtain ⟨G⟩ := pcs_chain_zk hinv htot (pcs_acc X hk).2.1 (encClaims_OC_ne X hk) hco.2.2.2.2
  have hM : ∀ y ∈ pcsMZ X.π (X.c k) (X.OC k) (X.pf k) (zeta.xs ++ [zeta.x]), y ∈ X.t.map inp := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact zeta.inT y hy
    · exact mem_inputs_of_log (pcs_acc X hk).2.2 hy
  let toC := fun {A : List Fp}
    (g : GCall X.π (pcsMZ X.π (X.c k) (X.OC k) (X.pf k) (zeta.xs ++ [zeta.x])) A) =>
    (⟨g.x, g.xs, g.bs, g.chain, fun y hy => hM y (g.inT y hy), g.flat, g.last⟩ : Call X.π X.t A)
  have hlen := OC_length X hk
  refine ⟨{
    alpha := alpha
    zeta := zeta
    fri := toC G.fri
    beta := fun r hr => toC (G.beta r hr)
    pow := toC G.pow
    zeta_after := hbef
    fri_after := G.fri_after
    beta_after := G.beta_after
    pow_after := G.pow_after
    alpha_eq := by rw [ch_eq]; exact hva
    zeta_eq := by rw [ch_eq]; exact hvz
    fri_eq := G.fri_eq
    beta_eq := G.beta_eq
    pow_eq := G.pow_eq
    idx_eq := G.idx_eq
    absIn := ?_
    absZeta := ?_
    absFri := G.absFri }⟩
  · intro a ha hb
    rw [X.oc_commit hk ha]
    rcases a with _ | _ | _ | _ | _ | a
    · exact absurd rfl hb.1
    · rw [zoc_commit1]
      exact absorbs_rootOf hco.1 fun d hd => habs d (by simp [hd])
    · exact absurd rfl hb.2
    · rw [zkClaims_commit3]
      rcases hp : (X.sh k).preRoot with _ | r
      · exact absorbs_rootOf hco.2.2.1 fun d hd => habs d (by simp [hd])
      · exact absorbs_rootOf rfl fun d hd => habs d (by rw [hp]; simp at hd; simp [hd])
    · rcases hp : (X.sh k).preRoot with _ | r
      · rw [hp] at hlen; simp at hlen; omega
      · rw [zkClaims_commit4 _ _ hp]
        exact absorbs_rootOf hco.2.2.1 fun d hd => habs d (by simp [hd])
    · rw [hlen] at ha; split at ha <;> omega
  · intro a ha
    rw [X.oc_commit hk (by rw [hlen]; rcases ha with rfl | rfl <;> split <;> omega)]
    rcases ha with rfl | rfl
    · rw [zoc_commit0]
      exact absorbs_rootOf hco.2.2.2.1 fun d hd => habz d (by simp [hd])
    · rw [zoc_commit2]
      exact absorbs_rootOf hco.2.1 fun d hd => habz d (by simp [hd])

/-- **The call of the shared triple** (`shared_call` copy; `sharedTranscript` squeezes
nine samples). -/
theorem shared_call_zk (X : CtxZk) : Nonempty (SharedCallZk X) :=
  Calls.shared_call_zk' X

/-- **Every root shard `k`'s rounds read is created before the round's call**
(`root_created`, `friRoot_created` copies over the hiding check). -/
theorem roots_before_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) (D : ShardCallsZk X k) :
    RootsBeforeZk X k D := by
  have h4 : ∀ a, a < 4 → a < (X.OC k).length := fun a ha => by
    rw [Calls.OC_length X hk]; split <;> omega
  exact ⟨fun a ha hb => Calls.root_created_zk X hk ha (D.absIn a ha hb),
    fun a ha => Calls.root_created_zk X hk (h4 a (by omega)) (D.absZeta a ha),
    fun r hr => Calls.friRoot_created_zk X hk hr (D.absFri r hr)⟩

/-- **The roots the shared triple reads (main roots, `com_F`) are created before it.** -/
theorem shared_roots_before_zk (X : CtxZk) (S : SharedCallZk X) : SharedRootsBeforeZk X S := by
  intro k hk a ha
  have h4 : a < (X.OC k).length := by
    rw [Calls.OC_length X hk]; rcases ha with rfl | ⟨-, rfl⟩ <;> split <;> omega
  exact Calls.root_created_zk X hk h4 (S.abs k hk a ha)

end Verifier.V4.Zk
