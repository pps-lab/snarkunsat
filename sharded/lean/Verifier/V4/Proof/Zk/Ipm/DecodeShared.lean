import Verifier.V4.Proof.Zk.Ipm.Decode

/-!
# Decoding the ZK cross-shard transcript

The ZK analogue of the decoding half of `V4/Proof/Ipm/DetLogUp.lean`: the absorbed list
`encSharedZk shards` of the cross-shard transcript is the tag (at `0`), the shard count (at
`3`, `sharedN`), then the bindings, binding `j` at `6 + Σ_{i<j} bindLenZk k_i`
(`bindOffsZk`, `sharedOffZk`), ending at its length (`bindEndZk`); each binding has `4` or
`5` instances, so it is a complete ZK cross-shard transcript (`isSharedZk_encShared`).
`numShards_lt_zk`: an accepting run has fewer than `2^61` shards (the cross-shard bound).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm Verifier Verifier.V4

/-- What shard `sh`'s ZK binding absorbs. -/
def encBZk (sh : ZkShard) : List Fp := encBindingZk sh.spec sh.proof sh.preRoot

/-- The shape facts a binding's decoding needs: one main root, `com_F` iff T_input. -/
def BindOK (sh : ZkShard) : Prop :=
  sh.proof.mainCommit.size = 1 ∧ sh.preRoot.isSome = sh.spec.withInput

theorem length_encBZk {sh : ZkShard} (h : BindOK sh) :
    (encBZk sh).length = bindLenZk sh.spec.zkAirs.length :=
  length_encBindingZk _ _ _ h.1 h.2

/-- The offsets and the end of consecutive ZK bindings. -/
theorem bindOffsZk_flat : ∀ (L : List ZkShard) (pre rest : List Fp), (∀ sh ∈ L, BindOK sh) →
    bindOffsZk (pre ++ (L.flatMap encBZk ++ rest)) L.length pre.length =
        (List.range L.length).map (fun j => pre.length + ((L.take j).flatMap encBZk).length) ∧
      bindEndZk (pre ++ (L.flatMap encBZk ++ rest)) L.length pre.length =
        pre.length + (L.flatMap encBZk).length
  | [], pre, rest, _ => by simp [bindOffsZk, bindEndZk]
  | sh :: L, pre, rest, hc => by
    have hc0 := hc sh (by simp)
    have hstep : pre.length + bindLenZk (rd (pre ++ ((sh :: L).flatMap encBZk ++ rest)) pre.length).val =
        (pre ++ encBZk sh).length := by
      have := bK_bindZk pre (L.flatMap encBZk ++ rest) sh.spec sh.proof sh.preRoot hc0.1
      unfold bK at this
      unfold encBZk at this ⊢
      rw [List.flatMap_cons, List.append_assoc, this, List.length_append,
        length_encBindingZk _ _ _ hc0.1 hc0.2]
    have e : pre ++ ((sh :: L).flatMap encBZk ++ rest) =
        (pre ++ encBZk sh) ++ (L.flatMap encBZk ++ rest) := by
      simp [List.append_assoc]
    obtain ⟨ih1, ih2⟩ := bindOffsZk_flat L (pre ++ encBZk sh) rest (fun s hs => hc s (by simp [hs]))
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, bindOffsZk, hstep, e, ih1, List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def, List.length_append, Nat.add_assoc]
    · rw [List.length_cons, bindEndZk, hstep, e, ih2]
      simp [Nat.add_assoc]

/-- **The ZK cross-shard transcript, decoded**: tag, count, binding `j` at `sharedOffZk`. -/
theorem shared_decode_zk (shards : List ZkShard) (hc : ∀ sh ∈ shards, BindOK sh)
    (hn : shards.length < 2 ^ 61) :
    rd (encSharedZk shards) 0 = (shardTag : Fp) ∧ sharedN (encSharedZk shards) = shards.length ∧
      bindEndZk (encSharedZk shards) shards.length 6 = (encSharedZk shards).length ∧
      bindOffsZk (encSharedZk shards) shards.length 6 =
        (List.range shards.length).map (fun j => 6 + ((shards.take j).flatMap encBZk).length) ∧
      ∀ j (hj : j < shards.length), sharedOffZk (encSharedZk shards) j =
        6 + ((shards.take j).flatMap encBZk).length ∧ ∃ P R,
        encSharedZk shards = P ++ (encBZk shards[j] ++ R) ∧
        P.length = 6 + ((shards.take j).flatMap encBZk).length := by
  set pre := encUsize shardTag ++ encUsize shards.length with hpre
  have hpl : pre.length = 6 := rfl
  have hA : encSharedZk shards = pre ++ (shards.flatMap encBZk ++ []) := by
    rw [List.append_nil, hpre]; rfl
  have hN : sharedN (encSharedZk shards) = shards.length := by
    unfold sharedN
    rw [hA, rd_append_left (by rw [hpl]; omega), hpre,
      show 3 = (encUsize shardTag).length + 0 from rfl, rd_append_right]
    exact val_small (by omega)
  obtain ⟨ho, he⟩ := bindOffsZk_flat shards pre [] hc
  rw [hpl, ← hA] at ho he
  refine ⟨by rw [hA, hpre]; rfl, hN, by rw [he, hA]; simp [hpl], ho, fun j hj => ⟨?_, ?_⟩⟩
  · unfold sharedOffZk
    rw [hN, ho, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  · refine ⟨pre ++ (shards.take j).flatMap encBZk, (shards.drop (j + 1)).flatMap encBZk, ?_, ?_⟩
    · rw [hA, List.append_nil, flatMap_split encBZk shards hj]; simp only [List.append_assoc]
    · simp [hpl]

/-- Binding `j` of the cross-shard transcript sits at `sharedOffZk`. -/
theorem shared_split_zk (shards : List ZkShard) (hc : ∀ sh ∈ shards, BindOK sh)
    (hn : shards.length < 2 ^ 61) {j : ℕ} (hj : j < shards.length) :
    ∃ P R, encSharedZk shards = P ++ (encBZk shards[j] ++ R) ∧
      P.length = sharedOffZk (encSharedZk shards) j := by
  obtain ⟨-, -, -, -, h⟩ := shared_decode_zk shards hc hn
  obtain ⟨hoj, P, R, e, hP⟩ := h j hj
  exact ⟨P, R, e, hP.trans hoj.symm⟩

/-- **The absorbed list of the ZK cross-shard transcript is a complete one.** -/
theorem isSharedZk_encShared (shards : List ZkShard) (hc : ∀ sh ∈ shards, BindOK sh)
    (hn : shards.length < 2 ^ 61) : IsSharedZk (encSharedZk shards) := by
  obtain ⟨h0, hN, hend, hoffs, hj'⟩ := shared_decode_zk shards hc hn
  refine ⟨h0, ?_, ?_⟩
  · rw [hN]; exact hend.symm
  · intro o ho
    rw [hN, hoffs] at ho
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
    have hj : j < shards.length := List.mem_range.1 hj
    obtain ⟨-, P, R, e, hP⟩ := hj' j hj
    rw [← hP, e]
    unfold encBZk
    rw [bK_bindZk P R _ _ _ (hc _ (List.getElem_mem hj)).1, zkAirs_length_eq]
    split <;> simp

/-- **An accepting ZK run has fewer than `2^61` shards**: each shard adds at least `8` to
the cross-shard bound `< p`. -/
theorem numShards_lt_zk (r : ZkShardedRun) (hc : r.Checks) : r.shards.length < 2 ^ 61 := by
  have h := hc.crossBound
  simp only [zkCrossBoundOK, decide_eq_true_eq] at h
  rw [zkCrossBound_sum, P_eq_goldilocks] at h
  have hge : ∑ k ∈ Finset.range r.shards.length, 8 ≤
      ∑ k ∈ Finset.range r.shards.length, zkWeightedHeight (r.shards.getD k default).spec.zkAirs
        (r.shards.getD k default).proof.degreeBits := by
    refine Finset.sum_le_sum fun k _ => ?_
    show 8 ≤ zkWeightedHeight (zkShardAirs (r.shard k).spec.withInput) (r.shard k).proof.degreeBits
    rw [zkWeightedHeight_shardAirs]
    have := Nat.one_le_two_pow (n := (r.shard k).proof.degreeBits.getD
      (dOff (r.shard k).spec.withInput + 1) 0 - 1)
    have := Nat.one_le_two_pow (n := (r.shard k).proof.degreeBits.getD
      (dOff (r.shard k).spec.withInput + 2) 0 - 1)
    have := Nat.one_le_two_pow (n := (r.shard k).proof.degreeBits.getD 0 0 - 1)
    have := Nat.one_le_two_pow (n := (r.shard k).proof.degreeBits.getD 1 0 - 1)
    split <;> omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hge
  have := goldilocks_lt
  omega

/-- The shards of an accepting ZK run satisfy `BindOK`. -/
theorem bindOK_of_checks (r : ZkShardedRun) (hc : r.Checks) : ∀ sh ∈ r.shards, BindOK sh := by
  intro sh hsh
  refine ⟨?_, ?_⟩
  · have := hc.commits sh hsh
    unfold zkCommitsOK at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1.1.1
  · rw [hc.preRoot sh hsh]; split <;> simp_all

end Verifier.V4.Zk
