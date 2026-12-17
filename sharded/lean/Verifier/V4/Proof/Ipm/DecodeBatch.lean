import Verifier.V4.Proof.Ipm.Decode

/-!
# Decoding a shard's transcript

For a call whose absorbed blocks flatten to `encPreAlpha sh p ++ rest`: the batch data
(`batchData`) is the shard's: instances, kind, shape, shared pair, terminals, roots.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs

theorem efAt_append (l1 l2 : List Fp) (k : ℕ) : efAt (l1 ++ l2) (l1.length + k) = efAt l2 k := by
  unfold efAt; congr 1; funext i; rw [Nat.add_assoc, rd_append_right]

theorem blkAt_append (l1 l2 : List Fp) (k : ℕ) : blkAt (l1 ++ l2) (l1.length + k) = blkAt l2 k := by
  unfold blkAt; funext i; rw [Nat.add_assoc, rd_append_right]

theorem efAt_of_rd {l : List Fp} {k : ℕ} {x : EF3} (h : ∀ j < 3, rd l (k + j) = rd (encEF x) j) :
    efAt l k = x.toK3 := by
  rw [show x.toK3 = efAt (encEF x ++ []) 0 from (efAt_encEF x []).symm]
  unfold efAt; congr 1; funext i
  rw [h i i.2, Nat.zero_add, rd_append_left (by rw [length_encEF]; exact i.2)]

theorem terms_flat (ts : Array (Option EF3)) (hs : ∀ t ∈ ts.toList, t.isSome) :
    ts.toList.flatMap encTerm = ts.toList.flatMap fun t => encEF (t.getD EF3.zero) := by
  apply List.flatMap_congr
  intro t ht
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (hs t ht)
  rfl

section Batch

variable (sh : Shard) (p : EF3 × EF3) (rest : List Fp) (hc : sh.proof.mainCommit.size = 1)
include hc

theorem efAt_aL : efAt (encPreAlpha sh p ++ rest) (bindLen sh.spec.airs.length) = p.1.toK3 := by
  unfold encPreAlpha
  rw [← length_encBinding sh.spec sh.proof sh.preRoot hc, List.append_assoc,
    show (encBinding sh.spec sh.proof sh.preRoot).length =
      (encBinding sh.spec sh.proof sh.preRoot).length + 0 from rfl, efAt_append,
    List.append_assoc, efAt_encEF]

theorem efAt_bL :
    efAt (encPreAlpha sh p ++ rest) (bindLen sh.spec.airs.length + 3) = p.2.toK3 := by
  unfold encPreAlpha
  rw [← length_encBinding sh.spec sh.proof sh.preRoot hc, List.append_assoc, efAt_append,
    List.append_assoc, show 3 = (encEF p.1).length + 0 from rfl, efAt_append, List.append_assoc,
    efAt_encEF]

theorem blkAt_perm (hp : (sh.proof.permutationCommit.getD #[]).size = 1) :
    blkAt (encPreAlpha sh p ++ rest) (bindLen sh.spec.airs.length + 6) =
      digestBlk ((sh.proof.permutationCommit.getD #[])[0]'(by omega)) := by
  unfold encPreAlpha encCommit
  have : (sh.proof.permutationCommit.getD #[]).toList =
      [(sh.proof.permutationCommit.getD #[])[0]'(by omega)] := by
    apply List.ext_getElem (by simp [hp]) (fun i h1 h2 => ?_)
    simp at h2 ⊢
    have : i = 0 := by omega
    subst this; rfl
  rw [this, ← length_encBinding sh.spec sh.proof sh.preRoot hc,
    show (encBinding sh.spec sh.proof sh.preRoot).length + 6 =
      (encBinding sh.spec sh.proof sh.preRoot).length + ((encEF p.1).length + 3) from rfl,
    List.append_assoc, blkAt_append, List.append_assoc, blkAt_append,
    show (3 : ℕ) = (encEF p.2).length + 0 from rfl, List.append_assoc, blkAt_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  exact blkAt_digest _ _

variable (hp : (sh.proof.permutationCommit.getD #[]).size = 1)
  (hts : sh.proof.lookupTerminals.size = sh.spec.airs.length)
  (hsome : ∀ t ∈ sh.proof.lookupTerminals.toList, t.isSome)
include hp hts hsome

theorem len_encPreAlpha : (encPreAlpha sh p).length = lenAlpha sh.spec.airs.length := by
  unfold encPreAlpha
  rw [terms_flat _ hsome]
  have hpc : (encCommit (sh.proof.permutationCommit.getD #[])).length = 6 := by
    unfold encCommit
    rw [length_flatMap_uniform _ (fun d => length_digest d)]
    simp [hp]
  simp only [List.length_append, length_encBinding sh.spec sh.proof sh.preRoot hc, length_encEF, hpc,
    length_flatMap_uniform _ (fun t : Option EF3 => length_encEF (t.getD EF3.zero)),
    Array.length_toList, hts]
  unfold bindLen lenAlpha; ring

theorem efAt_tau {i : ℕ} (hi : i < sh.spec.airs.length) :
    efAt (encPreAlpha sh p ++ rest) (bindLen sh.spec.airs.length + 12 + 3 * i) =
      sh.terminalK3 i := by
  unfold encPreAlpha
  rw [terms_flat _ hsome]
  have hpc : (encCommit (sh.proof.permutationCommit.getD #[])).length = 6 := by
    unfold encCommit
    rw [length_flatMap_uniform _ (fun d => length_digest d)]
    simp [hp]
  rw [← length_encBinding sh.spec sh.proof sh.preRoot hc, show
      (encBinding sh.spec sh.proof sh.preRoot).length + 12 + 3 * i =
        (encBinding sh.spec sh.proof sh.preRoot).length + ((encEF p.1).length + ((encEF p.2).length +
          ((encCommit (sh.proof.permutationCommit.getD #[])).length + 3 * i))) by
        rw [hpc]; simp [length_encEF]; ring]
  simp only [List.append_assoc]
  rw [efAt_append, efAt_append, efAt_append, efAt_append]
  unfold Shard.terminalK3
  apply efAt_of_rd
  intro j hj
  have hi' : i < sh.proof.lookupTerminals.toList.length := by simpa [hts] using hi
  rw [rd_append_left (by
    rw [length_flatMap_uniform _ (fun t : Option EF3 => length_encEF (t.getD EF3.zero))]
    simp only [Array.length_toList] at hi' ⊢; omega)]
  rw [rd_flatMap _ (fun t : Option EF3 => length_encEF (t.getD EF3.zero)) _ i j hi' hj]
  rw [getElem!_pos sh.proof.lookupTerminals i (by simpa using hi')]
  simp

end Batch

section BatchData

variable (sh : Shard) (p : EF3 × EF3) (rest : List Fp) (hc : sh.proof.mainCommit.size = 1)
  (h : Hist 6) (bs : List (List Fp)) (hbs : bs.flatten = encPreAlpha sh p ++ rest)
include hc hbs

omit hc in
theorem flat_bind : bs.flatten = [] ++ (encBinding sh.spec sh.proof sh.preRoot ++
    ((encEF p.1 ++ (encEF p.2 ++ (encCommit (sh.proof.permutationCommit.getD #[]) ++
      sh.proof.lookupTerminals.toList.flatMap encTerm))) ++ rest)) := by
  rw [hbs]; unfold encPreAlpha; simp [List.append_assoc]

theorem bd_k : (batchData h bs).k = sh.spec.airs.length := by
  show bK bs.flatten 0 = _
  rw [flat_bind sh p rest bs hbs]
  exact bK_bind [] _ _ _ _ hc

theorem bd_w : (batchData h bs).w = sh.spec.withInput := by
  show bW bs.flatten 0 = _
  rw [flat_bind sh p rest bs hbs]
  exact bW_bind [] _ _ _ _ hc

theorem bd_S (hdb : sh.proof.degreeBits.size = sh.spec.airs.length)
    (hle : ∀ i < sh.spec.airs.length, sh.proof.degreeBits[i]! ≤ 32) :
    (batchData h bs).S = sh.shape := by
  show bShape bs.flatten 0 = _
  unfold bShape Shard.shape Shard.db Shard.pubF
  rw [flat_bind sh p rest bs hbs]
  have h1 := bW_bind [] (((encEF p.1 ++ (encEF p.2 ++ (encCommit (sh.proof.permutationCommit.getD #[]) ++
      sh.proof.lookupTerminals.toList.flatMap encTerm))) ++ rest)) sh.spec sh.proof sh.preRoot hc
  have h2 := bDb_bind [] (((encEF p.1 ++ (encEF p.2 ++ (encCommit (sh.proof.permutationCommit.getD #[]) ++
      sh.proof.lookupTerminals.toList.flatMap encTerm))) ++ rest)) sh.spec sh.proof sh.preRoot hc hdb hle
  have h3 := bPub_bind [] (((encEF p.1 ++ (encEF p.2 ++ (encCommit (sh.proof.permutationCommit.getD #[]) ++
      sh.proof.lookupTerminals.toList.flatMap encTerm))) ++ rest)) sh.spec sh.proof sh.preRoot hc
  simp only [List.length_nil] at h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem bd_aL : (batchData h bs).aL = p.1.toK3 := by
  show efAt bs.flatten (bindLen (bK bs.flatten 0)) = _
  rw [show bK bs.flatten 0 = sh.spec.airs.length from bd_k sh p rest hc h bs hbs, hbs]
  exact efAt_aL sh p rest hc

theorem bd_bL : (batchData h bs).bL = p.2.toK3 := by
  show efAt bs.flatten (bindLen (bK bs.flatten 0) + 3) = _
  rw [show bK bs.flatten 0 = sh.spec.airs.length from bd_k sh p rest hc h bs hbs, hbs]
  exact efAt_bL sh p rest hc

theorem bd_tau (hp : (sh.proof.permutationCommit.getD #[]).size = 1)
    (hts : sh.proof.lookupTerminals.size = sh.spec.airs.length)
    (hsome : ∀ t ∈ sh.proof.lookupTerminals.toList, t.isSome) :
    (batchData h bs).tau = sh.terminalK3 := by
  funext i
  show (if i < bK bs.flatten 0 then efAt bs.flatten (bindLen (bK bs.flatten 0) + 12 + 3 * i)
    else 0) = _
  rw [show bK bs.flatten 0 = sh.spec.airs.length from bd_k sh p rest hc h bs hbs]
  split_ifs with hi
  · rw [hbs]; exact efAt_tau sh p rest hc hp hts hsome hi
  · unfold Shard.terminalK3
    rw [getElem!_neg sh.proof.lookupTerminals i (by omega)]
    exact EF3.toK3_zero.symm

theorem bd_root0 : (batchData h bs).roots 0 = digestBlk (sh.proof.mainCommit[0]'(by omega)) := by
  show bMain bs.flatten 0 = _
  rw [flat_bind sh p rest bs hbs]
  exact bMain_bind [] _ sh.spec sh.proof sh.preRoot hc

theorem bd_root2 : (batchData h bs).roots 2 = digestBlk sh.preRoot := by
  show bPre bs.flatten 0 = _
  rw [flat_bind sh p rest bs hbs]
  exact bPre_bind [] _ sh.spec sh.proof sh.preRoot hc

theorem bd_root3 (hp : (sh.proof.permutationCommit.getD #[]).size = 1) :
    (batchData h bs).roots 3 =
      digestBlk ((sh.proof.permutationCommit.getD #[])[0]'(by omega)) := by
  show blkAt bs.flatten (bindLen (bK bs.flatten 0) + 6) = _
  rw [show bK bs.flatten 0 = sh.spec.airs.length from bd_k sh p rest hc h bs hbs, hbs]
  exact blkAt_perm sh p rest hc hp

end BatchData

end Verifier.V4.Ipm
