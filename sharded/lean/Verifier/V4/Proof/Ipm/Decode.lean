import Verifier.V4.Proof.Ipm.Transcripts

/-!
# Decoding the absorbed transcripts

Reading positions (`rd`) of the encodings the transcripts absorb (`Obs.lean`,
`Transcripts.lean`): a binding at any offset gives back the shard's number of instances
(`bK_bind`), heights (`bDb_bind`), main root (`bMain_bind`), preprocessed root (`bPre_bind`),
public values (`bPub_bind`) and kind (`bW_bind`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs

/-! ## Reading positions -/

theorem rd_append_left {l1 l2 : List Fp} {k : ℕ} (h : k < l1.length) :
    rd (l1 ++ l2) k = rd l1 k := by
  unfold rd
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem rd_append_right (l1 l2 : List Fp) (k : ℕ) : rd (l1 ++ l2) (l1.length + k) = rd l2 k := by
  unfold rd
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem rd_append_right' {l1 l2 : List Fp} {k : ℕ} (h : l1.length ≤ k) :
    rd (l1 ++ l2) k = rd l2 (k - l1.length) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = l1.length + j := ⟨k - l1.length, by omega⟩
  rw [rd_append_right, Nat.add_sub_cancel_left]

/-- Uniform blocks. -/
theorem rd_flatMap {α : Type} (g : α → List Fp) {m : ℕ} (hg : ∀ a, (g a).length = m) :
    ∀ (l : List α) (i r : ℕ) (hi : i < l.length), r < m →
      rd (l.flatMap g) (m * i + r) = rd (g l[i]) r
  | [], i, r, hi, _ => absurd hi (by simp)
  | a :: l, 0, r, _, hr => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, rd_append_left (by rw [hg]; exact hr)]
    rfl
  | a :: l, i + 1, r, hi, hr => by
    rw [List.flatMap_cons, show m * (i + 1) + r = (g a).length + (m * i + r) by rw [hg]; ring,
      rd_append_right, rd_flatMap g hg l i r (by simpa using hi) hr]
    rfl

theorem length_flatMap_uniform {α : Type} (g : α → List Fp) {m : ℕ} (hg : ∀ a, (g a).length = m)
    (l : List α) : (l.flatMap g).length = m * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, hg]; simp; ring

theorem rd_encUsize (v : ℕ) : rd (encUsize v) 0 = (v : Fp) := rfl

theorem length_encUsize (v : ℕ) : (encUsize v).length = 3 := rfl

theorem length_encEF (x : EF3) : (encEF x).length = 3 := rfl

theorem length_digest (d : Digest) : (d.toList.map FE.toF).length = 6 := rfl

theorem efAt_encEF (x : EF3) (rest : List Fp) : efAt (encEF x ++ rest) 0 = x.toK3 := by
  unfold efAt
  rw [EF3.toK3_eq_ofCoeffs3]
  congr 1
  funext i
  rw [Nat.zero_add, rd_append_left (by rw [length_encEF]; exact i.2)]
  fin_cases i <;> rfl

theorem blkAt_digest (d : Digest) (rest : List Fp) :
    blkAt (d.toList.map FE.toF ++ rest) 0 = digestBlk d := by
  funext i
  unfold blkAt
  rw [Nat.zero_add, rd_append_left (by rw [length_digest]; exact i.2)]
  fin_cases i <;> rfl

/-! ## A binding -/

/-- The per-instance block of a binding. -/
def instBlock (s : ShardSpec) (pf : BatchProof) (i : ℕ) : List Fp :=
  encUsize pf.degreeBits[i]! ++ (encUsize pf.degreeBits[i]! ++
    (encUsize (s.airs.getD i default).mainWidth ++ encUsize (numChunks (s.airs.getD i default))))

theorem length_instBlock (s : ShardSpec) (pf : BatchProof) (i : ℕ) :
    (instBlock s pf i).length = 12 := rfl

/-- The public values a binding absorbs. -/
def pubList (s : ShardSpec) : List Fp :=
  [(FE.ofNat s.idStart).toF, (FE.ofNat s.idEnd).toF, (if s.isFinal then FE.one else FE.zero).toF,
   (FE.ofNat s.idStart).toF, (FE.ofNat s.idEnd).toF,
   (FE.ofNat s.idStart).toF, (FE.ofNat s.idEnd).toF]

theorem pubs_flat (s : ShardSpec) : (s.publicValues.flatMap fun v => v.map FE.toF) = pubList s := by
  unfold ShardSpec.publicValues pubList
  cases s.withInput <;> simp

theorem encBinding_eq (s : ShardSpec) (pf : BatchProof) (r : Digest) (hc : pf.mainCommit.size = 1) :
    encBinding s pf r = encUsize s.airs.length ++ ((List.range s.airs.length).flatMap
      (instBlock s pf) ++ ((pf.mainCommit[0]'(by omega)).toList.map FE.toF ++ (pubList s ++
      ((s.airs.flatMap fun a => encUsize a.preWidth) ++ r.toList.map FE.toF)))) := by
  unfold encBinding
  rw [pubs_flat]
  have : pf.mainCommit.toList = [pf.mainCommit[0]'(by omega)] := by
    apply List.ext_getElem (by simp [hc]) (fun i h1 h2 => ?_)
    simp at h2 ⊢
    have : i = 0 := by omega
    subst this; rfl
  rw [this]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

theorem length_encBinding (s : ShardSpec) (pf : BatchProof) (r : Digest)
    (hc : pf.mainCommit.size = 1) : (encBinding s pf r).length = bindLen s.airs.length := by
  rw [encBinding_eq s pf r hc]
  simp only [List.length_append, length_encUsize, length_digest,
    length_flatMap_uniform _ (length_instBlock s pf), List.length_range,
    length_flatMap_uniform (fun a : Air => encUsize a.preWidth) (fun a => length_encUsize a.preWidth)]
  unfold bindLen pubList; simp; ring

theorem val_small {a : ℕ} (h : a < 2 ^ 63) : ((a : Fp)).val = a := by
  apply ZMod.val_natCast_of_lt
  unfold Soundness.Model.goldilocks; omega

section Binding

variable (pre rest : List Fp) (s : ShardSpec) (pf : BatchProof) (r : Digest)
  (hc : pf.mainCommit.size = 1)
include hc

omit hc in
theorem rd_bind (j : ℕ) :
    rd (pre ++ (encBinding s pf r ++ rest)) (pre.length + j) = rd (encBinding s pf r ++ rest) j :=
  rd_append_right _ _ _

theorem bK_bind : bK (pre ++ (encBinding s pf r ++ rest)) pre.length = s.airs.length := by
  unfold bK
  rw [show pre.length = pre.length + 0 from rfl, rd_bind pre rest s pf r, encBinding_eq s pf r hc,
    List.append_assoc, rd_append_left (by rw [length_encUsize]; omega)]
  show ((s.airs.length : Fp)).val = _
  apply val_small
  have := length_shard_airs_le s
  omega

omit hc in
theorem lenB : ((List.range s.airs.length).flatMap (instBlock s pf)).length = 12 * s.airs.length := by
  rw [length_flatMap_uniform _ (length_instBlock s pf), List.length_range]

omit hc in
theorem lenW : (s.airs.flatMap fun a => encUsize a.preWidth).length = 3 * s.airs.length :=
  length_flatMap_uniform (fun a : Air => encUsize a.preWidth) (fun _ => length_encUsize _) _

/-- Positions of a binding: the block structure. -/
theorem rd_bind_inst {i : ℕ} (hi : i < s.airs.length) :
    rd (pre ++ (encBinding s pf r ++ rest)) (pre.length + 3 + 12 * i) =
      (pf.degreeBits[i]! : Fp) := by
  rw [show pre.length + 3 + 12 * i = pre.length + (3 + (12 * i + 0)) by ring, rd_bind pre rest s pf r,
    encBinding_eq s pf r hc, List.append_assoc]
  rw [show 3 + (12 * i + 0) = (encUsize s.airs.length).length + (12 * i + 0) from rfl, rd_append_right,
    List.append_assoc, rd_append_left (by rw [lenB s pf]; omega),
    rd_flatMap _ (length_instBlock s pf) _ i 0 (by simpa using hi) (by norm_num)]
  simp only [List.getElem_range]
  rfl

theorem rd_bind_main (j : ℕ) (hj : j < 6) :
    rd (pre ++ (encBinding s pf r ++ rest)) (pre.length + 3 + 12 * s.airs.length + j) =
      ((pf.mainCommit[0]'(by omega)).toList.map FE.toF).getD j 0 := by
  rw [show pre.length + 3 + 12 * s.airs.length + j = pre.length + (3 + (12 * s.airs.length + j))
    by ring, rd_bind pre rest s pf r, encBinding_eq s pf r hc]
  simp only [List.append_assoc]
  rw [show 3 + (12 * s.airs.length + j) = (encUsize s.airs.length).length + (12 * s.airs.length + j)
      from rfl, rd_append_right, ← lenB s pf, rd_append_right,
    rd_append_left (by rw [length_digest]; exact hj)]
  rfl

theorem rd_bind_pub (j : ℕ) (hj : j < 7) :
    rd (pre ++ (encBinding s pf r ++ rest)) (pre.length + 9 + 12 * s.airs.length + j) =
      (pubList s).getD j 0 := by
  rw [show pre.length + 9 + 12 * s.airs.length + j =
      pre.length + (3 + (12 * s.airs.length + (6 + j))) by ring,
    rd_bind pre rest s pf r, encBinding_eq s pf r hc]
  simp only [List.append_assoc]
  rw [show 3 + (12 * s.airs.length + (6 + j)) = (encUsize s.airs.length).length +
      (12 * s.airs.length + (6 + j)) from rfl, rd_append_right, ← lenB s pf, rd_append_right,
    show 6 + j = ((pf.mainCommit[0]'(by omega)).toList.map FE.toF).length + j from rfl,
    rd_append_right, rd_append_left (by unfold pubList; simp; exact hj)]
  rfl

theorem rd_bind_pre (j : ℕ) :
    rd (pre ++ (encBinding s pf r ++ rest)) (pre.length + 16 + 15 * s.airs.length + j) =
      rd (r.toList.map FE.toF ++ rest) j := by
  rw [show pre.length + 16 + 15 * s.airs.length + j =
      pre.length + (3 + (12 * s.airs.length + (6 + (7 + (3 * s.airs.length + j))))) by ring,
    rd_bind pre rest s pf r, encBinding_eq s pf r hc]
  simp only [List.append_assoc]
  rw [show 3 + (12 * s.airs.length + (6 + (7 + (3 * s.airs.length + j)))) =
      (encUsize s.airs.length).length + (12 * s.airs.length + (6 + (7 + (3 * s.airs.length + j))))
      from rfl, rd_append_right, ← lenB s pf, rd_append_right,
    show 6 + (7 + (3 * s.airs.length + j)) = ((pf.mainCommit[0]'(by omega)).toList.map FE.toF).length +
      (7 + (3 * s.airs.length + j)) from rfl, rd_append_right,
    show 7 + (3 * s.airs.length + j) = (pubList s).length + (3 * s.airs.length + j) from rfl,
    rd_append_right, ← lenW s, rd_append_right]

theorem bW_bind : bW (pre ++ (encBinding s pf r ++ rest)) pre.length = s.withInput := by
  unfold bW
  rw [bK_bind pre rest s pf r hc]
  show (s.airs.length == 5) = s.withInput
  unfold ShardSpec.airs
  rw [shardAirs_length]
  cases s.withInput <;> rfl

theorem bDb_bind (hdb : pf.degreeBits.size = s.airs.length)
    (hle : ∀ i < s.airs.length, pf.degreeBits[i]! ≤ 32) :
    bDb (pre ++ (encBinding s pf r ++ rest)) pre.length = fun i => pf.degreeBits[i]! := by
  funext i
  unfold bDb
  rw [bK_bind pre rest s pf r hc]
  split_ifs with hi
  · rw [rd_bind_inst pre rest s pf r hc hi]
    exact val_small (by have := hle i hi; omega)
  · rw [getElem!_neg pf.degreeBits i (by omega)]; rfl

theorem bMain_bind :
    bMain (pre ++ (encBinding s pf r ++ rest)) pre.length = digestBlk (pf.mainCommit[0]'(by omega)) := by
  funext j
  unfold bMain blkAt
  rw [bK_bind pre rest s pf r hc, rd_bind_main pre rest s pf r hc j j.2]
  fin_cases j <;> rfl

theorem bPre_bind : bPre (pre ++ (encBinding s pf r ++ rest)) pre.length = digestBlk r := by
  funext j
  unfold bPre blkAt
  rw [bK_bind pre rest s pf r hc, rd_bind_pre pre rest s pf r hc j,
    rd_append_left (by rw [length_digest]; exact j.2)]
  fin_cases j <;> rfl

theorem bPub_bind :
    bPub (pre ++ (encBinding s pf r ++ rest)) pre.length =
      fun i => (s.publicValues.getD i []).map FE.toF := by
  funext i
  unfold bPub
  rw [bW_bind pre rest s pf r hc, bK_bind pre rest s pf r hc]
  have h0 := rd_bind_pub pre rest s pf r hc 0 (by norm_num)
  have h1 := rd_bind_pub pre rest s pf r hc 1 (by norm_num)
  have h2 := rd_bind_pub pre rest s pf r hc 2 (by norm_num)
  simp only [Nat.add_zero] at h0
  rw [h0, show pre.length + 10 + 12 * s.airs.length = pre.length + 9 + 12 * s.airs.length + 1
    by ring, h1, show pre.length + 11 + 12 * s.airs.length = pre.length + 9 + 12 * s.airs.length + 2
    by ring, h2]
  unfold pubsOf ShardSpec.publicValues pubList
  cases s.withInput <;> rcases i with _ | _ | _ | _ | _ | i <;> simp

end Binding

end Verifier.V4.Ipm
