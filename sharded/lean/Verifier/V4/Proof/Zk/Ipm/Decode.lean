import Verifier.V4.Proof.Ipm.DetLogUp
import Verifier.V4.Proof.Zk.Ipm.DetDefs

/-!
# Decoding the absorbed ZK transcripts: a binding

The ZK analogue of `V4/Proof/Ipm/Decode.lean`.  A ZK binding (`encBindingZk`) has the non-ZK
positions — `k` at `0`, `db_i` at `3 + 12i`, the main root at `3 + 12k`, the public values
at `9 + 12k` (four of them, `pubListZk`: no `id_end`), the preprocessed widths, the
preprocessed root (`com_F`, shard `0` only) at `13 + 15k` — with `db − 1` and `4` in place of
`db` and `numChunks` in the instance blocks, and no preprocessed root in shards `≥ 1`:
`bindLenZk k = 13 + 15k (+ 6 when k = 5)`.  At any
offset it gives back the shard's number of instances (`bK_bindZk`), kind (`bW_bindZk`),
extended heights (`bDbZk_bind`), main root (`bMainZk_bind`), `com_F` (`bPreZk_bind`), public
values (`bPubZk_bind`) and row shape (`bShapeZk_bind`, base heights `db − 1`).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm Verifier Verifier.V4

/-- The preprocessed root a ZK binding absorbs (shard `0`: `com_F`). -/
def preEnc : Option Digest → List Fp
  | some r => r.toList.map FE.toF
  | none => []

/-- The per-instance block of a ZK binding: `db, db − 1, width, 4`. -/
def instBlockZk (s : ZkShardSpec) (pf : ZkBatchProof) (i : ℕ) : List Fp :=
  encUsize pf.degreeBits[i]! ++ (encUsize (pf.degreeBits[i]! - 1) ++
    (encUsize (s.zkAirs.getD i default).mainWidth ++ encUsize zkNumChunks))

/-- The public values a ZK binding absorbs: `id_start, is_final`, `id_start`, `id_start`. -/
def pubListZk (s : ZkShardSpec) : List Fp :=
  [(FE.ofNat s.idStart).toF, (if s.isFinal then FE.one else FE.zero).toF,
   (FE.ofNat s.idStart).toF, (FE.ofNat s.idStart).toF]

theorem pubs_flatZk (s : ZkShardSpec) :
    (s.publicValues.flatMap fun v => v.map FE.toF) = pubListZk s := by
  unfold ZkShardSpec.publicValues pubListZk
  cases s.withInput <;> simp

theorem length_instBlockZk (s : ZkShardSpec) (pf : ZkBatchProof) (i : ℕ) :
    (instBlockZk s pf i).length = 12 := rfl

theorem zkAirs_length_le (s : ZkShardSpec) : s.zkAirs.length ≤ 5 := by
  unfold ZkShardSpec.zkAirs; rw [zkShardAirs_length]; unfold dOff; split <;> omega

theorem zkAirs_length_eq (s : ZkShardSpec) : s.zkAirs.length = if s.withInput then 5 else 4 := by
  unfold ZkShardSpec.zkAirs; rw [zkShardAirs_length]; unfold dOff; split <;> rfl

theorem length_preEnc {r : Option Digest} {s : ZkShardSpec} (hr : r.isSome = s.withInput) :
    (preEnc r).length = if s.zkAirs.length = 5 then 6 else 0 := by
  rw [zkAirs_length_eq]
  cases r <;> cases hw : s.withInput <;> simp_all [preEnc, Digest.toList]

theorem encBindingZk_eq (s : ZkShardSpec) (pf : ZkBatchProof) (r : Option Digest)
    (hc : pf.mainCommit.size = 1) :
    encBindingZk s pf r = encUsize s.zkAirs.length ++ ((List.range s.zkAirs.length).flatMap
      (instBlockZk s pf) ++ ((pf.mainCommit[0]'(by omega)).toList.map FE.toF ++ (pubListZk s ++
      ((s.zkAirs.flatMap fun a => encUsize a.preWidth) ++ preEnc r)))) := by
  unfold encBindingZk
  rw [pubs_flatZk]
  have : pf.mainCommit.toList = [pf.mainCommit[0]'(by omega)] := by
    apply List.ext_getElem (by simp [hc]) (fun i h1 h2 => ?_)
    simp at h2 ⊢
    have : i = 0 := by omega
    subst this; rfl
  unfold encCommit
  rw [this]
  cases r <;> simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
    preEnc] <;> rfl

theorem length_encBindingZk (s : ZkShardSpec) (pf : ZkBatchProof) (r : Option Digest)
    (hc : pf.mainCommit.size = 1) (hr : r.isSome = s.withInput) :
    (encBindingZk s pf r).length = bindLenZk s.zkAirs.length := by
  rw [encBindingZk_eq s pf r hc]
  simp only [List.length_append, length_encUsize, length_digest,
    length_flatMap_uniform _ (length_instBlockZk s pf), List.length_range,
    length_flatMap_uniform (fun a : Air => encUsize a.preWidth) (fun a => length_encUsize a.preWidth),
    length_preEnc hr]
  unfold bindLenZk pubListZk; simp; ring

section Binding

variable (pre rest : List Fp) (s : ZkShardSpec) (pf : ZkBatchProof) (r : Option Digest)
  (hc : pf.mainCommit.size = 1)
include hc

omit hc in
theorem rd_bindZk (j : ℕ) :
    rd (pre ++ (encBindingZk s pf r ++ rest)) (pre.length + j) = rd (encBindingZk s pf r ++ rest) j :=
  rd_append_right _ _ _

theorem bK_bindZk : bK (pre ++ (encBindingZk s pf r ++ rest)) pre.length = s.zkAirs.length := by
  unfold bK
  rw [show pre.length = pre.length + 0 from rfl, rd_bindZk pre rest s pf r, encBindingZk_eq s pf r hc,
    List.append_assoc, rd_append_left (by rw [length_encUsize]; omega)]
  show ((s.zkAirs.length : Fp)).val = _
  apply val_small
  have := zkAirs_length_le s
  omega

omit hc in
theorem lenBZk : ((List.range s.zkAirs.length).flatMap (instBlockZk s pf)).length =
    12 * s.zkAirs.length := by
  rw [length_flatMap_uniform _ (length_instBlockZk s pf), List.length_range]

omit hc in
theorem lenWZk : (s.zkAirs.flatMap fun a => encUsize a.preWidth).length = 3 * s.zkAirs.length :=
  length_flatMap_uniform (fun a : Air => encUsize a.preWidth) (fun _ => length_encUsize _) _

theorem rd_bindZk_inst {i : ℕ} (hi : i < s.zkAirs.length) :
    rd (pre ++ (encBindingZk s pf r ++ rest)) (pre.length + 3 + 12 * i) =
      (pf.degreeBits[i]! : Fp) := by
  rw [show pre.length + 3 + 12 * i = pre.length + (3 + (12 * i + 0)) by ring,
    rd_bindZk pre rest s pf r, encBindingZk_eq s pf r hc, List.append_assoc]
  rw [show 3 + (12 * i + 0) = (encUsize s.zkAirs.length).length + (12 * i + 0) from rfl,
    rd_append_right, List.append_assoc, rd_append_left (by rw [lenBZk s pf]; omega),
    rd_flatMap _ (length_instBlockZk s pf) _ i 0 (by simpa using hi) (by norm_num)]
  simp only [List.getElem_range]
  rfl

theorem rd_bindZk_main (j : ℕ) (hj : j < 6) :
    rd (pre ++ (encBindingZk s pf r ++ rest)) (pre.length + 3 + 12 * s.zkAirs.length + j) =
      ((pf.mainCommit[0]'(by omega)).toList.map FE.toF).getD j 0 := by
  rw [show pre.length + 3 + 12 * s.zkAirs.length + j =
      pre.length + (3 + (12 * s.zkAirs.length + j)) by ring,
    rd_bindZk pre rest s pf r, encBindingZk_eq s pf r hc]
  simp only [List.append_assoc]
  rw [show 3 + (12 * s.zkAirs.length + j) =
      (encUsize s.zkAirs.length).length + (12 * s.zkAirs.length + j) from rfl, rd_append_right,
    ← lenBZk s pf, rd_append_right, rd_append_left (by rw [length_digest]; exact hj)]
  rfl

theorem rd_bindZk_pub (j : ℕ) (hj : j < 4) :
    rd (pre ++ (encBindingZk s pf r ++ rest)) (pre.length + 9 + 12 * s.zkAirs.length + j) =
      (pubListZk s).getD j 0 := by
  rw [show pre.length + 9 + 12 * s.zkAirs.length + j =
      pre.length + (3 + (12 * s.zkAirs.length + (6 + j))) by ring,
    rd_bindZk pre rest s pf r, encBindingZk_eq s pf r hc]
  simp only [List.append_assoc]
  rw [show 3 + (12 * s.zkAirs.length + (6 + j)) = (encUsize s.zkAirs.length).length +
      (12 * s.zkAirs.length + (6 + j)) from rfl, rd_append_right, ← lenBZk s pf, rd_append_right,
    show 6 + j = ((pf.mainCommit[0]'(by omega)).toList.map FE.toF).length + j from rfl,
    rd_append_right, rd_append_left (by unfold pubListZk; simp; exact hj)]
  rfl

theorem rd_bindZk_pre (j : ℕ) :
    rd (pre ++ (encBindingZk s pf r ++ rest)) (pre.length + 13 + 15 * s.zkAirs.length + j) =
      rd (preEnc r ++ rest) j := by
  rw [show pre.length + 13 + 15 * s.zkAirs.length + j =
      pre.length + (3 + (12 * s.zkAirs.length + (6 + (4 + (3 * s.zkAirs.length + j))))) by ring,
    rd_bindZk pre rest s pf r, encBindingZk_eq s pf r hc]
  simp only [List.append_assoc]
  rw [show 3 + (12 * s.zkAirs.length + (6 + (4 + (3 * s.zkAirs.length + j)))) =
      (encUsize s.zkAirs.length).length + (12 * s.zkAirs.length + (6 + (4 + (3 * s.zkAirs.length + j))))
      from rfl, rd_append_right, ← lenBZk s pf, rd_append_right,
    show 6 + (4 + (3 * s.zkAirs.length + j)) = ((pf.mainCommit[0]'(by omega)).toList.map FE.toF).length +
      (4 + (3 * s.zkAirs.length + j)) from rfl, rd_append_right,
    show 4 + (3 * s.zkAirs.length + j) = (pubListZk s).length + (3 * s.zkAirs.length + j) from rfl,
    rd_append_right, ← lenWZk s, rd_append_right]

theorem bW_bindZk : bW (pre ++ (encBindingZk s pf r ++ rest)) pre.length = s.withInput := by
  unfold bW
  rw [bK_bindZk pre rest s pf r hc, zkAirs_length_eq]
  cases s.withInput <;> rfl

theorem bDbZk_bind (hdb : pf.degreeBits.size = s.zkAirs.length)
    (hle : ∀ i < s.zkAirs.length, pf.degreeBits[i]! + 1 ≤ 32) :
    bDbZk (pre ++ (encBindingZk s pf r ++ rest)) pre.length = fun i => pf.degreeBits[i]! := by
  funext i
  unfold bDbZk
  rw [bK_bindZk pre rest s pf r hc]
  split_ifs with hi
  · rw [rd_bindZk_inst pre rest s pf r hc hi]
    exact val_small (by have := hle i hi; omega)
  · rw [getElem!_neg pf.degreeBits i (by omega)]; rfl

theorem bMainZk_bind :
    bMainZk (pre ++ (encBindingZk s pf r ++ rest)) pre.length =
      digestBlk (pf.mainCommit[0]'(by omega)) := by
  funext j
  unfold bMainZk blkAt
  rw [bK_bindZk pre rest s pf r hc, rd_bindZk_main pre rest s pf r hc j j.2]
  fin_cases j <;> rfl

theorem bPreZk_bind (d : Digest) :
    bPreZk (pre ++ (encBindingZk s pf (some d) ++ rest)) pre.length = digestBlk d := by
  funext j
  unfold bPreZk blkAt
  rw [bK_bindZk pre rest s pf (some d) hc, rd_bindZk_pre pre rest s pf (some d) hc j]
  unfold preEnc
  rw [rd_append_left (by rw [length_digest]; exact j.2)]
  fin_cases j <;> rfl

theorem bPubZk_bind :
    bPubZk (pre ++ (encBindingZk s pf r ++ rest)) pre.length =
      fun i => (s.publicValues.getD i []).map FE.toF := by
  funext i
  unfold bPubZk
  rw [bW_bindZk pre rest s pf r hc, bK_bindZk pre rest s pf r hc]
  have h0 := rd_bindZk_pub pre rest s pf r hc 0 (by norm_num)
  have h1 := rd_bindZk_pub pre rest s pf r hc 1 (by norm_num)
  simp only [Nat.add_zero] at h0
  rw [h0, show pre.length + 10 + 12 * s.zkAirs.length = pre.length + 9 + 12 * s.zkAirs.length + 1
    by ring, h1]
  unfold pubsOfZk ZkShardSpec.publicValues pubListZk
  cases s.withInput <;> rcases i with _ | _ | _ | _ | _ | i <;> simp

end Binding

/-- **The row shape of a ZK binding**: the shard's ZK AIRs, base heights `db − 1`, publics. -/
theorem bShapeZk_bind (pre rest : List Fp) (sh : ZkShard) (hc : sh.proof.mainCommit.size = 1)
    (hdb : sh.proof.degreeBits.size = sh.spec.zkAirs.length)
    (hle : ∀ i < sh.spec.zkAirs.length, sh.proof.degreeBits[i]! + 1 ≤ 32) :
    bShapeZk (pre ++ (encBindingZk sh.spec sh.proof sh.preRoot ++ rest)) pre.length =
      sh.rowShape := by
  unfold bShapeZk ZkShard.rowShape ZkShard.tdb ZkShard.db ZkShard.pubF
  rw [bW_bindZk pre rest sh.spec sh.proof sh.preRoot hc,
    bDbZk_bind pre rest sh.spec sh.proof sh.preRoot hc hdb hle,
    bPubZk_bind pre rest sh.spec sh.proof sh.preRoot hc]
  rfl


end Verifier.V4.Zk
