import Verifier.V4.Proof.CommitmentFile
import Verifier.V4.Exec.ZkCommit

/-!
# The `.fcom` file is the statement

`decodeFormulaCommitment (encodeFormulaCommitment f) = some f` for every statement whose log
height the decoder accepts (`[10, 30]`) and whose root words are canonical (`< p`): the ZK
analogue of `decodeCommitment_encodeCommitment` (`V4/Proof/CommitmentFile.lean`), whose
byte-level lemmas (`le64`, `digest_of_drop`) apply to the root; the `u32` log height is new.
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Verifier Verifier.V4 Verifier.Parser

/-- The four little-endian bytes of `x`. -/
def le32 (x : Nat) : List UInt8 := (List.range 4).map fun k => (x / 256 ^ k % 256).toUInt8

theorem le32_length (x : Nat) : (le32 x).length = 4 := by simp [le32]

/-- The four bytes of `x < 2^32`, little-endian, give back `x`. -/
theorem fold4 (x : Nat) (hx : x < 2 ^ 32) :
    (List.range 4).foldr (fun k acc => acc * 256 + x / 256 ^ k % 256) 0 = x := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldr_append,
    List.foldr_cons, List.foldr_nil]
  simp only [Nat.reducePow, Nat.pow_zero, Nat.div_one, Nat.zero_mul, Nat.zero_add]
  omega

/-- **`u32` reads back `le32 x`**, wherever it starts. -/
theorem uintLE4_of_drop (b : ByteArray) (i x : Nat) (R : List UInt8) (hx : x < 2 ^ 32)
    (h : b.data.toList.drop i = le32 x ++ R) :
    Parser.uintLE 4 b i = some (x, i + 4) := by
  have hlen : i + 4 ≤ b.size := by
    have := congrArg List.length h
    simp only [List.length_drop, List.length_append, le32_length, Array.length_toList] at this
    simp only [ByteArray.size]
    omega
  have hget : ∀ k < 4, (b.get! (i + k)).toNat = x / 256 ^ k % 256 := by
    intro k hk
    have e : b.data.toList[i + k]? = (le32 x)[k]? := by
      rw [← List.getElem?_drop, h, List.getElem?_append_left (by rw [le32_length]; exact hk)]
    obtain ⟨bs⟩ := b
    have hi : i + k < bs.size := by simp only [ByteArray.size] at hlen; omega
    show (bs[i + k]!).toNat = _
    rw [getElem!_pos bs (i + k) hi]
    simp only [Array.getElem?_toList, le32, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Array.getElem?_eq_getElem hi, Option.some.injEq] at e
    rw [e]
    show (UInt8.ofNat _).toNat = _
    rw [UInt8.toNat_ofNat']
    omega
  unfold Parser.uintLE
  simp only [hlen, ↓reduceIte]
  congr 2
  rw [← fold4 x hx]
  exact foldr_congr_range _ _ fun k hk acc => by rw [hget k (List.mem_range.1 hk)]

theorem drop_drop4 {L R : List UInt8} {i x : Nat} (h : L.drop i = le32 x ++ R) :
    L.drop (i + 4) = R := by
  rw [← List.drop_drop, h, List.drop_append_of_le_length (by rw [le32_length]; exact Nat.le_refl 4),
    ← le32_length x, List.drop_length, List.nil_append]

/-- `gl` reads back the eight bytes of a canonical word. -/
theorem gl_of_drop (b : ByteArray) (i : Nat) (w : FE) (R : List UInt8) (hw : w.v.toNat < P)
    (h : b.data.toList.drop i = le64 w.v.toNat ++ R) :
    Parser.gl b i = some (w, i + 8) := by
  unfold Parser.gl
  rw [parser_bind_some (p := Parser.u64) (uintLE8_of_drop b i _ R w.v.toNat_lt h)]
  have : w.v.toNat.toUInt64 = w.v := UInt64.toNat.inj (by simp)
  simp only [hw, ↓reduceIte, this]
  rfl

/-- `Parser3.digest` reads back the 48 bytes of a canonical digest. -/
theorem digest3_of_drop (b : ByteArray) (i : Nat) (d : Digest) (R : List UInt8)
    (hd : ∀ w ∈ d.words, w < P) (h : b.data.toList.drop i = d.words.flatMap le64 ++ R) :
    Parser3.digest b i = some (d, i + 48) := by
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := d
  simp only [Digest.words, Digest.toList, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc] at h
  simp only [Digest.words, Digest.toList, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hd
  unfold Parser3.digest
  have h1 := drop_drop8 h
  have h2 := drop_drop8 h1
  have h3 := drop_drop8 h2
  have h4 := drop_drop8 h3
  have h5 := drop_drop8 h4
  rw [parser_bind_some (gl_of_drop b _ _ _ c0 h), parser_bind_some (gl_of_drop b _ _ _ c1 h1),
    parser_bind_some (gl_of_drop b _ _ _ c2 h2), parser_bind_some (gl_of_drop b _ _ _ c3 h3),
    parser_bind_some (gl_of_drop b _ _ _ c4 h4), parser_bind_some (gl_of_drop b _ _ _ c5 h5)]
  rfl

theorem fcomMagic_length : fcomMagic.length = 8 := by decide +kernel

/-- The `.fcom` encoding of a statement with a `u32` log height and a canonical root decodes
back to it exactly when the decoder's log-height bounds hold. -/
theorem decodeFormulaCommitment_encode_eq (f : ZkFormulaCommitment) (hlh : f.logHeight < 2 ^ 32)
    (hroot : ∀ w ∈ f.root.words, w < P) :
    decodeFormulaCommitment (encodeFormulaCommitment f) =
      if zkMinLogHeight ≤ f.logHeight && f.logHeight ≤ zkMaxLogHeight then some f else none := by
  have hd : (encodeFormulaCommitment f).data.toList = fcomMagic ++ (le32 f.logHeight ++
      (f.root.words.flatMap le64 ++ [])) := by
    simp [encodeFormulaCommitment, le32]
  have e0 : (encodeFormulaCommitment f).data.toList.drop 8 = le32 f.logHeight ++
      (f.root.words.flatMap le64 ++ []) := by
    rw [hd, ← fcomMagic_length, List.drop_left]
  have e1 := drop_drop4 e0
  have hk : ParserCommitment.fcomBody (encodeFormulaCommitment f) 8 = some (f, 8 + 4 + 48) := by
    unfold ParserCommitment.fcomBody
    rw [parser_bind_some (p := Parser.u32) (uintLE4_of_drop _ _ _ _ hlh e0),
      parser_bind_some (digest3_of_drop _ _ _ _ hroot e1)]
    rfl
  have hsize : (encodeFormulaCommitment f).size = fcomLen := by
    have := congrArg List.length hd
    have hl : (f.root.words.flatMap le64).length = 48 := by
      simp [Digest.words, Digest.toList, le64_length]
    simp only [Array.length_toList, List.length_append, fcomMagic_length, le32_length, hl,
      List.length_nil] at this
    simp only [ByteArray.size, fcomLen]
    omega
  unfold decodeFormulaCommitment
  rw [hd, List.take_left' fcomMagic_length]
  simp only [hsize, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ite_false, hk]

/-- **The `.fcom` round trip.** -/
theorem decodeFormulaCommitment_encode (f : ZkFormulaCommitment)
    (hlo : zkMinLogHeight ≤ f.logHeight) (hhi : f.logHeight ≤ zkMaxLogHeight)
    (hroot : ∀ w ∈ f.root.words, w < P) :
    decodeFormulaCommitment (encodeFormulaCommitment f) = some f := by
  have hlh : f.logHeight < 2 ^ 32 := by
    simp only [zkMaxLogHeight] at hhi
    omega
  rw [decodeFormulaCommitment_encode_eq f hlh hroot]
  simp [hlo, hhi]

end Verifier.V4.Zk
