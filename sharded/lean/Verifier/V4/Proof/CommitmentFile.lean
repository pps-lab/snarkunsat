import Verifier.V4.Exec.FormulaCommitment

/-!
# The commitment file

`decodeCommitment_encodeCommitment`: the file `starkunsat-verify-v4 --setup` writes
(`encodeCommitment`) decodes (`decodeCommitment`) to the formula commitment it was written
from, for every one whose two numbers fit in 64 bits (`--setup` refuses the others).  So the
commitment the verifier reads is the setup's.

Each `u64` is read back by `uintLE8_of_drop`; `word_of_drop` and `digest_of_drop` chain it
through the digest parser.
-/

namespace Verifier.V4

open Verifier.Parser

/-- `le64` writes eight bytes. -/
theorem le64_length (x : Nat) : (le64 x).length = 8 := by simp [le64]

/-- The eight bytes of `x < 2^64`, little-endian, give back `x`. -/
theorem fold8 (x : Nat) (hx : x < 2 ^ 64) :
    (List.range 8).foldr (fun k acc => acc * 256 + x / 256 ^ k % 256) 0 = x := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldr_append,
    List.foldr_cons, List.foldr_nil]
  simp only [Nat.reducePow, Nat.pow_zero, Nat.div_one, Nat.zero_mul, Nat.zero_add]
  omega

theorem foldr_congr_range {f g : Nat → Nat → Nat} (l : List Nat) (n : Nat)
    (h : ∀ k ∈ l, ∀ acc, f k acc = g k acc) : l.foldr f n = l.foldr g n := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [ih (fun k hk => h k (List.mem_cons_of_mem a hk)), h a List.mem_cons_self]

/-- **`u64` reads back `le64 x`**, wherever it starts. -/
theorem uintLE8_of_drop (b : ByteArray) (i x : Nat) (R : List UInt8) (hx : x < 2 ^ 64)
    (h : b.data.toList.drop i = le64 x ++ R) :
    Parser.uintLE 8 b i = some (x, i + 8) := by
  have hlen : i + 8 ≤ b.size := by
    have := congrArg List.length h
    simp only [List.length_drop, List.length_append, le64_length, Array.length_toList] at this
    simp only [ByteArray.size]
    omega
  have hget : ∀ k < 8, (b.get! (i + k)).toNat = x / 256 ^ k % 256 := by
    intro k hk
    have e : b.data.toList[i + k]? = (le64 x)[k]? := by
      rw [← List.getElem?_drop, h, List.getElem?_append_left (by rw [le64_length]; exact hk)]
    obtain ⟨bs⟩ := b
    have hi : i + k < bs.size := by simp only [ByteArray.size] at hlen; omega
    show (bs[i + k]!).toNat = _
    rw [getElem!_pos bs (i + k) hi]
    simp only [Array.getElem?_toList, le64, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Array.getElem?_eq_getElem hi, Option.some.injEq] at e
    rw [e]
    show (UInt8.ofNat _).toNat = _
    rw [UInt8.toNat_ofNat']
    omega
  unfold Parser.uintLE
  simp only [hlen, ↓reduceIte]
  congr 2
  rw [← fold8 x hx]
  exact foldr_congr_range _ _ fun k hk acc => by rw [hget k (List.mem_range.1 hk)]

theorem parser_bind_some {α β : Type} {p : Verifier.Parser α} {f : α → Verifier.Parser β}
    {b : ByteArray} {i j : Nat} {a : α} (h : p b i = some (a, j)) : (p >>= f) b i = f a b j := by
  show Parser.bind' p f b i = _
  unfold Parser.bind'
  rw [h]

theorem drop_drop8 {L R : List UInt8} {i x : Nat} (h : L.drop i = le64 x ++ R) :
    L.drop (i + 8) = R := by
  rw [← List.drop_drop, h, List.drop_append_of_le_length (by rw [le64_length]; exact Nat.le_refl 8),
    ← le64_length x, List.drop_length, List.nil_append]

theorem word_of_drop (b : ByteArray) (i : Nat) (w : FE) (R : List UInt8)
    (h : b.data.toList.drop i = le64 w.v.toNat ++ R) :
    ParserCommitment.word b i = some (w, i + 8) := by
  unfold ParserCommitment.word
  rw [parser_bind_some (p := Parser.u64) (uintLE8_of_drop b i _ R w.v.toNat_lt h)]
  show some ((⟨w.v.toNat.toUInt64⟩ : FE), i + 8) = _
  have : w.v.toNat.toUInt64 = w.v := UInt64.toNat.inj (by simp)
  rw [this]

theorem digest_of_drop (b : ByteArray) (i : Nat) (d : Digest) (R : List UInt8)
    (h : b.data.toList.drop i = d.words.flatMap le64 ++ R) :
    ParserCommitment.digest b i = some (d, i + 48) := by
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := d
  simp only [Digest.words, Digest.toList, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc] at h
  unfold ParserCommitment.digest
  have h1 := drop_drop8 h
  have h2 := drop_drop8 h1
  have h3 := drop_drop8 h2
  have h4 := drop_drop8 h3
  have h5 := drop_drop8 h4
  rw [parser_bind_some (word_of_drop b _ _ _ h), parser_bind_some (word_of_drop b _ _ _ h1),
    parser_bind_some (word_of_drop b _ _ _ h2), parser_bind_some (word_of_drop b _ _ _ h3),
    parser_bind_some (word_of_drop b _ _ _ h4), parser_bind_some (word_of_drop b _ _ _ h5)]
  rfl

theorem drop_digest {L R : List UInt8} {i : Nat} {d : Digest}
    (h : L.drop i = d.words.flatMap le64 ++ R) : L.drop (i + 48) = R := by
  have hl : (d.words.flatMap le64).length = 48 := by
    simp [Digest.words, Digest.toList, le64_length]
  rw [← List.drop_drop, h, List.drop_append_of_le_length (by rw [hl]; exact Nat.le_refl 48),
    ← hl, List.drop_length, List.nil_append]

/-- **The commitment file decodes to the commitment**, for every formula commitment whose two
numbers fit in 64 bits. -/
theorem decodeCommitment_encodeCommitment (k : FormulaCommitment)
    (h1 : k.firstDerivedId < 2 ^ 64) (h2 : k.inputDb < 2 ^ 64) :
    decodeCommitment (encodeCommitment k) = some k := by
  have hd : (encodeCommitment k).data.toList = commitmentMagic ++ (le64 k.firstDerivedId ++
      (le64 k.inputDb ++ (k.rootIn.words.flatMap le64 ++
        (k.rootRng.words.flatMap le64 ++ [])))) := by
    simp [encodeCommitment, List.flatMap_append]
  have hm : commitmentMagic.length = 8 := rfl
  have e0 : (encodeCommitment k).data.toList.drop 8 = le64 k.firstDerivedId ++
      (le64 k.inputDb ++ (k.rootIn.words.flatMap le64 ++
        (k.rootRng.words.flatMap le64 ++ []))) := by
    rw [hd, ← hm, List.drop_left]
  have e1 := drop_drop8 e0
  have e2 := drop_drop8 e1
  have e3 := drop_digest e2
  have e4 := drop_digest e3
  have hk : ParserCommitment.commitment (encodeCommitment k) 8 = some (k, 8 + 8 + 8 + 48 + 48) := by
    unfold ParserCommitment.commitment
    rw [parser_bind_some (p := Parser.u64) (uintLE8_of_drop _ _ _ _ h1 e0),
      parser_bind_some (p := Parser.u64) (uintLE8_of_drop _ _ _ _ h2 e1),
      parser_bind_some (digest_of_drop _ _ _ _ e2), parser_bind_some (digest_of_drop _ _ _ _ e3)]
    rfl
  have hsize : (encodeCommitment k).size = 8 + 8 + 8 + 48 + 48 := by
    have := congrArg List.length e4
    simp only [List.length_drop, List.length_nil, Array.length_toList] at this
    simp only [ByteArray.size]
    have hpos : 8 + 8 + 8 + 48 + 48 ≤ (encodeCommitment k).data.size := by
      have := congrArg List.length hd
      simp only [Array.length_toList, List.length_append, hm, le64_length, List.length_nil] at this
      have hl : ∀ d : Digest, (d.words.flatMap le64).length = 48 := fun d => by
        simp [Digest.words, Digest.toList, le64_length]
      rw [hl, hl] at this
      omega
    omega
  unfold decodeCommitment
  rw [hd, List.take_left' hm]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hk, hsize, beq_self_eq_true,
    ite_true]

end Verifier.V4
