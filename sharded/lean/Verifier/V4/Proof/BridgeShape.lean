import Verifier.V4.Proof.BridgeAirs

/-!
# What `shapeOK` guarantees about one shard

The structural checks of `verify_sharded_parts` for one shard (`Verifier.V4.shapeOK`), as
propositions.
-/

namespace Verifier.V4

open Verifier

/-- The facts `shapeOK` establishes and the proof uses. -/
structure ShapeFacts (cnf : Cnf) (s : ShardSpec) (pf : BatchProof) : Prop where
  db_size : pf.degreeBits.size = s.airs.length
  inst_size : pf.instances.size = s.airs.length
  term_size : pf.lookupTerminals.size = s.airs.length
  db_le : ∀ i < s.airs.length, pf.degreeBits[i]! ≤ 32
  db_input : s.withInput = true → pf.degreeBits[0]! = inputDb cnf
  db_rng : pf.degreeBits[s.airs.length - 1]! = rangeBits
  weighted : weightedHeight s.airs pf.degreeBits < P
  permLocal : ∀ i < s.airs.length,
    (pf.instances[i]!).permutationLocal.size = permWidth (s.airs.getD i default)
  permNext : ∀ i < s.airs.length,
    (pf.instances[i]!).permutationNext.size = permWidth (s.airs.getD i default)

theorem shapeFacts_of {cnf : Cnf} {s : ShardSpec} {pf : BatchProof}
    (h : shapeOK cnf s pf = true) : ShapeFacts cnf s pf := by
  simp only [shapeOK, shapeOKDb, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Array.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, h6⟩, -⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  refine ⟨h1, h2, h3, fun i hi => ?_, fun hw => ?_, h9, h10, fun i hi => (h11 i hi).1.2,
    fun i hi => (h11 i hi).2⟩
  · have hi' : i < pf.degreeBits.size := by omega
    rw [getElem!_pos pf.degreeBits i hi']
    exact h6 i hi'
  · rcases h8 with h8 | h8
    · rw [h8] at hw; exact absurd hw Bool.false_ne_true
    · exact h8

end Verifier.V4
