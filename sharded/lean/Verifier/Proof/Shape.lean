import Verifier.Proof.Basic

/-!
# What `shapeOK` guarantees

The structural checks of `verify_parts` / `verify_batch`, as propositions.
-/

namespace Verifier

/-- The facts `shapeOK` establishes and the proof uses. -/
structure ShapeFacts (pub : Publics) (pf : BatchProof) : Prop where
  idEnd_lt : pub.idEnd < maxId
  idStart_le : pub.idStart ≤ pub.idEnd
  inst_size : pf.instances.size = 5
  db_size : pf.degreeBits.size = 5
  term_size : pf.lookupTerminals.size = 5
  db_le : ∀ i < 5, pf.degreeBits[i]! ≤ 32
  db_input : pf.degreeBits[0]! = log2 (nextPow2 (totalLits pub.cnf))
  db_rng : pf.degreeBits[4]! = 16
  mult : (List.range 5).foldl (fun acc i => acc + (airs.getD i default).countWeight *
    2 ^ pf.degreeBits[i]!) 0 < P
  budget : errorNumerator (fun i => pf.degreeBits[i]!) * 2 ^ securityBits < P * P
  roundBudget : roundBudgetOK (fun i => pf.degreeBits[i]!) = true
  permLocal : ∀ i < 5, (pf.instances[i]!).permutationLocal.size = permWidth (airs.getD i default)
  permNext : ∀ i < 5, (pf.instances[i]!).permutationNext.size = permWidth (airs.getD i default)

theorem shapeFacts_of {pub : Publics} {pf : BatchProof} (h : shapeOK pub pf = true) :
    ShapeFacts pub pf := by
  simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Array.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, -⟩, h8⟩, h9⟩, h10⟩, h11⟩, h13⟩, h14⟩, h12⟩ :=
    h
  refine ⟨h1, h2, h3, h4, h5, fun i hi => ?_, h9, h10, h11, h13, h14, fun i hi => (h12 i hi).1.2,
    fun i hi => (h12 i hi).2⟩
  have hi' : i < pf.degreeBits.size := by omega
  rw [getElem!_pos pf.degreeBits i hi']
  exact h8 i hi'

end Verifier
