import Verifier.V4.Proof.Ipm.Data

/-!
# Extraction at the root's creation

`extractC h root` reads the tree off the history up to the first forward-first call whose
output rate is `root` (`rootIdx`).  It is the same for every history that contains that call
(`extractC_prefix`), and an accepted opening is extracted by it (`extractC_merkleVerify`): every
call of an accepted path first occurs no later than the top call, which creates the root
(`rootIdx_of_path`, `mroot_ff`, `ff_unique`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash OracleComp

/-! ## Extraction at the root's creation is stable -/

theorem rootIdx_prefix {h t : Hist 6} (hp : h <+: t) {root : Blk 6} {i : ℕ}
    (hr : rootIdx h root = some i) : rootIdx t root = some i := by
  unfold rootIdx at hr ⊢
  cases hf : findFF h (fun e => lo e.2 = root) with
  | none => rw [hf] at hr; simp at hr
  | some r =>
    rw [hf] at hr
    rw [findFF_prefix hp hf]
    exact hr

theorem rootIdx_lt {h : Hist 6} {root : Blk 6} {i : ℕ} (hr : rootIdx h root = some i) :
    i < h.length := by
  unfold rootIdx at hr
  cases hf : findFF h (fun e => lo e.2 = root) with
  | none => rw [hf] at hr; simp at hr
  | some r =>
    rw [hf] at hr
    simp only [Option.map_some, Option.some.injEq] at hr
    subst hr
    rcases r with ⟨i, e⟩
    exact findFF_some_lt hf

theorem extractC_of_rootIdx {h : Hist 6} {root : Blk 6} {i : ℕ} (hr : rootIdx h root = some i)
    (dims : List (ℕ × ℕ)) (idx : ℕ) :
    extractC h root dims idx = extractRows (h.take (i + 1)) root dims idx := by
  unfold extractC; rw [hr]

theorem extractC_prefix {h t : Hist 6} (hp : h <+: t) {root : Blk 6} {i : ℕ}
    (hr : rootIdx h root = some i) (dims : List (ℕ × ℕ)) (idx : ℕ) :
    extractC h root dims idx = extractC t root dims idx := by
  rw [extractC_of_rootIdx hr, extractC_of_rootIdx (rootIdx_prefix hp hr)]
  obtain ⟨u, rfl⟩ := hp
  rw [List.take_append_of_le_length (by have := rootIdx_lt hr; omega)]

theorem mcalls_ne {π : StW 6 → StW 6} {G0 : List Fp} (hG : G0 ≠ []) :
    ∀ ss : List (MStep 6), mcalls π G0 ss ≠ []
  | [] => by
    show spongeIns π 0 (chunk 6 G0) ≠ []
    rw [Ne, spongeIns_eq_nil, chunk_eq_nil (by norm_num)]; exact hG
  | (b, s, g) :: ss => by
    rw [mcalls_cons]; simp

section Trace

variable {t : Hist 6} {π : Equiv.Perm St12} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **The root of a path is created by its top call.** -/
theorem rootIdx_of_path {G0 : List Fp} {ss : List (MStep 6)}
    (hin : ∀ y ∈ mcalls π G0 ss, y ∈ t.map inp) (hne : mcalls π G0 ss ≠ []) :
    ∃ top ∈ mcalls π G0 ss, rootIdx t (mroot π G0 ss) = some (firstIdx t top) ∧
      ∀ y ∈ mcalls π G0 ss, firstIdx t y ≤ firstIdx t top := by
  rcases mroot_ff ht hnc hin with ⟨h0, -⟩ | ⟨top, htop, hr, hall⟩
  · exact absurd h0 hne
  refine ⟨top, htop, ?_, fun y hy => (hall y hy).2⟩
  have hx := hin top htop
  have hf := (hall top htop).1
  unfold rootIdx
  have key := findFF_unique ht hx hf (P := fun e => lo e.2 = mroot π G0 ss) (m := t.length)
    (firstIdx_lt hx) (by simp [hr]) (fun z hz hfz hP => ?_)
  · rw [List.take_length] at key
    rw [key]; rfl
  · simp only at hP
    exact ff_unique' ht hnc hz hx hfz hf (s₁ := false) (s₂ := false) (j := 0) zero_mem_offsets
      (by rw [off_zero, add_zero]; show lo (π z) = lo (π top); rw [hP, hr])

/-- **Accepted openings are extracted at the root's creation.** -/
theorem extractC_merkleVerify {commit : Array Digest} {dims : List (ℕ × ℕ)} {index : ℕ}
    {rows : Array (Array FE)} {path : Array Digest}
    (hacc : (merkleVerify commit dims index rows path).eval (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (merkleVerify commit dims index rows path).log (liftPerm12 π), logEntry12 e ∈ t)
    {root : Digest} (hroot : commit[0]? = some root)
    (hG : 0 < Verifier.Hash.widthAt dims (Verifier.Hash.mgeom dims).2.1) :
    (∃ i, rootIdx t (digestBlk root) = some i) ∧
      extractC t (digestBlk root) dims index = some (Verifier.Hash.rowsF rows) := by
  obtain ⟨hlen, -, -, -, hw, -, root', hroot', hr, hl⟩ := merkleVerify_true π hacc
  rw [hroot] at hroot'
  obtain rfl := Option.some.inj hroot'
  have hin : ∀ y ∈ mcalls π _ _, y ∈ t.map inp := fun y hy =>
    mem_inputs_of_log hlog (by rw [hl]; exact hy)
  have hG0 : (Verifier.Hash.mvRows dims rows ((dims.map (·.2)).foldl max 0)).map FE.toF ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [List.length_map, Verifier.Hash.length_mvRows hlen hw] at this
    simp only [List.length_nil] at this
    exact (Nat.pos_iff_ne_zero.1 hG) this
  obtain ⟨top, htop, hri, hle⟩ := rootIdx_of_path ht hnc hin (mcalls_ne hG0 _)
  rw [← hr] at hri
  refine ⟨⟨_, hri⟩, ?_⟩
  rw [extractC_of_rootIdx hri]
  exact merkleVerify_extract_at ht hnc hacc hlog hroot fun y hy => by
    rw [hl] at hy; exact Nat.lt_succ_of_le (hle y hy)

end Trace

end Verifier.V4.Ipm
