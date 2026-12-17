import Verifier.V4.Proof.Ipm.DetDefs

/-!
# Det step: the batch data at a call of a shard's chain is the shard's

At any call whose absorbed elements start with shard `k`'s pre-`α` transcript (`X.encA k`),
the data `batchData h bs` reads off the absorbed list is shard `k`'s: kind, instance count,
shape, shared pair, terminals and input roots (`batch_fields`, `batch_root1`); with those roots
created before `h`, the committed rows it extracts are `X.C k`'s (`batch_input`), hence its
committed polynomials are `X.O k`'s (`batch_O`, `batch_O_quot`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp

theorem terms_some {cnf : Cnf} {s : ShardSpec} {pf : BatchProof} (h : shapeOK cnf s pf = true) :
    ∀ t ∈ pf.lookupTerminals.toList, t.isSome := by
  simp only [shapeOK, shapeOKDb, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Array.all_eq_true, and_assoc] at h
  obtain ⟨-, -, hts, -, -, -, -, -, -, -, h12⟩ := h
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hi' : i < s.airs.length := by simpa [hts] using hi
  have := (h12 i hi').2.2.2.2.2.2.2.1
  have hi'' : i < pf.lookupTerminals.size := by simpa using hi
  rw [getElem!_pos pf.lookupTerminals i hi''] at this
  simpa using this

theorem perm_size {pf : BatchProof} (h : commitsOK pf = true) :
    (pf.permutationCommit.getD #[]).size = 1 := by
  unfold commitsOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem main_size {pf : BatchProof} (h : commitsOK pf = true) : pf.mainCommit.size = 1 := by
  unfold commitsOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem quot_size {pf : BatchProof} (h : commitsOK pf = true) : pf.quotientCommit.size = 1 := by
  unfold commitsOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

theorem rootOf_one {cm : Array Digest} (h : cm.size = 1) :
    rootOf cm = digestBlk (cm[0]'(by omega)) := by
  unfold rootOf
  rw [Array.getElem?_eq_getElem (by omega)]
  rfl

theorem encCommit_one {cm : Array Digest} (h : cm.size = 1) :
    encCommit cm = (cm[0]'(by omega)).toList.map FE.toF := by
  unfold encCommit
  have : cm.toList = [cm[0]'(by omega)] := by
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      have : i = 0 := by simp at h2; omega
      subst this; simp
  rw [this]
  simp

/-- **The fields of the batch data at a call of shard `k`.** -/
theorem batch_fields (X : Ctx) {k : ℕ} (hk : k < X.n) (h : Hist 6) {bs : List (List Fp)}
    (hA : X.encA k <+: bs.flatten) :
    (batchData h bs).w = (X.sh k).spec.withInput ∧
    (batchData h bs).k = (X.sh k).spec.airs.length ∧
    (batchData h bs).S = (X.sh k).shape ∧
    (batchData h bs).aL = (X.ch k).alphaL.toK3 ∧
    (batchData h bs).bL = (X.ch k).betaL.toK3 ∧
    (batchData h bs).tau = (X.sh k).terminalK3 ∧
    ∀ a < 4, a ≠ 1 → (batchData h bs).roots a = rootOf ((X.OC k).getD a default).commit := by
  obtain ⟨rest, hrest⟩ := hA
  have hbs : bs.flatten = encPreAlpha (X.sh k) X.R.shared ++ rest := hrest.symm
  have hS := X.shape hk
  have hco := X.commits hk
  have S := shapeSizes_of hS
  have F := shapeFacts_of hS
  have hc := main_size hco
  have hp := perm_size hco
  have hsh := btRun_shared (liftPerm12 X.π) (X.sh k) X.R.shared
  refine ⟨bd_w _ _ rest hc h bs hbs, bd_k _ _ rest hc h bs hbs,
    bd_S _ _ rest hc h bs hbs S.db_size S.db_le, ?_, ?_,
    bd_tau _ _ rest hc h bs hbs hp F.term_size (terms_some hS), ?_⟩
  · rw [bd_aL _ _ rest hc h bs hbs, X.ch_eq, hsh.1]
  · rw [bd_bL _ _ rest hc h bs hbs, X.ch_eq, hsh.2]
  · intro a ha h1
    rcases a with _ | _ | _ | _ | a
    · rw [bd_root0 _ _ rest hc h bs hbs]
      exact (rootOf_one hc).symm
    · exact absurd rfl h1
    · rw [bd_root2 _ _ rest hc h bs hbs]
      rfl
    · rw [bd_root3 _ _ rest hc h bs hbs hp]
      exact (rootOf_one hp).symm
    · omega

/-- **The quotient root at a call after it.** -/
theorem batch_root1 (X : Ctx) {k : ℕ} (hk : k < X.n) (h : Hist 6) {bs : List (List Fp)}
    (hZ : X.encZ k <+: bs.flatten) :
    (batchData h bs).roots 1 = rootOf ((X.OC k).getD 1 default).commit := by
  obtain ⟨rest, hrest⟩ := hZ
  have hS := X.shape hk
  have hco := X.commits hk
  have F := shapeFacts_of hS
  have hc := main_size hco
  have hp := perm_size hco
  have hq := quot_size hco
  have hbs : bs.flatten = encPreAlpha (X.sh k) X.R.shared ++
      (encCommit (X.sh k).proof.quotientCommit ++ rest) := by
    rw [← hrest]; unfold Ctx.encZ Ctx.encA; simp [List.append_assoc]
  have hk' := bd_k _ _ _ hc h bs hbs
  have hlen := len_encPreAlpha (X.sh k) X.R.shared hc hp F.term_size (terms_some hS)
  show blkAt bs.flatten (lenAlpha (batchData h bs).k) = _
  rw [hk', hbs, ← hlen, show (encPreAlpha (X.sh k) X.R.shared).length =
    (encPreAlpha (X.sh k) X.R.shared).length + 0 from rfl, blkAt_append, encCommit_one hq,
    blkAt_digest]
  exact (rootOf_one hq).symm

/-- **The committed rows at a call of shard `k`** (for a root created before it). -/
theorem batch_input (X : Ctx) {k : ℕ} (hk : k < X.n) {h : Hist 6} (hp : h <+: X.t)
    {bs : List (List Fp)} (hA : X.encA k <+: bs.flatten) {a : ℕ} (ha : a < 4)
    (h1 : a = 1 → X.encZ k <+: bs.flatten)
    (hr : ∃ i, rootIdx h (rootOf ((X.OC k).getD a default).commit) = some i) :
    ((batchData h bs).C h).input a = (X.C k).input a := by
  obtain ⟨rest, hrest⟩ := hA
  have hbs : bs.flatten = encPreAlpha (X.sh k) X.R.shared ++ rest := hrest.symm
  have hS := X.shape hk
  have hco := X.commits hk
  have hroot : (batchData h bs).roots a = rootOf ((X.OC k).getD a default).commit := by
    by_cases ha1 : a = 1
    · subst ha1; exact batch_root1 X hk h (h1 rfl)
    · exact (batch_fields X hk h ⟨rest, hrest⟩).2.2.2.2.2.2 a ha ha1
  exact batch_input_eq (shapeSizes_of hS) (main_size hco) hp hbs (X.ch k).zeta hroot hr

/-- **The committed polynomials before `α`** at a call of shard `k`. -/
theorem batch_O (X : Ctx) {k : ℕ} (hk : k < X.n) {h : Hist 6} (hp : h <+: X.t)
    {bs : List (List Fp)} (hA : X.encA k <+: bs.flatten)
    (hr : ∀ a < 4, a ≠ 1 → ∃ i, rootIdx h (rootOf ((X.OC k).getD a default).commit) = some i) :
    ((batchData h bs).O h).main = (X.O k).main ∧ ((batchData h bs).O h).pre = (X.O k).pre ∧
      ((batchData h bs).O h).perm = (X.O k).perm := by
  obtain ⟨hw, -, hS, -⟩ := batch_fields X hk h hA
  have e0 := batch_input X hk hp hA (a := 0) (by norm_num) (by omega) (hr 0 (by norm_num) (by omega))
  have e2 := batch_input X hk hp hA (a := 2) (by norm_num) (by omega) (hr 2 (by norm_num) (by omega))
  have e3 := batch_input X hk hp hA (a := 3) (by norm_num) (by omega) (hr 3 (by norm_num) (by omega))
  refine ⟨?_, ?_, ?_⟩ <;> funext i c <;>
    simp only [BatchData.O, Ctx.O, oraclesOf, decAt, e0, e2, e3, hw, hS]

/-- **The quotient polynomials** at a call of shard `k` after `ζ`. -/
theorem batch_O_quot (X : Ctx) {k : ℕ} (hk : k < X.n) {h : Hist 6} (hp : h <+: X.t)
    {bs : List (List Fp)} (hZ : X.encZ k <+: bs.flatten)
    (hr : ∃ i, rootIdx h (rootOf ((X.OC k).getD 1 default).commit) = some i) :
    ((batchData h bs).O h).quot = (X.O k).quot := by
  have hA : X.encA k <+: bs.flatten := (List.prefix_append _ _).trans hZ
  obtain ⟨hw, -, hS, -⟩ := batch_fields X hk h hA
  have e1 := batch_input X hk hp hA (a := 1) (by norm_num) (fun _ => hZ) hr
  funext i ch c
  simp only [BatchData.O, Ctx.O, oraclesOf, decAt, e1, hw, hS]

end Verifier.V4.Ipm
