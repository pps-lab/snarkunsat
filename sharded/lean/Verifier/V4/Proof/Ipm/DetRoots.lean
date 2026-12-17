import Verifier.V4.Proof.Ipm.DetDefs

/-!
# Det step: the roots a round reads were created before it (`root_created`)

Every root of shard `k`'s commitments — the four input commitments of its claims and the
commit-phase commitments — is opened by an accepted Merkle check of the shard's PCS check
(query `0`: `PcsAccepts.query`, `QueryOK`, `openInput_spec`; for the commit phase,
`verifyQuery_merkle` below), whose calls are in the trace (`Ctx.pcsLog_inT`).  So the root is
the top of a Merkle path in the trace (`merkleVerify_true`), and once a call `c` of a chain has
absorbed it (`Absorbs`), it was created (`rootIdx`) in the history before `c` (`rootIdx_before`,
`ObsD.lean`; `mcalls_ne`; the absorbing call `x'` is `c.x` or an earlier call of `c`'s chain:
`duplex_timing`).

`roots_before`, `shared_roots_before`: the instances the rounds use.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp

/-- **An accepted `verifyQuery` passed every commit-phase Merkle check**, with its calls in
`W`. -/
theorem verifyQuery_merkle {f : S12 → S12} {W : List (S12 × S12)} {logMax : ℕ}
    {betas : Array EF3} {commits : Array Commitment} {steps : Array CommitPhaseStep} {i : ℕ}
    {ro : List (ℕ × EF3)} {folded : EF3}
    (h : (verifyQuery logMax betas commits steps i ro).eval f = some folded)
    (hW : ∀ e ∈ (verifyQuery logMax betas commits steps i ro).log f, e ∈ W) :
    ∀ r < steps.size, ∃ la hh idx row path,
      (merkleVerify (commits.getD r #[]) [(3 * 2 ^ la, hh)] idx #[row] path).eval f = true ∧
      ∀ e ∈ (merkleVerify (commits.getD r #[]) [(3 * 2 ^ la, hh)] idx #[row] path).log f,
        e ∈ W := by
  rcases ro with _ | ⟨first, rs⟩
  · simp [verifyQuery] at h
  rw [VQ.verifyQuery_eq] at h hW
  by_cases hf : (first.1 != logMax) = true
  · rw [ite_eq_left hf] at h; cases h
  rw [ite_eq_right hf] at h hW
  rw [Prog.eval_bind] at h
  rw [Prog.log_bind] at hW
  have key := Verifier.V4.Pcs.forIn_range_inv f steps.size (none, first.2, rs, logMax, i)
    (VQ.body logMax betas commits steps) W (fun e he => hW e (List.mem_append_left _ he))
    (fun j (st : VQ.St) => st.1 = none ∧ ∀ r < j, ∃ la hh idx row path,
      (merkleVerify (commits.getD r #[]) [(3 * 2 ^ la, hh)] idx #[row] path).eval f = true ∧
      ∀ e ∈ (merkleVerify (commits.getD r #[]) [(3 * 2 ^ la, hh)] idx #[row] path).log f,
        e ∈ W)
    (fun st => st.1 = some none) ⟨rfl, fun r hr => absurd hr (Nat.not_lt_zero _)⟩ ?_
  · generalize (forIn [:steps.size] (none, first.2, rs, logMax, i)
      (VQ.body logMax betas commits steps)).eval f = st at key h
    rcases key with ⟨-, hm⟩ | hq
    · exact hm
    · simp [VQ.post, OI.brk, hq] at h
  intro j hj st hst hbW
  obtain ⟨r0, fo, rest, logCur, idx⟩ := st
  obtain ⟨h1, hm⟩ := hst
  simp only at h1 hm
  subst h1
  unfold VQ.body at hbW ⊢
  dsimp only at hbW ⊢
  by_cases c1 : (!(decide (1 ≤ (steps[j]!).logArity) &&
      decide ((steps[j]!).logArity ≤ min maxLogArity logCur))) = true
  · right; rw [ite_eq_left c1]; exact ⟨_, rfl, rfl⟩
  rw [ite_eq_right c1] at hbW ⊢
  by_cases c2 : ((steps[j]!).siblingValues.size != 2 ^ (steps[j]!).logArity - 1) = true
  · right; rw [ite_eq_left c2]; exact ⟨_, rfl, rfl⟩
  rw [ite_eq_right c2] at hbW ⊢
  rw [Prog.eval_bind]
  rw [Prog.log_bind] at hbW
  generalize hmb : (merkleVerify (commits.getD j #[]) _ _ _ _).eval f = mb at hbW ⊢
  cases mb
  · right; exact ⟨_, rfl, rfl⟩
  left
  have hm' : ∀ r < j + 1, ∃ la hh idx row path,
      (merkleVerify (commits.getD r #[]) [(3 * 2 ^ la, hh)] idx #[row] path).eval f = true ∧
      ∀ e ∈ (merkleVerify (commits.getD r #[]) [(3 * 2 ^ la, hh)] idx #[row] path).log f,
        e ∈ W := by
    intro r hr
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
    · exact hm r hr
    · exact ⟨_, _, _, _, _, hmb, fun e he => hbW e (List.mem_append_left _ he)⟩
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rcases rest with _ | ⟨⟨lh, v⟩, rs'⟩
  · exact ⟨_, rfl, rfl, hm'⟩
  · by_cases hlh : (lh == logCur - (steps[j]!).logArity) = true
    · simp only [hlh, ite_true]; exact ⟨_, rfl, rfl, hm'⟩
    · simp only [hlh, ite_false, Bool.false_eq_true]; exact ⟨_, rfl, rfl, hm'⟩

section Trace

variable {t : Hist 6} {π : Equiv.Perm St12} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **A root opened by an accepted Merkle check in the trace, absorbed by a call no later than
`x`, was created before `x`.** -/
theorem created_of_merkle {commit : Array Digest} {dims : List (ℕ × ℕ)} {index : ℕ}
    {rows : Array (Array FE)} {path : Array Digest}
    (hacc : (merkleVerify commit dims index rows path).eval (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (merkleVerify commit dims index rows path).log (liftPerm12 π), logEntry12 e ∈ t)
    (hw : ∀ d ∈ dims, 0 < d.1) {x' x : St12} (hx' : AbsorbedIn π t (rootOf commit) x')
    (hle : firstIdx t x' ≤ firstIdx t x) :
    ∃ i, rootIdx (t.take (firstIdx t x)) (rootOf commit) = some i := by
  obtain ⟨hlen, hne, -, -, hwd, -, root', hroot', hr, hl⟩ := merkleVerify_true π hacc
  set G0 := (Verifier.Hash.mvRows dims rows ((dims.map (·.2)).foldl max 0)).map FE.toF with hG0d
  set ss := mvSteps dims rows path index ((dims.map (·.2)).foldl max 0)
    (log2 ((dims.map (·.2)).foldl max 0))
  have hR : rootOf commit = mroot π G0 ss := by
    unfold rootOf; rw [hroot', Option.getD_some]; exact hr
  have hin : ∀ y ∈ mcalls π G0 ss, y ∈ t.map inp := fun y hy =>
    mem_inputs_of_log hlog (by rw [hl]; exact hy)
  have hdne : dims ≠ [] := by rintro rfl; exact hne rfl
  have hG := widthAt_pos hdne hw
  have hG0 : G0 ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [hG0d, List.length_map, Verifier.Hash.length_mvRows hlen hwd] at this
    simp only [List.length_nil] at this
    exact (Nat.pos_iff_ne_zero.1 hG) this
  rw [hR] at hx' ⊢
  exact rootIdx_before ht hnc hin (mcalls_ne hG0 _) hx' hle

end Trace

/-- A root absorbed by a call `c` is absorbed by a call first occurring no later than `c.x`. -/
theorem Ctx.absorbs_before (X : Ctx) {A : List Fp} {c : Call X.π X.t A} {root : Blk 6}
    (habs : Absorbs X.π root c) :
    ∃ x', AbsorbedIn X.π X.t root x' ∧ firstIdx X.t x' ≤ firstIdx X.t c.x := by
  obtain ⟨x', ys, bs', hch, hdig, hpre⟩ := habs
  have hx'm : x' ∈ c.xs ++ [c.x] :=
    hpre.subset (List.mem_append_right _ (List.mem_singleton_self _))
  refine ⟨x', ⟨ys, bs', hch, fun y hy => c.inT y (hpre.subset hy), hdig⟩, ?_⟩
  rcases List.mem_append.1 hx'm with h | h
  · exact ((duplex_timing X.ht X.hnc c.chain c.inT).2.2.2.1 _ h).le
  · rw [List.mem_singleton.1 h]

/-- **An absorbed input root of shard `k` was created before the absorbing call.** -/
theorem root_created (X : Ctx) {k : ℕ} (hk : k < X.n) {a : ℕ} (ha : a < 4) {A : List Fp}
    {c : Call X.π X.t A} (habs : Absorbs X.π (rootOf ((X.OC k).getD a default).commit) c) :
    ∃ i, rootIdx (X.hist c.x) (rootOf ((X.OC k).getD a default).commit) = some i := by
  obtain ⟨x', hx', hle⟩ := X.absorbs_before habs
  have P := pcsVerify_spec (X.pcs_acc hk)
  obtain ⟨ro, folded, hoi, hoiW, -⟩ := P.query 0 (by decide)
  obtain ⟨hacc, hlog⟩ := (openInput_spec hoi hoiW).merkle a ha
  exact created_of_merkle X.ht X.hnc hacc (fun e he => X.pcsLog_inT hk e (hlog e he))
    (dims_pos (sh := X.sh k) (shapeSizes_of (X.shape hk)) (X.ch k).zeta a) hx' hle

/-- **An absorbed commit-phase root of shard `k` was created before the absorbing call.** -/
theorem friRoot_created (X : Ctx) {k : ℕ} (hk : k < X.n) {r : ℕ} (hr : r < X.nR k)
    {A : List Fp} {c : Call X.π X.t A}
    (habs : Absorbs X.π (rootOf ((X.pf k).commitPhaseCommits.getD r #[])) c) :
    ∃ i, rootIdx (X.hist c.x) (rootOf ((X.pf k).commitPhaseCommits.getD r #[])) = some i := by
  obtain ⟨x', hx', hle⟩ := X.absorbs_before habs
  have P := pcsVerify_spec (X.pcs_acc hk)
  obtain ⟨ro, folded, -, -, hvq, hvqW, -⟩ := P.query 0 (by decide)
  have hq0 : (X.pf k).queryProofs.getD 0 default ∈ (X.pf k).queryProofs := by
    have h0 : 0 < (X.pf k).queryProofs.size := by rw [P.num_queries]; decide
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0, Option.getD_some]
    exact Array.getElem_mem h0
  obtain ⟨la, hh, idx, row, path, hacc, hlog⟩ :=
    verifyQuery_merkle hvq hvqW r (by rw [P.rounds_size _ hq0]; exact hr)
  exact created_of_merkle X.ht X.hnc hacc (fun e he => X.pcsLog_inT hk e (hlog e he))
    (by intro d hd; simp only [List.mem_singleton] at hd; subst hd; positivity) hx' hle

theorem roots_before (X : Ctx) {k : ℕ} (hk : k < X.n) (D : ShardCalls X k) :
    RootsBefore X k D :=
  ⟨fun a ha h1 => root_created X hk ha (D.absIn a ha h1), root_created X hk (by norm_num) D.absQuot,
    fun r hr => friRoot_created X hk hr (D.absFri r hr)⟩

theorem shared_roots_before (X : Ctx) (S : SharedCall X) : SharedRootsBefore X S :=
  fun k hk a ha => root_created X hk (by omega) (S.abs k hk a ha)

end Verifier.V4.Ipm
