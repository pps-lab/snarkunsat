import Verifier.Proof.Hash.Merkle

/-!
# The verifier's hash programs at the field level

Against the plain permutation `liftPerm π` (the verifier's view of the oracle `π`,
`Proof/Exec/Oracle.lean`), the hash programs compute the field-level functions of
`Hash/Defs.lean`, and their logged calls are the field-level call lists:

* `hashList_eval`, `hashList_log`: `hashList` is `spongeF` with calls `spongeIns`;
* `compress_eval`, `compress_log`: `compress` is `comp`, one call on `cat l r`;
* `merkleVerify_true`: if `merkleVerify` accepts, its shape checks hold and the root is
  `mroot` of the opened rows and the path (`mvRows`, `mvSteps`), with calls `mcalls`.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.Hash

open OracleComp

/-! ## Words and states -/

theorem toSt_zero : S8.zero.toSt = 0 := by
  funext i; fin_cases i <;> simp [S8.toSt, S8.zero, S8.get, FE.toF_zero]

theorem toSt_upd1 (s : S8) (a : FE) : ({ s with x0 := a } : S8).toSt = setRate s.toSt [a.toF] := by
  funext i; fin_cases i <;> simp [S8.toSt, S8.get, setRate]

theorem toSt_upd2 (s : S8) (a b : FE) :
    ({ s with x0 := a, x1 := b } : S8).toSt = setRate s.toSt [a.toF, b.toF] := by
  funext i; fin_cases i <;> simp [S8.toSt, S8.get, setRate]

theorem toSt_upd3 (s : S8) (a b c : FE) :
    ({ s with x0 := a, x1 := b, x2 := c } : S8).toSt = setRate s.toSt [a.toF, b.toF, c.toF] := by
  funext i; fin_cases i <;> simp [S8.toSt, S8.get, setRate]

theorem toSt_upd4 (s : S8) (a b c d : FE) :
    ({ s with x0 := a, x1 := b, x2 := c, x3 := d } : S8).toSt =
      setRate s.toSt [a.toF, b.toF, c.toF, d.toF] := by
  funext i; fin_cases i <;> simp [S8.toSt, S8.get, setRate]

theorem digestBlk_lo (s : S8) : digestBlk (s.x0, s.x1, s.x2, s.x3) = lo s.toSt := by
  funext i; fin_cases i <;> rfl

theorem toSt_digests (l r : Digest) :
    S8.toSt ⟨l.1, l.2.1, l.2.2.1, l.2.2.2, r.1, r.2.1, r.2.2.1, r.2.2.2⟩ =
      cat (digestBlk l) (digestBlk r) := by
  funext i; fin_cases i <;> rfl

theorem digestBlk_eq_of_beq {a b : Digest} (h : Digest.beq a b = true) :
    digestBlk a = digestBlk b := by
  simp only [Digest.beq, Bool.and_eq_true, FE.beq_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  funext i; fin_cases i <;> simp [digestBlk, h1, h2, h3, h4]

/-! ## The leaf hash and the compression -/

section Perm

variable (π : Equiv.Perm St)

theorem go_eval (s : S8) (xs : List FE) :
    ((hashList.go s xs).eval (liftPerm π)).toSt = spongeRun π s.toSt (xs.map FE.toF) := by
  induction s, xs using hashList.go.induct with
  | case1 s => rfl
  | case2 s a => simp [hashList.go, spongeRun, toSt_upd1]
  | case3 s a b => simp [hashList.go, spongeRun, toSt_upd2]
  | case4 s a b c => simp [hashList.go, spongeRun, toSt_upd3]
  | case5 s a b c d rest ih =>
    simp only [hashList.go, Prog.eval_bind, Prog.eval_perm, List.map_cons, spongeRun]
    rw [ih, toSt_liftPerm, toSt_upd4]

theorem go_log (s : S8) (xs : List FE) :
    ((hashList.go s xs).log (liftPerm π)).map (·.1.toSt) = spongeIns π s.toSt (xs.map FE.toF) := by
  induction s, xs using hashList.go.induct with
  | case1 s => rfl
  | case2 s a => simp [hashList.go, spongeIns, toSt_upd1]
  | case3 s a b => simp [hashList.go, spongeIns, toSt_upd2]
  | case4 s a b c => simp [hashList.go, spongeIns, toSt_upd3]
  | case5 s a b c d rest ih =>
    simp only [hashList.go, Prog.log_bind, Prog.log_perm, Prog.eval_perm, List.map_cons,
      spongeIns, List.singleton_append, List.map_cons]
    rw [ih, toSt_liftPerm, toSt_upd4]

theorem hashList_eval (xs : List FE) :
    digestBlk ((hashList xs).eval (liftPerm π)) = spongeF π (xs.map FE.toF) := by
  simp only [hashList, Prog.eval_bind, Prog.eval_pure]
  rw [digestBlk_lo, go_eval, toSt_zero]
  rfl

theorem hashList_log (xs : List FE) :
    ((hashList xs).log (liftPerm π)).map (·.1.toSt) = spongeIns π 0 (xs.map FE.toF) := by
  simp only [hashList, Prog.log_bind, Prog.log_pure, List.append_nil]
  rw [go_log, toSt_zero]

theorem compress_eval (l r : Digest) :
    digestBlk ((compress l r).eval (liftPerm π)) = comp π (digestBlk l) (digestBlk r) := by
  simp only [compress, Prog.eval_bind, Prog.eval_perm, Prog.eval_pure]
  rw [digestBlk_lo, toSt_liftPerm, toSt_digests]
  rfl

theorem compress_log (l r : Digest) :
    ((compress l r).log (liftPerm π)).map (·.1.toSt) = [cat (digestBlk l) (digestBlk r)] := by
  simp only [compress, Prog.log_bind, Prog.log_perm, Prog.log_pure, List.append_nil,
    List.map_cons, List.map_nil]
  rw [toSt_digests]

end Perm

/-! ## `merkleVerify` -/

/-- The rows of the opened matrices of height `h`, concatenated in the verifier's order. -/
def mvRows (dims : List (ℕ × ℕ)) (rows : Array (Array FE)) (h : ℕ) : List FE :=
  ((tallestFirst (dims.map (·.2))).filter (·.2 == h)).flatMap fun ih => (rows.getD ih.1 #[]).toList

/-- One level of `merkleVerify`'s loop, on `(digest, index, height)`. -/
def mvStep (dims : List (ℕ × ℕ)) (rows : Array (Array FE)) (path : Array Digest) (k : ℕ)
    (st : Digest × ℕ × ℕ) : Prog (Digest × ℕ × ℕ) := do
  let d ← if st.2.1 % 2 == 0 then compress st.1 (path.getD k default)
    else compress (path.getD k default) st.1
  if (dims.map (·.2)).contains (st.2.2 / 2) then do
    let g ← hashList (mvRows dims rows (st.2.2 / 2))
    let d2 ← compress d g
    pure (d2, st.2.1 / 2, st.2.2 / 2)
  else pure (d, st.2.1 / 2, st.2.2 / 2)

/-- The levels `n − 1, …, 0` of the path `merkleVerify` checks, top-down. -/
def mvSteps (dims : List (ℕ × ℕ)) (rows : Array (Array FE)) (path : Array Digest)
    (index maxH : ℕ) : ℕ → List MStep
  | 0 => []
  | n + 1 => (index / 2 ^ n % 2 == 1, digestBlk (path.getD n default),
      if (dims.map (·.2)).contains (maxH / 2 ^ (n + 1)) then
        some ((mvRows dims rows (maxH / 2 ^ (n + 1))).map FE.toF) else none) ::
      mvSteps dims rows path index maxH n

theorem forIn_yield {β : Type} (l : List ℕ) (init : β) (f : ℕ → β → Prog (ForInStep β))
    (g : ℕ → β → Prog β) (hfg : ∀ k b, f k b = g k b >>= fun b' => pure (ForInStep.yield b')) :
    forIn l init f = l.foldlM (fun b k => g k b) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.foldlM_cons, hfg, bind_assoc]
    congr 1; funext b'
    simp only [pure_bind]
    exact ih b'

theorem eval_ite_false {f : S8 → S8} {c : Prop} [Decidable c] {P : Prog Bool}
    (h : Prog.eval f (if c then Pure.pure false else P) = true) : ¬ c ∧ Prog.eval f P = true := by
  split_ifs at h with hc
  · exact absurd h (by simp)
  · exact ⟨hc, h⟩

theorem range_legacy (n : ℕ) : List.range' [:n].start [:n].size [:n].step = List.range n := by
  simp [Std.Legacy.Range.size, List.range_eq_range']

/-- `merkleVerify` after its shape checks: the leaf hash, the loop, the comparison. -/
theorem merkleVerify_eq {commit : Array Digest} {dims : List (ℕ × ℕ)} {index : ℕ}
    {rows : Array (Array FE)} {path : Array Digest}
    (h1 : ¬ (dims.length != rows.size) = true)
    (h2 : ¬ ((dims.map (·.2)).isEmpty || !(dims.map (·.2)).all isPow2) = true)
    (h3 : ¬ (path.size != log2 ((dims.map (·.2)).foldl max 0)) = true)
    (h4 : ¬ (!(dims.zip rows.toList).all fun x => match x with | (d, r) => d.1 == r.size) = true)
    (h5 : ¬ index ≥ (dims.map (·.2)).foldl max 0) :
    merkleVerify commit dims index rows path =
      (hashList (mvRows dims rows ((dims.map (·.2)).foldl max 0)) >>= fun d0 =>
        (List.range (log2 ((dims.map (·.2)).foldl max 0))).foldlM
          (fun b k => mvStep dims rows path k b) (d0, index, (dims.map (·.2)).foldl max 0)) >>=
        fun st => match commit[0]? with
          | some root => pure (root.beq st.1)
          | none => pure false := by
  unfold merkleVerify
  dsimp only
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, bind_assoc]
  congr 1; funext d0
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_legacy, forIn_yield _ _ _
    (mvStep dims rows path) (by
      intro k b
      rcases b with ⟨d, i, h⟩
      simp only [mvStep]
      split <;> simp only [bind_assoc] <;> congr 1 <;> funext d' <;> split <;> simp [mvRows])]
  rfl

section Perm

variable (π : Equiv.Perm St)

/-- The loop's invariant: after `n` levels, the digest is the root of the bottom `n` levels
of the path, the index and the height are halved `n` times, and the calls so far are the
path's. -/
theorem mv_fold (dims : List (ℕ × ℕ)) (rows : Array (Array FE)) (path : Array Digest)
    (index maxH : ℕ) (n : ℕ) :
    let P := hashList (mvRows dims rows maxH) >>= fun d0 =>
      (List.range n).foldlM (fun b k => mvStep dims rows path k b) (d0, index, maxH)
    digestBlk (P.eval (liftPerm π)).1 =
        mroot π ((mvRows dims rows maxH).map FE.toF) (mvSteps dims rows path index maxH n) ∧
      (P.eval (liftPerm π)).2.1 = index / 2 ^ n ∧ (P.eval (liftPerm π)).2.2 = maxH / 2 ^ n ∧
      (P.log (liftPerm π)).map (·.1.toSt) =
        mcalls π ((mvRows dims rows maxH).map FE.toF) (mvSteps dims rows path index maxH n) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, Prog.eval_bind, Prog.eval_pure, Prog.log_bind,
      Prog.log_pure, List.append_nil, mvSteps, mroot, mcalls, pow_zero, Nat.div_one]
    exact ⟨hashList_eval π _, trivial, trivial, hashList_log π _⟩
  | succ n ih =>
    simp only at ih ⊢
    obtain ⟨hd, hi, hh, hl⟩ := ih
    have hP : (hashList (mvRows dims rows maxH) >>= fun d0 =>
        (List.range (n + 1)).foldlM (fun b k => mvStep dims rows path k b) (d0, index, maxH)) =
        (hashList (mvRows dims rows maxH) >>= fun d0 =>
          (List.range n).foldlM (fun b k => mvStep dims rows path k b) (d0, index, maxH)) >>=
          fun st => mvStep dims rows path n st := by
      rw [bind_assoc]; congr 1; funext d0
      rw [List.range_succ, List.foldlM_append]
      simp
    rw [hP]
    set P := (hashList (mvRows dims rows maxH) >>= fun d0 =>
      (List.range n).foldlM (fun b k => mvStep dims rows path k b) (d0, index, maxH))
    set st := P.eval (liftPerm π) with hst
    rcases st with ⟨d, i, h⟩
    simp only at hd hi hh
    subst hi hh
    simp only [Prog.eval_bind, Prog.log_bind, ← hst, List.map_append, hl]
    simp only [mvSteps]
    rw [mroot_cons, mcalls_cons, ← hd]
    have hdiv : maxH / 2 ^ n / 2 = maxH / 2 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hdivi : index / 2 ^ n / 2 = index / 2 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    simp only [mvStep, hdiv, hdivi]
    have hlog1 : ∀ l r : Digest, ((compress l r).log (liftPerm π)).map (·.1.toSt) =
        [cat (digestBlk l) (digestBlk r)] := compress_log π
    split_ifs with hp1 hc1 hp2 hc2 hp3 hc3 <;>
      simp only [beq_iff_eq] at * <;>
      first
        | omega
        | (simp only [Prog.eval_bind, Prog.eval_pure, Prog.log_bind, Prog.log_pure,
            List.append_nil, List.map_append, hlog1, hashList_log,
            List.cons_append, List.nil_append]
           refine ⟨?_, trivial, trivial, ?_⟩ <;>
           simp only [compress_eval, hashList_eval, comp])
/-- **An accepting `merkleVerify`, at the field level**: its shape checks hold, the root is
`mroot` of the opened rows and the path, and its calls are the path's (`mcalls`). -/
theorem merkleVerify_true {commit : Array Digest} {dims : List (ℕ × ℕ)} {index : ℕ}
    {rows : Array (Array FE)} {path : Array Digest}
    (hacc : (merkleVerify commit dims index rows path).eval (liftPerm π) = true) :
    dims.length = rows.size ∧ dims.map (·.2) ≠ [] ∧ (∀ h ∈ dims.map (·.2), isPow2 h = true) ∧
      path.size = log2 ((dims.map (·.2)).foldl max 0) ∧
      (∀ p ∈ dims.zip rows.toList, p.1.1 = p.2.size) ∧ index < (dims.map (·.2)).foldl max 0 ∧
      ∃ root, commit[0]? = some root ∧
        digestBlk root = mroot π ((mvRows dims rows ((dims.map (·.2)).foldl max 0)).map FE.toF)
          (mvSteps dims rows path index ((dims.map (·.2)).foldl max 0)
            (log2 ((dims.map (·.2)).foldl max 0))) ∧
        ((merkleVerify commit dims index rows path).log (liftPerm π)).map (·.1.toSt) =
          mcalls π ((mvRows dims rows ((dims.map (·.2)).foldl max 0)).map FE.toF)
            (mvSteps dims rows path index ((dims.map (·.2)).foldl max 0)
              (log2 ((dims.map (·.2)).foldl max 0))) := by
  have hacc' := hacc
  unfold merkleVerify at hacc'
  dsimp only at hacc'
  obtain ⟨h1, hacc'⟩ := eval_ite_false hacc'
  obtain ⟨h2, hacc'⟩ := eval_ite_false hacc'
  obtain ⟨h3, hacc'⟩ := eval_ite_false hacc'
  obtain ⟨h4, hacc'⟩ := eval_ite_false hacc'
  obtain ⟨h5, -⟩ := eval_ite_false hacc'
  rw [merkleVerify_eq h1 h2 h3 h4 h5] at hacc ⊢
  obtain ⟨hd, -, -, hl⟩ := mv_fold π dims rows path index ((dims.map (·.2)).foldl max 0)
    (log2 ((dims.map (·.2)).foldl max 0))
  simp only [bne_iff_ne, ne_eq, Decidable.not_not, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_false, not_or, not_exists, not_and,
    List.isEmpty_iff, beq_iff_eq, ge_iff_le, not_le] at h1 h2 h3 h4 h5
  refine ⟨h1, h2.1, h2.2, h3, fun p hp => ?_, h5, ?_⟩
  · have := h4 p hp
    rcases p with ⟨d, r⟩
    simpa using this
  rw [Prog.eval_bind] at hacc
  cases hc : commit[0]? with
  | none => rw [hc] at hacc; simp at hacc
  | some root =>
    rw [hc] at hacc
    simp only [Prog.eval_pure] at hacc
    refine ⟨root, rfl, (digestBlk_eq_of_beq hacc).trans hd, ?_⟩
    rw [Prog.log_bind]
    simp only [Prog.log_pure, List.append_nil]
    exact hl

end Perm

end Verifier.Hash
