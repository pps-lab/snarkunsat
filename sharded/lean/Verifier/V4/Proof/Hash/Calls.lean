import Verifier.V4.Proof.Hash.Generic.Merkle
import Verifier.V4.Proof.Exec.Log
import Verifier.Proof.Hash.Calls

/-!
# The v4 hash programs at the field level

Against the plain permutation `liftPerm12 π` (the verifier's view of the oracle `π`,
`V4/Proof/Exec/Prog.lean`), the width-12 hash programs of `V4/Exec/Poseidon2.lean` and
`V4/Exec/Merkle.lean` compute the field-level functions of `Hash/Generic/Defs.lean` at rate
`w = 6`, and their logged calls are the field-level call lists:

* words and states: `toSt_set`, `toSt_absorb` (`absorb` overwrites the rate: `setRate`),
  `digestBlk` (a 6-element digest as a block), `digestBlk_lo`, `toSt_digests`;
* `hashList_eval`, `hashList_log`: `hashList` is `spongeF` with calls `sIns` (the
  `PaddingFreeSponge<_, 12, 6, 6>` partial-block rule: a trailing partial block overwrites
  only its cells, `chunks_eq`);
* `compress_eval`, `compress_log`: `compress` is `comp`, one call on `cat l r`;
* `merkleVerify_true`: if `merkleVerify` accepts, its shape checks hold and the root is
  `mroot` of the opened rows and the path (`Hash.mvRows`, `mvSteps`), with calls `mcalls`.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Hash

open OracleComp Verifier.HashW

/-! ## Words and states -/

theorem get_set (s : S12) {i j : ℕ} (hi : i < 12) (hj : j < 12) (v : FE) :
    (s.set j v).get i = if i = j then v else s.get i := by
  interval_cases j <;> interval_cases i <;> rfl

theorem toSt_set (s : S12) {j : ℕ} (hj : j < 12) (v : FE) :
    (s.set j v).toSt = Function.update s.toSt ⟨j, hj⟩ v.toF := by
  funext i
  simp only [S12.toSt, Function.update, get_set s i.isLt hj]
  by_cases h : i.val = j
  · have : i = ⟨j, hj⟩ := Fin.ext h
    subst this; simp
  · rw [ite_eq_right h, dite_eq_right (fun h' => h (by rw [h']))]

theorem chunks_eq (n : ℕ) (l : List FE) : chunks n l = chunk n l := by
  fun_induction chunk n l with
  | case1 l h => rw [chunks, dite_eq_left h]
  | case2 l h ih => rw [chunks, dite_eq_right h, ih]

example (π : Equiv.Perm St12) (x : St12) : Blk 6 := lo (π x)

theorem toSt_foldl_set (l : List FE) (k : ℕ) (s : S12) (hk : k + l.length ≤ 12) :
    ((l.zipIdx k).foldl (fun s (p : FE × ℕ) => s.set p.2 p.1) s).toSt =
      fun i => if k ≤ i.val ∧ i.val < k + l.length then (l.getD (i.val - k) FE.zero).toF
        else s.toSt i := by
  induction l generalizing k s with
  | nil => funext i; simp
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons] at hk ⊢
    rw [ih (k + 1) _ (by omega), toSt_set _ (by omega)]
    funext i
    by_cases h1 : k + 1 ≤ i.val ∧ i.val < k + 1 + l.length
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
      obtain ⟨m, hm⟩ : ∃ m, i.val - k = m + 1 := ⟨i.val - k - 1, by omega⟩
      rw [hm, show i.val - (k + 1) = m by omega]
      rfl
    · rw [ite_eq_right h1]
      by_cases h2 : i.val = k
      · have : i = ⟨k, by omega⟩ := Fin.ext h2
        rw [this, ite_eq_left (by simp), Function.update_self]
        simp
      · rw [Function.update_of_ne (fun h => h2 (by rw [h])), ite_eq_right (by omega)]

theorem toSt_absorb (s : S12) {blk : List FE} (hb : blk.length ≤ 12) :
    (absorb s blk).toSt = setRate s.toSt (blk.map FE.toF) := by
  have := toSt_foldl_set blk 0 s (by omega)
  unfold absorb
  convert this using 2 with i
  · simp only [setRate, List.length_map, Nat.zero_le, true_and, zero_add, Nat.sub_zero]
    split_ifs with h
    · simp [List.getD_eq_getElem?_getD, h]
    · rfl

/-- The words of a digest, as a block of field elements. -/
def digestBlk (d : Digest) : Blk 6 :=
  ![d.d0.toF, d.d1.toF, d.d2.toF, d.d3.toF, d.d4.toF, d.d5.toF]

theorem toSt_zero : S12.zero.toSt = 0 := by
  funext i; fin_cases i <;> simp [S12.toSt, S12.zero, S12.get, FE.toF_zero]

theorem digestBlk_lo (s : S12) : digestBlk s.digest = lo s.toSt := by
  funext i; fin_cases i <;> rfl

theorem toSt_digests (l r : Digest) :
    S12.toSt ⟨l.d0, l.d1, l.d2, l.d3, l.d4, l.d5, r.d0, r.d1, r.d2, r.d3, r.d4, r.d5⟩ =
      cat (digestBlk l) (digestBlk r) := by
  funext i; fin_cases i <;> rfl

theorem digestBlk_eq_of_beq {a b : Digest} (h : Digest.beq a b = true) :
    digestBlk a = digestBlk b := by
  simp only [Digest.beq, Bool.and_eq_true, FE.beq_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  funext i; fin_cases i <;> simp [digestBlk, h1, h2, h3, h4, h5, h6]

/-! ## The leaf hash and the compression -/

section Perm

variable (π : Equiv.Perm St12)

theorem foldlM_absorb_eval (s : S12) (bs : List (List FE)) (hbs : ∀ b ∈ bs, b.length ≤ 6) :
    ((bs.foldlM (fun s blk => Prog.perm (absorb s blk)) s).eval (liftPerm12 π)).toSt =
      spongeRun π s.toSt (bs.map (List.map FE.toF)) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldlM_cons, Prog.eval_bind, Prog.eval_perm, ih _ fun b' hb' => hbs b' (by simp [hb']),
      toSt_liftPerm12, toSt_absorb _ (by have := hbs b (by simp); omega)]
    rfl

theorem foldlM_absorb_log (s : S12) (bs : List (List FE)) (hbs : ∀ b ∈ bs, b.length ≤ 6) :
    ((bs.foldlM (fun s blk => Prog.perm (absorb s blk)) s).log (liftPerm12 π)).map (·.1.toSt) =
      spongeIns π s.toSt (bs.map (List.map FE.toF)) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldlM_cons, Prog.log_bind, Prog.log_perm, Prog.eval_perm, List.singleton_append,
      List.map_cons, ih _ fun b' hb' => hbs b' (by simp [hb']), toSt_liftPerm12,
      toSt_absorb _ (by have := hbs b (by simp); omega)]
    rfl

theorem chunks_map (xs : List FE) :
    (chunks 6 xs).map (List.map FE.toF) = chunk 6 (xs.map FE.toF) := by
  rw [chunks_eq, chunk_map]

theorem chunks_le (xs : List FE) : ∀ b ∈ chunks 6 xs, b.length ≤ 6 := by
  rw [chunks_eq]; exact (chunked_chunk xs).1

theorem hashList_eval (xs : List FE) :
    digestBlk ((hashList xs).eval (liftPerm12 π)) = spongeF π (xs.map FE.toF) := by
  simp only [hashList, Prog.eval_bind, Prog.eval_pure]
  rw [digestBlk_lo, foldlM_absorb_eval π _ _ (chunks_le xs), toSt_zero, chunks_map]
  rfl

theorem hashList_log (xs : List FE) :
    ((hashList xs).log (liftPerm12 π)).map (·.1.toSt) = sIns π (xs.map FE.toF) := by
  simp only [hashList, Prog.log_bind, Prog.log_pure, List.append_nil]
  rw [foldlM_absorb_log π _ _ (chunks_le xs), toSt_zero, chunks_map]

theorem compress_eval (l r : Digest) :
    digestBlk ((compress l r).eval (liftPerm12 π)) = comp π (digestBlk l) (digestBlk r) := by
  simp only [compress, Prog.eval_bind, Prog.eval_perm, Prog.eval_pure]
  rw [digestBlk_lo, toSt_liftPerm12, toSt_digests]
  rfl

theorem compress_log (l r : Digest) :
    ((compress l r).log (liftPerm12 π)).map (·.1.toSt) = [cat (digestBlk l) (digestBlk r)] := by
  simp only [compress, Prog.log_bind, Prog.log_perm, Prog.log_pure, List.append_nil,
    List.map_cons, List.map_nil]
  rw [toSt_digests]

end Perm

/-! ## `merkleVerify` -/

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

theorem eval_ite_false {f : S12 → S12} {c : Prop} [Decidable c] {P : Prog Bool}
    (h : Prog.eval f (if c then Pure.pure false else P) = true) : ¬ c ∧ Prog.eval f P = true := by
  split_ifs at h with hc
  · exact absurd h (by simp)
  · exact ⟨hc, h⟩

open Verifier.Hash (range_legacy)

/-- One level of `merkleVerify`'s loop, on `(digest, index, height)`. -/
def mvStep (dims : List (ℕ × ℕ)) (rows : Array (Array FE)) (path : Array Digest) (k : ℕ)
    (st : Digest × ℕ × ℕ) : Prog (Digest × ℕ × ℕ) := do
  let d ← if st.2.1 % 2 == 0 then compress st.1 (path.getD k default)
    else compress (path.getD k default) st.1
  if (dims.map (·.2)).contains (st.2.2 / 2) then do
    let g ← hashList (Hash.mvRows dims rows (st.2.2 / 2))
    let d2 ← compress d g
    pure (d2, st.2.1 / 2, st.2.2 / 2)
  else pure (d, st.2.1 / 2, st.2.2 / 2)

/-- The levels `n − 1, …, 0` of the path `merkleVerify` checks, top-down. -/
def mvSteps (dims : List (ℕ × ℕ)) (rows : Array (Array FE)) (path : Array Digest)
    (index maxH : ℕ) : ℕ → List (MStep 6)
  | 0 => []
  | n + 1 => (index / 2 ^ n % 2 == 1, digestBlk (path.getD n default),
      if (dims.map (·.2)).contains (maxH / 2 ^ (n + 1)) then
        some ((Hash.mvRows dims rows (maxH / 2 ^ (n + 1))).map FE.toF) else none) ::
      mvSteps dims rows path index maxH n

/-- `merkleVerify` after its shape checks: the leaf hash, the loop, the comparison. -/
theorem merkleVerify_eq {commit : Array Digest} {dims : List (ℕ × ℕ)} {index : ℕ}
    {rows : Array (Array FE)} {path : Array Digest}
    (h1 : ¬ (dims.length != rows.size) = true)
    (h2 : ¬ ((dims.map (·.2)).isEmpty || !(dims.map (·.2)).all isPow2) = true)
    (h3 : ¬ (path.size != log2 ((dims.map (·.2)).foldl max 0)) = true)
    (h4 : ¬ (!(dims.zip rows.toList).all fun x => match x with | (d, r) => d.1 == r.size) = true)
    (h5 : ¬ index ≥ (dims.map (·.2)).foldl max 0) :
    merkleVerify commit dims index rows path =
      (hashList (Hash.mvRows dims rows ((dims.map (·.2)).foldl max 0)) >>= fun d0 =>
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
      split <;> simp only [bind_assoc] <;> congr 1 <;> funext d' <;> split <;> simp [Hash.mvRows])]
  rfl

section Perm

variable (π : Equiv.Perm St12)

/-- The loop's invariant: after `n` levels, the digest is the root of the bottom `n` levels
of the path, the index and the height are halved `n` times, and the calls so far are the
path's. -/
theorem mv_fold (dims : List (ℕ × ℕ)) (rows : Array (Array FE)) (path : Array Digest)
    (index maxH : ℕ) (n : ℕ) :
    let P := hashList (Hash.mvRows dims rows maxH) >>= fun d0 =>
      (List.range n).foldlM (fun b k => mvStep dims rows path k b) (d0, index, maxH)
    digestBlk (P.eval (liftPerm12 π)).1 =
        mroot π ((Hash.mvRows dims rows maxH).map FE.toF) (mvSteps dims rows path index maxH n) ∧
      (P.eval (liftPerm12 π)).2.1 = index / 2 ^ n ∧ (P.eval (liftPerm12 π)).2.2 = maxH / 2 ^ n ∧
      (P.log (liftPerm12 π)).map (·.1.toSt) =
        mcalls π ((Hash.mvRows dims rows maxH).map FE.toF) (mvSteps dims rows path index maxH n) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, Prog.eval_bind, Prog.eval_pure, Prog.log_bind,
      Prog.log_pure, List.append_nil, mvSteps, mroot, mcalls, pow_zero, Nat.div_one]
    exact ⟨hashList_eval π _, trivial, trivial, hashList_log π _⟩
  | succ n ih =>
    simp only at ih ⊢
    obtain ⟨hd, hi, hh, hl⟩ := ih
    have hP : (hashList (Hash.mvRows dims rows maxH) >>= fun d0 =>
        (List.range (n + 1)).foldlM (fun b k => mvStep dims rows path k b) (d0, index, maxH)) =
        (hashList (Hash.mvRows dims rows maxH) >>= fun d0 =>
          (List.range n).foldlM (fun b k => mvStep dims rows path k b) (d0, index, maxH)) >>=
          fun st => mvStep dims rows path n st := by
      rw [bind_assoc]; congr 1; funext d0
      rw [List.range_succ, List.foldlM_append]
      simp
    rw [hP]
    set P := (hashList (Hash.mvRows dims rows maxH) >>= fun d0 =>
      (List.range n).foldlM (fun b k => mvStep dims rows path k b) (d0, index, maxH))
    set st := P.eval (liftPerm12 π) with hst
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
    have hlog1 : ∀ l r : Digest, ((compress l r).log (liftPerm12 π)).map (·.1.toSt) =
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
    (hacc : (merkleVerify commit dims index rows path).eval (liftPerm12 π) = true) :
    dims.length = rows.size ∧ dims.map (·.2) ≠ [] ∧ (∀ h ∈ dims.map (·.2), isPow2 h = true) ∧
      path.size = log2 ((dims.map (·.2)).foldl max 0) ∧
      (∀ p ∈ dims.zip rows.toList, p.1.1 = p.2.size) ∧ index < (dims.map (·.2)).foldl max 0 ∧
      ∃ root, commit[0]? = some root ∧
        digestBlk root = mroot π ((Hash.mvRows dims rows ((dims.map (·.2)).foldl max 0)).map FE.toF)
          (mvSteps dims rows path index ((dims.map (·.2)).foldl max 0)
            (log2 ((dims.map (·.2)).foldl max 0))) ∧
        ((merkleVerify commit dims index rows path).log (liftPerm12 π)).map (·.1.toSt) =
          mcalls π ((Hash.mvRows dims rows ((dims.map (·.2)).foldl max 0)).map FE.toF)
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

end Verifier.V4.Hash
