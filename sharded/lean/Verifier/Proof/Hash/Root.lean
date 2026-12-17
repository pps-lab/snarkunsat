import Verifier.Proof.Hash.Geom

/-!
# The verifier-computed root (`merkleRoot`)

* `mrNode`: the honest tree at the field level (level `l` from the leaves, index `i`), with
  the calls computing each node from its children (`mrCalls`);
* `merkleRoot_eval`, `merkleRoot_calls`: `merkleRoot` computes the top node, and makes all
  these calls;
* `mrSteps`, `mroot_mrSteps`: the path from leaf `index` to the root, with the honest
  siblings, computes the root (`mroot`), and its calls are calls of the tree.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.Hash

open OracleComp

/-! ## The honest tree -/

section Tree

variable (π : Equiv.Perm St) (mats : List (Array (Array FE)))

/-- The tallest height. -/
def mrMax : ℕ := (mats.map (·.size)).foldl max 0

/-- The rows at row index `r` of the matrices of height `h`, in the verifier's order
(`merkleRoot`'s `rowsAt`). -/
def mrRows (h r : ℕ) : List FE :=
  ((tallestFirst (mats.map (·.size))).filter (·.2 == h)).flatMap
    fun ih => ((mats.getD ih.1 #[]).getD r #[]).toList

/-- The node `i` at level `l` above the leaves. -/
def mrNode : ℕ → ℕ → Blk
  | 0, r => spongeF π ((mrRows mats (mrMax mats) r).map FE.toF)
  | l + 1, i =>
    let c := comp π (mrNode l (2 * i)) (mrNode l (2 * i + 1))
    if (mats.map (·.size)).contains (mrMax mats / 2 ^ (l + 1)) then
      comp π c (spongeF π ((mrRows mats (mrMax mats / 2 ^ (l + 1)) i).map FE.toF))
    else c

/-- The calls computing node `i` at level `l` from its children. -/
def mrCalls : ℕ → ℕ → List St
  | 0, r => spongeIns π 0 ((mrRows mats (mrMax mats) r).map FE.toF)
  | l + 1, i =>
    let x := cat (mrNode π mats l (2 * i)) (mrNode π mats l (2 * i + 1))
    x :: if (mats.map (·.size)).contains (mrMax mats / 2 ^ (l + 1)) then
      spongeIns π 0 ((mrRows mats (mrMax mats / 2 ^ (l + 1)) i).map FE.toF) ++
        [cat (lo (π x)) (spongeF π ((mrRows mats (mrMax mats / 2 ^ (l + 1)) i).map FE.toF))]
    else []

/-- The path from leaf `index`, the `n` lowest levels, top-down, with the honest siblings. -/
def mrSteps (index : ℕ) : ℕ → List MStep
  | 0 => []
  | n + 1 =>
    (index / 2 ^ n % 2 == 1,
     mrNode π mats n (if index / 2 ^ n % 2 = 0 then index / 2 ^ n + 1 else index / 2 ^ n - 1),
     if (mats.map (·.size)).contains (mrMax mats / 2 ^ (n + 1)) then
       some ((mrRows mats (mrMax mats / 2 ^ (n + 1)) (index / 2 ^ (n + 1))).map FE.toF)
     else none) :: mrSteps index n

theorem div_pow_succ (a n : ℕ) : a / 2 ^ n / 2 = a / 2 ^ (n + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

/-- **The path computes the honest node** above it. -/
theorem mroot_mrSteps (index n : ℕ) :
    mroot π ((mrRows mats (mrMax mats) index).map FE.toF) (mrSteps π mats index n) =
      mrNode π mats n (index / 2 ^ n) := by
  induction n with
  | zero => simp [mrSteps, mroot, mrNode]
  | succ n ih =>
    rw [mrSteps, mroot_cons, ih, mrNode]
    set j := index / 2 ^ n with hj
    have hj' : index / 2 ^ (n + 1) = j / 2 := by rw [hj, div_pow_succ]
    rw [hj']
    have hx : (if (j % 2 == 1) = true then cat (mrNode π mats n (if j % 2 = 0 then j + 1 else j - 1))
        (mrNode π mats n j) else cat (mrNode π mats n j)
          (mrNode π mats n (if j % 2 = 0 then j + 1 else j - 1))) =
        cat (mrNode π mats n (2 * (j / 2))) (mrNode π mats n (2 * (j / 2) + 1)) := by
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · simp only [h, beq_iff_eq, zero_ne_one, ite_false, ite_true]
        congr 2 <;> omega
      · simp only [h, beq_self_eq_true, ite_true, one_ne_zero, ite_false]
        congr 2 <;> omega
    rw [hx]
    by_cases hc : (mats.map (·.size)).contains (mrMax mats / 2 ^ (n + 1)) = true
    · simp only [hc, ite_true]; rfl
    · simp only [hc, Bool.false_eq_true, ite_false]; rfl

/-- The calls of the path are calls of the tree. -/
theorem mcalls_mrSteps (index n : ℕ) :
    ∀ y ∈ mcalls π ((mrRows mats (mrMax mats) index).map FE.toF) (mrSteps π mats index n),
      ∃ l ≤ n, y ∈ mrCalls π mats l (index / 2 ^ l) := by
  induction n with
  | zero => intro y hy; exact ⟨0, le_rfl, by simpa [mrSteps, mcalls, mrCalls] using hy⟩
  | succ n ih =>
    intro y hy
    rw [mrSteps, mcalls_cons] at hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨l, hl, h⟩ := ih y hy
      exact ⟨l, by omega, h⟩
    refine ⟨n + 1, le_rfl, ?_⟩
    rw [mroot_mrSteps] at hy
    set j := index / 2 ^ n with hj
    have hj' : index / 2 ^ (n + 1) = j / 2 := by rw [hj, div_pow_succ]
    rw [hj', mrCalls]
    have hx : (if (j % 2 == 1) = true then cat (mrNode π mats n (if j % 2 = 0 then j + 1 else j - 1))
        (mrNode π mats n j) else cat (mrNode π mats n j)
          (mrNode π mats n (if j % 2 = 0 then j + 1 else j - 1))) =
        cat (mrNode π mats n (2 * (j / 2))) (mrNode π mats n (2 * (j / 2) + 1)) := by
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · simp only [h, beq_iff_eq, zero_ne_one, ite_false, ite_true]
        congr 2 <;> omega
      · simp only [h, beq_self_eq_true, ite_true, one_ne_zero, ite_false]
        congr 2 <;> omega
    rw [hx] at hy
    by_cases hc : (mats.map (·.size)).contains (mrMax mats / 2 ^ (n + 1)) = true
    · simp only [hc, ite_true] at hy ⊢; simpa [hj'] using hy
    · simp only [hc, Bool.false_eq_true, ite_false] at hy ⊢; simpa [hj'] using hy

end Tree

/-! ## The program -/

theorem list_mapM_eval {α β : Type} (f : S8 → S8) (g : α → Prog β) (l : List α) :
    (l.mapM g).eval f = l.map fun a => (g a).eval f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]; rfl

theorem list_mapM_log {α β : Type} (f : S8 → S8) (g : α → Prog β) (l : List α) :
    (l.mapM g).log f = l.flatMap fun a => (g a).log f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    simp only [Prog.log_bind, Prog.log_pure, List.append_nil, ih, List.flatMap_cons]

theorem range_mapM_eval {β : Type} (f : S8 → S8) (g : ℕ → Prog β) (n : ℕ) :
    ((Array.range n).mapM g).eval f = ((List.range n).map fun a => (g a).eval f).toArray := by
  rw [Array.mapM_eq_mapM_toList, Array.toList_range, map_eq_pure_bind, Prog.eval_bind,
    list_mapM_eval]
  rfl

theorem range_mapM_log {β : Type} (f : S8 → S8) (g : ℕ → Prog β) (n : ℕ) :
    ((Array.range n).mapM g).log f = (List.range n).flatMap fun a => (g a).log f := by
  rw [Array.mapM_eq_mapM_toList, Array.toList_range, map_eq_pure_bind, Prog.log_bind,
    list_mapM_log]
  simp

theorem getD_range_map {β : Type} [Inhabited β] (g : ℕ → β) {n i : ℕ} (hi : i < n) :
    ((List.range n).map g).toArray.getD i default = g i := by
  rw [Array.getD_eq_getD_getElem?]
  simp [hi]

/-- One layer of `merkleRoot`'s loop, on `(layer, height)`. -/
def mrStep (mats : List (Array (Array FE))) (st : Array Digest × ℕ) :
    Prog (Array Digest × ℕ) := do
  let layer ← (Array.range (st.2 / 2)).mapM fun i => do
    let d ← compress (st.1.getD (2 * i) default) (st.1.getD (2 * i + 1) default)
    if (mats.map (·.size)).contains (st.2 / 2) = true then do
      let g ← hashList (mrRows mats (st.2 / 2) i)
      compress d g
    else pure d
  pure (layer, st.2 / 2)

/-- The leaves of `merkleRoot`. -/
def mrLeaves (mats : List (Array (Array FE))) : Prog (Array Digest) :=
  (Array.range (mrMax mats)).mapM fun r => hashList (mrRows mats (mrMax mats) r)

theorem merkleRoot_eq (mats : List (Array (Array FE))) :
    merkleRoot mats = (mrLeaves mats >>= fun l0 =>
      (List.range (log2 (mrMax mats))).foldlM (fun b _ => mrStep mats b) (l0, mrMax mats)) >>=
        fun st => pure (st.1.getD 0 default) := by
  unfold merkleRoot
  dsimp only
  rw [bind_assoc]
  congr 1; funext l0
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_legacy,
    forIn_yield _ _ _ (fun _ b => mrStep mats b) (by
      intro k b; rcases b with ⟨l, h⟩; simp only [mrStep, bind_assoc, pure_bind]; rfl)]
  rfl

section Perm

variable (π : Equiv.Perm St) (mats : List (Array (Array FE)))

/-- The loop's invariant: after `n` layers, the layer is the honest level `n` and every call
of levels `≤ n` has been made. -/
theorem mr_fold (n : ℕ) :
    let P := mrLeaves mats >>= fun l0 =>
      (List.range n).foldlM (fun b _ => mrStep mats b) (l0, mrMax mats)
    (P.eval (liftPerm π)).2 = mrMax mats / 2 ^ n ∧
      (P.eval (liftPerm π)).1.size = mrMax mats / 2 ^ n ∧
      (∀ i < mrMax mats / 2 ^ n,
        digestBlk ((P.eval (liftPerm π)).1.getD i default) = mrNode π mats n i) ∧
      ∀ l ≤ n, ∀ i < mrMax mats / 2 ^ l, ∀ y ∈ mrCalls π mats l i,
        y ∈ (P.log (liftPerm π)).map (·.1.toSt) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, Prog.eval_bind, Prog.eval_pure, Prog.log_bind,
      Prog.log_pure, List.append_nil, pow_zero, Nat.div_one, mrLeaves, range_mapM_eval,
      range_mapM_log]
    refine ⟨trivial, by simp, fun i hi => ?_, fun l hl i hi y hy => ?_⟩
    · rw [getD_range_map _ hi, hashList_eval]; rfl
    · obtain rfl : l = 0 := by omega
      simp only [pow_zero, Nat.div_one] at hi
      simp only [List.map_flatMap, List.mem_flatMap, List.mem_range]
      exact ⟨i, hi, by rw [hashList_log]; exact hy⟩
  | succ n ih =>
    simp only at ih ⊢
    obtain ⟨h2, hsz, hnode, hcalls⟩ := ih
    have hP : (mrLeaves mats >>= fun l0 =>
        (List.range (n + 1)).foldlM (fun b _ => mrStep mats b) (l0, mrMax mats)) =
        (mrLeaves mats >>= fun l0 =>
          (List.range n).foldlM (fun b _ => mrStep mats b) (l0, mrMax mats)) >>=
          fun st => mrStep mats st := by
      rw [bind_assoc]; congr 1; funext l0
      rw [List.range_succ, List.foldlM_append]
      simp
    rw [hP]
    set P := (mrLeaves mats >>= fun l0 =>
      (List.range n).foldlM (fun b _ => mrStep mats b) (l0, mrMax mats))
    set st := P.eval (liftPerm π) with hst
    rcases st with ⟨layer, h⟩
    simp only at h2 hsz hnode
    subst h2
    have hh : mrMax mats / 2 ^ n / 2 = mrMax mats / 2 ^ (n + 1) := div_pow_succ _ _
    -- one node of the new layer
    have hone : ∀ i < mrMax mats / 2 ^ (n + 1),
        let Q : Prog Digest := do
          let d ← compress (layer.getD (2 * i) default) (layer.getD (2 * i + 1) default)
          if (mats.map (·.size)).contains (mrMax mats / 2 ^ (n + 1)) = true then do
            let g ← hashList (mrRows mats (mrMax mats / 2 ^ (n + 1)) i)
            compress d g
          else pure d
        digestBlk (Q.eval (liftPerm π)) = mrNode π mats (n + 1) i ∧
          (Q.log (liftPerm π)).map (·.1.toSt) = mrCalls π mats (n + 1) i := by
      intro i hi Q
      have h0 := hnode (2 * i) (by omega)
      have h1 := hnode (2 * i + 1) (by omega)
      simp only [Q, mrNode, mrCalls]
      by_cases hc : (mats.map (·.size)).contains (mrMax mats / 2 ^ (n + 1)) = true
      · simp only [hc, ite_true, Prog.eval_bind, Prog.log_bind, List.map_append, compress_eval,
          compress_log, hashList_eval, hashList_log, h0, h1]
        refine ⟨?_, ?_⟩ <;> trivial
      · simp only [hc, Bool.false_eq_true, ite_false, Prog.eval_bind, Prog.eval_pure,
          Prog.log_bind, Prog.log_pure, List.append_nil, compress_eval, compress_log, h0, h1]
        refine ⟨?_, ?_⟩ <;> trivial
    simp only [Prog.eval_bind, Prog.log_bind, ← hst, mrStep, Prog.eval_pure, Prog.log_pure,
      List.append_nil, range_mapM_eval, range_mapM_log, hh, List.map_append]
    refine ⟨trivial, by simp, fun i hi => ?_, fun l hl i hi y hy => ?_⟩
    · rw [getD_range_map _ hi]
      exact (hone i hi).1
    · rcases Nat.lt_or_eq_of_le hl with hl | rfl
      · exact List.mem_append_left _ (hcalls l (by omega) i hi y hy)
      · refine List.mem_append_right _ ?_
        simp only [List.map_flatMap, List.mem_flatMap, List.mem_range]
        refine ⟨i, hi, ?_⟩
        rw [← (hone i hi).2] at hy
        simpa only [Prog.log_bind] using hy

end Perm

end Verifier.Hash
