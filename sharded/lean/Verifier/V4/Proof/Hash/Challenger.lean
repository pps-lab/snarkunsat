import Verifier.V4.Proof.Hash.RootExtract

/-!
# The v4 challenger against the oracle: duplex chains

Ghost semantics of the v4 transcript (`V4/Exec/Challenger.lean`, `DuplexChallenger<_, _, 12,
6>`) against `liftPerm12 π`:

* `duplexing_state`: the state a duplex call permutes is `duplexIn` of the pending inputs
  (rate cells overwritten, the rest of the rate zeroed, `s[6] += k`);
* `ChInv π c xs bs`: the duplex calls made so far had inputs `xs` and absorbed the blocks
  `bs` — a duplex chain from the zero state (`DChain`) — `c.state` is the output of the last
  call (or zero), fewer than 6 inputs are pending, and the output buffer is a prefix of the
  last call's output rate;
* `duplexing_spec`, `observe_spec`, `sample_spec`: what each primitive does to the ghost
  state, which calls it makes, and (for `sample`) which output cell it returns;
* `ChSpec π P`: every permutation call `P` makes is the next call of the challenger's duplex
  chain.  Closed under `pure`, `>>=`, `forIn`, `forM`; the v4 transcripts are such programs
  (`observeBinding_chain`, `sharedTranscript_chain`, `batchTranscript_chain`).

Nothing here assumes a single transcript per trace: a chain is identified by its last input,
and chains sharing a prefix (the cross-shard transcript and the per-shard transcripts all
start from the zero state) are handled alike.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Hash

open OracleComp Verifier.HashW _root_.Verifier.V4.Challenger

/-! ## Words -/

theorem toSt_fold_rate (c : Challenger) (hk : 0 < c.input.size) (n : ℕ) (hn : n ≤ 12) :
    ((List.range n).foldl (fun s i =>
      if h : i < c.input.size then s.set i c.input[i]
      else if c.input.size > 0 then s.set i FE.zero else s) c.state).toSt =
      fun j => if j.val < n then (if j.val < c.input.size then
        (c.input.toList.map FE.toF).getD j.val 0 else 0) else c.state.toSt j := by
  induction n with
  | zero => funext j; simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hrw : ∀ s : S12, (if h : n < c.input.size then s.set n c.input[n]
        else if c.input.size > 0 then s.set n FE.zero else s) =
        s.set n (if h : n < c.input.size then c.input[n] else FE.zero) := by
      intro s; split_ifs <;> rfl
    rw [hrw, toSt_set _ (by omega), ih (by omega)]
    funext j
    by_cases hj : j.val = n
    · have : j = ⟨n, by omega⟩ := Fin.ext hj
      rw [this, Function.update_self]
      simp only [show n < n + 1 by omega, ite_true]
      split_ifs with h1
      · simp [List.getD_eq_getElem?_getD, h1]
      · exact FE.toF_zero
    · rw [Function.update_of_ne (fun h => hj (by rw [h]))]
      by_cases hl : j.val < n
      · simp only [hl, show j.val < n + 1 by omega, ite_true]
      · simp only [hl, show ¬ j.val < n + 1 by omega, ite_false]

theorem duplexing_state (c : Challenger) (hk : c.input.size ≤ 6) :
    (let k := c.input.size
     let s := (List.range rate).foldl (fun s i =>
       if h : i < k then s.set i c.input[i] else if k > 0 then s.set i FE.zero else s) c.state
     if k > 0 then s.set rate (s.get rate + FE.ofNat k) else s).toSt =
      duplexIn c.state.toSt (c.input.toList.map FE.toF) := by
  simp only [rate]
  rcases Nat.eq_zero_or_pos c.input.size with h0 | hpos
  · have hnil : c.input.toList.map FE.toF = [] := by simp [Array.size_eq_zero_iff.1 h0]
    rw [hnil, duplexIn_nil]
    simp only [h0, Nat.not_lt_zero, dite_false, gt_iff_lt, lt_irrefl, ite_false]
    rw [List.foldl_fixed]
  · have hn : c.input.toList.map FE.toF ≠ [] := by
      intro h
      have : (c.input.toList.map FE.toF).length = 0 := by rw [h]; rfl
      simp only [List.length_map, Array.length_toList] at this
      omega
    rw [ite_eq_left hpos, toSt_set (j := 6) _ (by omega), FE.toF_add, FE.toF_ofNat,
      show ∀ s : S12, (s.get 6).toF = s.toSt ⟨6, by omega⟩ from fun _ => rfl,
      toSt_fold_rate c hpos 6 (by omega)]
    funext j
    rw [duplexIn_apply hn]
    simp only [List.length_map, Array.length_toList]
    by_cases h6 : j.val = 6
    · have : j = ⟨6, by omega⟩ := Fin.ext h6
      rw [this, Function.update_self]
      simp only [lt_irrefl, ite_false, show ¬ (6 < c.input.size) by omega, ite_true]
    · rw [Function.update_of_ne (fun h => h6 (by rw [h]))]
      by_cases hj : j.val < 6
      · simp only [hj, ite_true]
      · simp only [hj, ite_false, h6, show ¬ (j.val < c.input.size) by omega]
theorem lo_toList (s : S12) :
    [s.x0, s.x1, s.x2, s.x3, s.x4, s.x5].map FE.toF = List.ofFn (lo s.toSt) := by
  simp [lo, S12.toSt, S12.get, List.ofFn_succ]

/-! ## The ghost state -/

/-- The state `s` is the output of the last call of a duplex chain with inputs `xs` and
blocks `bs` (zero if there is none). -/
def SInv (π : Equiv.Perm St12) (s : S12) (xs : List St12) (bs : List (List Fp)) : Prop :=
  (xs = [] ∧ bs = [] ∧ s.toSt = 0) ∨
    ∃ xs0 x, xs = xs0 ++ [x] ∧ DChain π xs0 x bs ∧ s.toSt = π x

/-- **The challenger's ghost state.** -/
def ChInv (π : Equiv.Perm St12) (c : Challenger) (xs : List St12) (bs : List (List Fp)) : Prop :=
  c.input.size < 6 ∧ SInv π c.state xs bs ∧ c.output.size ≤ 6 ∧
    (c.output.size = 0 ∨ ∃ x, xs.getLast? = some x ∧
      c.output.toList.map FE.toF = (List.ofFn (lo (π x))).take c.output.size)

/-- Everything absorbed so far: the chain's blocks, then the pending inputs. -/
def absorbedTotal (c : Challenger) (bs : List (List Fp)) : List Fp :=
  bs.flatten ++ c.input.toList.map FE.toF

/-- The pending inputs, as field elements. -/
def pend (c : Challenger) : List Fp := c.input.toList.map FE.toF

/-- From `c` to `c'`, with the blocks `bs'` absorbed in between: the first block extends the
pending inputs of `c`; with no call, the pending inputs only grew. -/
def PendPrefix (c c' : Challenger) : List (List Fp) → Prop
  | [] => pend c <+: pend c'
  | b :: _ => pend c <+: b

theorem length_pend (c : Challenger) : (pend c).length = c.input.size := by simp [pend]

theorem dchain_length {π : St12 → St12} {xs : List St12} {x : St12} {bs : List (List Fp)}
    (hc : DChain π xs x bs) : bs.length = xs.length + 1 := by
  induction hc with
  | init b hb => rfl
  | step b hb hc ih => simp [ih]

theorem SInv.length_eq {π : Equiv.Perm St12} {s : S12} {xs : List St12} {bs : List (List Fp)}
    (h : SInv π s xs bs) : xs.length = bs.length := by
  rcases h with ⟨rfl, rfl, -⟩ | ⟨xs0, x, rfl, hc, -⟩
  · rfl
  · simp [dchain_length hc]

theorem ChInv.length_eq {π : Equiv.Perm St12} {c : Challenger} {xs : List St12}
    {bs : List (List Fp)} (h : ChInv π c xs bs) : xs.length = bs.length := h.2.1.length_eq

theorem chInv_init (π : Equiv.Perm St12) : ChInv π Challenger.init [] [] :=
  ⟨by simp [Challenger.init], Or.inl ⟨rfl, rfl, toSt_zero⟩, by simp [Challenger.init],
    Or.inl (by simp [Challenger.init])⟩

/-- A chain's calls, each with its own chain. -/
theorem dchain_prefix {π : St12 → St12} {xs : List St12} {x : St12} {bs : List (List Fp)}
    (hc : DChain π xs x bs) : ∀ y ∈ xs ++ [x], ∃ ys bs', DChain π ys y bs' ∧
      ys ++ [y] <+: xs ++ [x] ∧ bs' <+: bs := by
  induction hc with
  | init b hb =>
    intro y hy
    simp only [List.nil_append, List.mem_singleton] at hy
    subst hy
    exact ⟨[], [b], DChain.init b hb, List.prefix_refl _, List.prefix_refl _⟩
  | @step xs x bs b hb hc ih =>
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨ys, bs', h1, h2, h3⟩ := ih y hy
      exact ⟨ys, bs', h1, h2.trans (List.prefix_append _ _), h3.trans (List.prefix_append _ _)⟩
    · rw [List.mem_singleton.1 hy]
      exact ⟨xs ++ [x], bs ++ [b], DChain.step b hb hc, List.prefix_refl _, List.prefix_refl _⟩

section Perm

variable (π : Equiv.Perm St12)

/-- **A duplex call**: one call, on `duplexIn` of the pending inputs; the chain grows by it. -/
theorem duplexing_spec {c : Challenger} {xs : List St12} {bs : List (List Fp)}
    (hs : SInv π c.state xs bs) (hk : c.input.size ≤ 6) :
    let x := duplexIn c.state.toSt (c.input.toList.map FE.toF)
    let c' := (duplexing c).eval (liftPerm12 π)
    ((duplexing c).log (liftPerm12 π)).map (·.1.toSt) = [x] ∧
      ChInv π c' (xs ++ [x]) (bs ++ [c.input.toList.map FE.toF]) ∧ c'.input = #[] ∧
      c'.output.size = 6 := by
  intro x c'
  have hst := duplexing_state c hk
  set S := (let k := c.input.size
     let s := (List.range rate).foldl (fun s i =>
       if h : i < k then s.set i c.input[i] else if k > 0 then s.set i FE.zero else s) c.state
     if k > 0 then s.set rate (s.get rate + FE.ofNat k) else s) with hS
  have hc' : c' = ⟨liftPerm12 π S, #[], #[(liftPerm12 π S).x0, (liftPerm12 π S).x1,
      (liftPerm12 π S).x2, (liftPerm12 π S).x3, (liftPerm12 π S).x4, (liftPerm12 π S).x5]⟩ := rfl
  have hlog : (duplexing c).log (liftPerm12 π) = [(S, liftPerm12 π S)] := rfl
  have hblk : (c.input.toList.map FE.toF).length ≤ 6 := by simpa using hk
  have hchain : DChain π xs x (bs ++ [c.input.toList.map FE.toF]) := by
    rcases hs with ⟨rfl, rfl, h0⟩ | ⟨xs0, x0, rfl, hc, h0⟩
    · simp only [x, h0, List.nil_append]; exact DChain.init _ hblk
    · simp only [x, h0]; exact DChain.step _ hblk hc
  have hSx : S.toSt = x := hst
  rw [hc', hlog]
  refine ⟨by simp [hSx], ⟨by simp, Or.inr ⟨xs, x, rfl, hchain, ?_⟩, by simp,
    Or.inr ⟨x, by simp, ?_⟩⟩, rfl, rfl⟩
  · rw [toSt_liftPerm12, hSx]
  · show [(liftPerm12 π S).x0, (liftPerm12 π S).x1, (liftPerm12 π S).x2, (liftPerm12 π S).x3,
      (liftPerm12 π S).x4, (liftPerm12 π S).x5].map FE.toF = _
    rw [lo_toList, toSt_liftPerm12, hSx]
    simp

end Perm

theorem observe_run (x : FE) (c : Challenger) :
    (observe x).run c =
      let c1 : Challenger := ⟨c.state, c.input.push x, #[]⟩
      if c1.input.size = 6 then (duplexing c1 >>= fun d => Pure.pure ((), d))
      else Pure.pure ((), c1) := by
  simp only [observe, rate]
  split <;> simp_all

theorem sample_run_dup (c : Challenger) (h : (!c.input.isEmpty || c.output.isEmpty) = true) :
    sample.run c = duplexing c >>= fun c1 =>
        Pure.pure (c1.output.back?.getD FE.zero, { c1 with output := c1.output.pop }) := by
  simp only [sample, StateT.run_bind, StateT.run_get, pure_bind, h, ite_true]
  simp [liftM, monadLift, MonadLift.monadLift, StateT.run_set]

theorem sample_run_nodup (c : Challenger) (h : (!c.input.isEmpty || c.output.isEmpty) = false) :
    sample.run c = Pure.pure (c.output.back?.getD FE.zero, { c with output := c.output.pop }) := by
  simp only [sample, StateT.run_bind, StateT.run_get, pure_bind, h, Bool.false_eq_true, ite_false]
  simp [StateT.run_set]

/-- Popping a prefix of an output rate. -/
theorem pop_spec {o : Array FE} {y : St12} (hm : 0 < o.size) (h4 : o.size ≤ 6)
    (ho : o.toList.map FE.toF = (List.ofFn (lo y)).take o.size) :
    (o.back?.getD FE.zero).toF = lo y ⟨o.size - 1, by omega⟩ ∧
      o.pop.toList.map FE.toF = (List.ofFn (lo y)).take o.pop.size := by
  have hl : o.toList.length = o.size := by simp
  constructor
  · have := List.getElem_of_eq ho (i := o.size - 1) (by simp; omega)
    simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn, Array.getElem_toList] at this
    rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    exact this
  · rw [Array.toList_pop, List.map_dropLast, ho, Array.size_pop, List.dropLast_eq_take,
      List.take_take, List.length_take]
    simp only [List.length_ofFn]
    congr 1
    omega

section Ops

variable (π : Equiv.Perm St12)

/-- **`observe`**: buffers the element, and duplexes when 6 are pending (absorbing them as one
block). -/
theorem observe_spec {c : Challenger} {xs : List St12} {bs : List (List Fp)}
    (hc : ChInv π c xs bs) (x : FE) :
    ∃ xs' bs', ChInv π (((observe x).run c).eval (liftPerm12 π)).2 (xs ++ xs') (bs ++ bs') ∧
      (((observe x).run c).log (liftPerm12 π)).map (·.1.toSt) = xs' ∧
      absorbedTotal (((observe x).run c).eval (liftPerm12 π)).2 (bs ++ bs') =
        absorbedTotal c bs ++ [x.toF] ∧
      ((bs' = [] ∧ pend (((observe x).run c).eval (liftPerm12 π)).2 = pend c ++ [x.toF]) ∨
        (bs' = [pend c ++ [x.toF]] ∧ c.input.size = 5 ∧
          pend (((observe x).run c).eval (liftPerm12 π)).2 = [])) := by
  obtain ⟨hin, hs, -, -⟩ := hc
  rw [observe_run]
  simp only
  split_ifs with h
  · obtain ⟨hl, hci, hinp, -⟩ := duplexing_spec π (c := ⟨c.state, c.input.push x, #[]⟩) hs
      (by simp at h ⊢; omega)
    refine ⟨[duplexIn c.state.toSt ((c.input.push x).toList.map FE.toF)],
      [(c.input.push x).toList.map FE.toF], ?_, ?_, ?_, ?_⟩
    · simp only [Prog.eval_bind, Prog.eval_pure]; exact hci
    · simp only [Prog.log_bind, Prog.log_pure, List.append_nil]; exact hl
    · simp only [Prog.eval_bind, Prog.eval_pure, absorbedTotal, hinp]
      simp
    · right
      refine ⟨by simp [pend], by simp at h; omega, ?_⟩
      simp only [Prog.eval_bind, Prog.eval_pure, pend, hinp]
      simp
  · have he : ((Pure.pure ((), (⟨c.state, c.input.push x, #[]⟩ : Challenger)) :
        Prog (Unit × Challenger)).eval (liftPerm12 π)) = ((), ⟨c.state, c.input.push x, #[]⟩) := rfl
    have hl : ((Pure.pure ((), (⟨c.state, c.input.push x, #[]⟩ : Challenger)) :
        Prog (Unit × Challenger)).log (liftPerm12 π)) = [] := rfl
    rw [he, hl]
    refine ⟨[], [], ⟨by simp at h ⊢; omega, by simpa using hs, by simp, Or.inl (by simp)⟩,
      by simp, by simp [absorbedTotal], Or.inl ⟨rfl, by simp [pend]⟩⟩

/-- **`sample`**: duplexes if inputs are pending or no output is buffered, then returns the
last buffered output cell of the last call. -/
theorem sample_spec {c : Challenger} {xs : List St12} {bs : List (List Fp)}
    (hc : ChInv π c xs bs) :
    ∃ xs' bs' x, ChInv π ((sample.run c).eval (liftPerm12 π)).2 (xs ++ xs') (bs ++ bs') ∧
      ((sample.run c).log (liftPerm12 π)).map (·.1.toSt) = xs' ∧
      absorbedTotal ((sample.run c).eval (liftPerm12 π)).2 (bs ++ bs') = absorbedTotal c bs ∧
      (xs ++ xs').getLast? = some x ∧
      ∃ h : ((sample.run c).eval (liftPerm12 π)).2.output.size < 6,
        ((sample.run c).eval (liftPerm12 π)).1.toF =
          lo (π x) ⟨((sample.run c).eval (liftPerm12 π)).2.output.size, h⟩ ∧
      ((xs' = [] ∧ bs' = [] ∧ ((sample.run c).eval (liftPerm12 π)).2.input = c.input) ∨
        (xs' = [duplexIn c.state.toSt (c.input.toList.map FE.toF)] ∧
          bs' = [c.input.toList.map FE.toF] ∧
          ((sample.run c).eval (liftPerm12 π)).2.input = #[])) := by
  obtain ⟨hin, hs, hout4, hout⟩ := hc
  cases hcond : (!c.input.isEmpty || c.output.isEmpty) with
  | true =>
    rw [sample_run_dup c hcond]
    obtain ⟨hl, ⟨-, hs', -, hout'⟩, hinp, h4⟩ := duplexing_spec π (c := c) hs (by omega)
    set c1 := (duplexing c).eval (liftPerm12 π)
    rcases hout' with h0 | ⟨x, hx, hox⟩
    · omega
    obtain ⟨hv, hpop⟩ := pop_spec (o := c1.output) (by omega) (by omega) hox
    have he : ((duplexing c >>= fun c1 => (Pure.pure (c1.output.back?.getD FE.zero,
        { c1 with output := c1.output.pop }) : Prog (FE × Challenger))).eval (liftPerm12 π)) =
        (c1.output.back?.getD FE.zero, { c1 with output := c1.output.pop }) := by
      rw [Prog.eval_bind]; rfl
    have hl2 : ((duplexing c >>= fun c1 => (Pure.pure (c1.output.back?.getD FE.zero,
        { c1 with output := c1.output.pop }) : Prog (FE × Challenger))).log (liftPerm12 π)) =
        (duplexing c).log (liftPerm12 π) := by
      rw [Prog.log_bind]; simp
    rw [he, hl2]
    refine ⟨[duplexIn c.state.toSt (c.input.toList.map FE.toF)], [c.input.toList.map FE.toF],
      x, ⟨by simp [hinp], hs', by simp [Array.size_pop]; omega, Or.inr ⟨x, hx, hpop⟩⟩, hl,
      by simp [absorbedTotal, hinp], hx, by simp [Array.size_pop]; omega, ?_,
      Or.inr ⟨rfl, rfl, hinp⟩⟩
    rw [hv]
    congr 2
  | false =>
    rw [sample_run_nodup c hcond]
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Array.isEmpty_iff] at hcond
    obtain ⟨hi0, ho0⟩ := hcond
    rcases hout with h0 | ⟨x, hx, hox⟩
    · exact absurd (Array.isEmpty_iff_size_eq_zero.2 h0) (by simpa using ho0)
    have hm : 0 < c.output.size := by
      rcases Nat.eq_zero_or_pos c.output.size with h | h
      · exact absurd (Array.isEmpty_iff_size_eq_zero.2 h) (by simpa using ho0)
      · exact h
    obtain ⟨hv, hpop⟩ := pop_spec (o := c.output) hm hout4 hox
    have he : ((Pure.pure (c.output.back?.getD FE.zero, { c with output := c.output.pop }) :
        Prog (FE × Challenger)).eval (liftPerm12 π)) =
        (c.output.back?.getD FE.zero, { c with output := c.output.pop }) := rfl
    have hl2 : ((Pure.pure (c.output.back?.getD FE.zero, { c with output := c.output.pop }) :
        Prog (FE × Challenger)).log (liftPerm12 π)) = [] := rfl
    rw [he, hl2]
    refine ⟨[], [], x, ⟨by simpa using hin, by simpa using hs, by simp [Array.size_pop]; omega,
      Or.inr ⟨x, by simpa using hx, hpop⟩⟩, by simp, by simp [absorbedTotal],
      by simpa using hx, by simp [Array.size_pop]; omega, ?_, Or.inl ⟨rfl, rfl, rfl⟩⟩
    rw [hv]
    congr 2
    simp [Array.size_pop]

end Ops

/-! ## Challenger programs -/

/-- Every permutation call of the challenger program `P` is the next call of the challenger's
duplex chain: from a ghost state `(xs, bs)` it reaches `(xs ++ xs', bs ++ bs')` and its calls
are exactly `xs'`; the first block it absorbs extends the inputs pending at its start
(`PendPrefix`). -/
def ChSpec (π : Equiv.Perm St12) {α : Type} (P : Challenger.T α) : Prop :=
  ∀ c xs bs, ChInv π c xs bs → ∃ xs' bs',
    ChInv π ((P.run c).eval (liftPerm12 π)).2 (xs ++ xs') (bs ++ bs') ∧
      ((P.run c).log (liftPerm12 π)).map (·.1.toSt) = xs' ∧
      PendPrefix c ((P.run c).eval (liftPerm12 π)).2 bs'

section Closure

variable {π : Equiv.Perm St12}

theorem chSpec_pure {α : Type} (a : α) : ChSpec π (Pure.pure a : Challenger.T α) := by
  intro c xs bs h
  have he : ((Pure.pure a : Challenger.T α).run c).eval (liftPerm12 π) = (a, c) := rfl
  exact ⟨[], [], by rw [he]; simpa using h, rfl, by rw [he]; exact List.prefix_refl _⟩

theorem chSpec_bind {α β : Type} {P : Challenger.T α} {g : α → Challenger.T β}
    (hP : ChSpec π P) (hg : ∀ a, ChSpec π (g a)) : ChSpec π (P >>= g) := by
  intro c xs bs h
  obtain ⟨xs1, bs1, h1, hl1, hp1⟩ := hP c xs bs h
  obtain ⟨xs2, bs2, h2, hl2, hp2⟩ := hg _ _ _ _ h1
  refine ⟨xs1 ++ xs2, bs1 ++ bs2, ?_, ?_, ?_⟩
  · rw [StateT.run_bind, Prog.eval_bind]
    simpa only [List.append_assoc] using h2
  · rw [StateT.run_bind, Prog.log_bind, List.map_append, hl1, hl2]
  · rw [StateT.run_bind, Prog.eval_bind]
    cases bs1 with
    | cons b rest => exact hp1
    | nil =>
      cases bs2 with
      | nil => exact hp1.trans hp2
      | cons b rest => exact hp1.trans hp2

theorem chSpec_observe (x : FE) : ChSpec π (observe x) := fun c xs bs h => by
  obtain ⟨xs', bs', h1, h2, -, h3⟩ := observe_spec π h x
  refine ⟨xs', bs', h1, h2, ?_⟩
  rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, -, -⟩
  · show pend c <+: _
    rw [h3]; exact List.prefix_append _ _
  · exact List.prefix_append _ _

theorem chSpec_sample : ChSpec π sample := fun c xs bs h => by
  obtain ⟨xs', bs', -, h1, h2, -, -, -, -, h3⟩ := sample_spec π h
  refine ⟨xs', bs', h1, h2, ?_⟩
  rcases h3 with ⟨-, rfl, h3⟩ | ⟨-, rfl, -⟩
  · show pend c <+: pend _
    rw [pend, pend, h3]
  · exact List.prefix_refl _

theorem chSpec_ite {α : Type} {p : Prop} [Decidable p] {P Q : Challenger.T α}
    (hP : ChSpec π P) (hQ : ChSpec π Q) : ChSpec π (if p then P else Q) := by
  split_ifs
  · exact hP
  · exact hQ

theorem chSpec_forIn_list {β γ : Type} (l : List β) (init : γ)
    (f : β → γ → Challenger.T (ForInStep γ)) (hf : ∀ a b, ChSpec π (f a b)) :
    ChSpec π (forIn l init f) := by
  induction l generalizing init with
  | nil => exact chSpec_pure init
  | cons a l ih =>
    rw [List.forIn_cons]
    refine chSpec_bind (hf a init) fun r => ?_
    cases r with
    | done b => exact chSpec_pure b
    | yield b => exact ih b

theorem chSpec_forIn_range {γ : Type} (r : Std.Legacy.Range) (init : γ)
    (f : ℕ → γ → Challenger.T (ForInStep γ)) (hf : ∀ a b, ChSpec π (f a b)) :
    ChSpec π (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact chSpec_forIn_list _ _ _ hf

theorem chSpec_forIn_array {β γ : Type} (l : Array β) (init : γ)
    (f : β → γ → Challenger.T (ForInStep γ)) (hf : ∀ a b, ChSpec π (f a b)) :
    ChSpec π (forIn l init f) := by
  rw [← Array.forIn_toList]
  exact chSpec_forIn_list _ _ _ hf

theorem chSpec_forM_list {β : Type} (l : List β) (f : β → Challenger.T PUnit)
    (hf : ∀ a, ChSpec π (f a)) : ChSpec π (l.forM f) := by
  induction l with
  | nil => exact chSpec_pure _
  | cons a l ih =>
    show ChSpec π (f a >>= fun _ => l.forM f)
    exact chSpec_bind (hf a) fun _ => ih

theorem chSpec_forM_array {β : Type} (l : Array β) (f : β → Challenger.T PUnit)
    (hf : ∀ a, ChSpec π (f a)) : ChSpec π (l.forM f) := by
  rcases l with ⟨l⟩
  have : (Array.forM f ⟨l⟩ : Challenger.T PUnit) = l.forM f := List.forM_toArray l f
  rw [this]
  exact chSpec_forM_list l f hf

theorem chSpec_observeList (xs : List FE) : ChSpec π (observeList xs) :=
  chSpec_forM_list _ _ fun _ => chSpec_observe _

theorem chSpec_observeEF (x : EF3) : ChSpec π (observeEF x) :=
  chSpec_observeList _

theorem chSpec_observeEFs (xs : Array EF3) : ChSpec π (observeEFs xs) :=
  chSpec_forM_array _ _ fun _ => chSpec_observeEF _

theorem chSpec_observeDigest (d : Digest) : ChSpec π (observeDigest d) :=
  chSpec_observeList _

theorem chSpec_observeCommit (c : Array Digest) : ChSpec π (observeCommit c) :=
  chSpec_forM_array _ _ fun _ => chSpec_observeDigest _

theorem chSpec_observeUsize (v : ℕ) : ChSpec π (observeUsize v) := chSpec_observeEF _

theorem chSpec_sampleEF : ChSpec π sampleEF :=
  chSpec_bind chSpec_sample fun _ => chSpec_bind chSpec_sample fun _ =>
    chSpec_bind chSpec_sample fun _ => chSpec_pure _

theorem chSpec_sampleBits (bits : ℕ) : ChSpec π (sampleBits bits) :=
  chSpec_bind chSpec_sample fun _ => chSpec_pure _

theorem chSpec_checkWitness (bits : ℕ) (w : FE) : ChSpec π (checkWitness bits w) := by
  unfold checkWitness
  exact chSpec_ite (chSpec_pure _)
    (chSpec_bind (chSpec_observe _) fun _ => chSpec_bind (chSpec_sampleBits _) fun _ =>
      chSpec_pure _)

/-- **The shard binding is a challenger program.** -/
theorem observeBinding_chain (s : ShardSpec) (pf : BatchProof) (preRoot : Digest) :
    ChSpec π (observeBinding s pf preRoot) := by
  unfold observeBinding
  refine chSpec_bind (chSpec_observeUsize _) fun _ => ?_
  refine chSpec_bind (chSpec_forIn_range _ _ _ fun _ _ => ?_) fun _ => ?_
  · exact chSpec_bind (chSpec_observeUsize _) fun _ => chSpec_bind (chSpec_observeUsize _)
      fun _ => chSpec_bind (chSpec_observeUsize _) fun _ => chSpec_bind (chSpec_observeUsize _)
        fun _ => chSpec_pure _
  refine chSpec_bind (chSpec_observeCommit _) fun _ => ?_
  refine chSpec_bind (chSpec_forIn_list _ _ _ fun _ _ =>
    chSpec_bind (chSpec_observeList _) fun _ => chSpec_pure _) fun _ => ?_
  refine chSpec_bind (chSpec_forIn_list _ _ _ fun _ _ =>
    chSpec_bind (chSpec_observeUsize _) fun _ => chSpec_pure _) fun _ => ?_
  exact chSpec_observeDigest _

/-- **The cross-shard transcript is a challenger program**: the domain tag, the shard count,
every shard's binding, then the shared pair `(α_L, β_L)`. -/
theorem sharedTranscript_chain (shards : List Shard) : ChSpec π (sharedTranscript shards) := by
  unfold sharedTranscript
  refine chSpec_bind (chSpec_observeUsize _) fun _ => ?_
  refine chSpec_bind (chSpec_observeUsize _) fun _ => ?_
  refine chSpec_bind (chSpec_forIn_list _ _ _ fun _ _ =>
    chSpec_bind (observeBinding_chain _ _ _) fun _ => chSpec_pure _) fun _ => ?_
  refine chSpec_bind chSpec_sampleEF fun _ => ?_
  refine chSpec_bind chSpec_sampleEF fun _ => ?_
  exact chSpec_pure _

/-- **A per-shard (or monolithic) batch transcript is a challenger program**: the binding, the
shared pair (observed, or sampled when `shared = none`), the permutation commitment, the
terminals, `α`, the quotient commitment, `ζ`. -/
theorem batchTranscript_chain (sh : Shard) (shared : Option (EF3 × EF3)) :
    ChSpec π (batchTranscript sh shared) := by
  unfold batchTranscript
  refine chSpec_bind (observeBinding_chain _ _ _) fun _ => ?_
  rcases shared with _ | ⟨a, b⟩ <;> dsimp only
  · refine chSpec_bind chSpec_sampleEF fun _ => chSpec_bind chSpec_sampleEF fun _ =>
      chSpec_bind (chSpec_pure _) fun p => ?_
    rcases p with ⟨x, y⟩
    dsimp only
    refine chSpec_bind (chSpec_observeCommit _) fun _ => ?_
    refine chSpec_bind (chSpec_forIn_array _ _ _ fun t _ => ?_) fun _ => ?_
    · cases t with
      | some x => exact chSpec_bind (chSpec_observeEF _) fun _ => chSpec_pure _
      | none => exact chSpec_pure _
    refine chSpec_bind chSpec_sampleEF fun _ => ?_
    refine chSpec_bind (chSpec_observeCommit _) fun _ => ?_
    refine chSpec_bind chSpec_sampleEF fun _ => ?_
    exact chSpec_pure _
  · refine chSpec_bind (chSpec_observeEF _) fun _ => chSpec_bind (chSpec_observeEF _) fun _ =>
      chSpec_bind (chSpec_pure _) fun p => ?_
    rcases p with ⟨x, y⟩
    dsimp only
    refine chSpec_bind (chSpec_observeCommit _) fun _ => ?_
    refine chSpec_bind (chSpec_forIn_array _ _ _ fun t _ => ?_) fun _ => ?_
    · cases t with
      | some x => exact chSpec_bind (chSpec_observeEF _) fun _ => chSpec_pure _
      | none => exact chSpec_pure _
    refine chSpec_bind chSpec_sampleEF fun _ => ?_
    refine chSpec_bind (chSpec_observeCommit _) fun _ => ?_
    refine chSpec_bind chSpec_sampleEF fun _ => ?_
    exact chSpec_pure _

end Closure

/-- **Every call of a challenger program run from the initial state is a duplex call of a
chain**, each with its own chain of earlier calls of the same run. -/
theorem chSpec_init_chains {π : Equiv.Perm St12} {α : Type} {P : Challenger.T α}
    (hP : ChSpec π P) :
    ∃ bs, ChInv π ((P.run Challenger.init).eval (liftPerm12 π)).2
        (((P.run Challenger.init).log (liftPerm12 π)).map (·.1.toSt)) bs ∧
      ∀ y ∈ ((P.run Challenger.init).log (liftPerm12 π)).map (·.1.toSt),
        ∃ ys bs', DChain π ys y bs' ∧
          ys ++ [y] <+: ((P.run Challenger.init).log (liftPerm12 π)).map (·.1.toSt) := by
  obtain ⟨xs', bs', h, hl, -⟩ := hP _ [] [] (chInv_init π)
  simp only [List.nil_append] at h
  rw [hl]
  refine ⟨bs', h, fun y hy => ?_⟩
  obtain ⟨-, hs, -⟩ := h
  rcases hs with ⟨rfl, -, -⟩ | ⟨xs0, x, rfl, hc, -⟩
  · simp at hy
  · obtain ⟨ys, bs'', h1, h2, -⟩ := dchain_prefix hc y hy
    exact ⟨ys, bs'', h1, h2⟩

end Verifier.V4.Hash
