import Verifier.V4.Proof.Hash.Challenger

/-!
# Which duplex call absorbs a digest

For the Merkle timing (`merkleVerify_extract`) the composition needs, for every root the
transcript observes, a duplex call `x'` with `AbsorbedIn π t (digestBlk root) x'`.  This file
derives it from the challenger's ghost state:

* `observeList_spec`: observing a list absorbs full 6-element blocks and leaves the rest
  pending;
* `ChCall π Q`: started with pending inputs, `Q` makes a call (`sample`, `sampleEF`, and
  anything that starts with or follows a `ChSpec` program by one: `chCall_bind_left`,
  `chCall_bind_right`);
* `dchain_take`: every call of a duplex chain is the last call of the chain's prefix;
* `observeDigest_absorbed`: after `observeDigest d`, if the program continues with a `ChSpec`
  program `Q` that flushes pending inputs (`ChCall π Q`), some call `x'` of the run is the last
  call of a chain whose blocks absorb the digest (`DigestIn`): the call completing it if it
  ends a block, otherwise the next call (the digest is then split across two calls).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Hash

open OracleComp Verifier.HashW _root_.Verifier.V4.Challenger

theorem length_flatten_six {l : List (List Fp)} (h : ∀ b ∈ l, b.length = 6) :
    l.flatten.length = 6 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h b (List.mem_cons_self ..), ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb')]
    ring

theorem ofFn_digestBlk (d : Digest) : List.ofFn (digestBlk d) = d.toList.map FE.toF := by
  simp [digestBlk, Digest.toList, List.ofFn_succ]

section Ops

variable (π : Equiv.Perm St12)

/-- **Observing a list**: the calls absorb full blocks, the rest stays pending. -/
theorem observeList_spec {c : Challenger} {xs : List St12} {bs : List (List Fp)}
    (hc : ChInv π c xs bs) (L : List FE) :
    ∃ xs' bs', ChInv π (((observeList L).run c).eval (liftPerm12 π)).2 (xs ++ xs') (bs ++ bs') ∧
      (((observeList L).run c).log (liftPerm12 π)).map (·.1.toSt) = xs' ∧
      (∀ b ∈ bs', b.length = 6) ∧
      bs'.flatten ++ pend (((observeList L).run c).eval (liftPerm12 π)).2 =
        pend c ++ L.map FE.toF := by
  induction L generalizing c xs bs with
  | nil =>
    have he : ((observeList ([] : List FE)).run c).eval (liftPerm12 π) = ((), c) := rfl
    have hl : ((observeList ([] : List FE)).run c).log (liftPerm12 π) = [] := rfl
    rw [he, hl]
    exact ⟨[], [], by simpa using hc, rfl, by simp, by simp⟩
  | cons a L ih =>
    have hdef : observeList (a :: L) = (observe a >>= fun _ => observeList L) := rfl
    rw [hdef, StateT.run_bind, Prog.eval_bind, Prog.log_bind]
    obtain ⟨xs1, bs1, h1, hl1, -, hstep⟩ := observe_spec π hc a
    obtain ⟨xs2, bs2, h2, hl2, hfull, heq⟩ := ih h1
    refine ⟨xs1 ++ xs2, bs1 ++ bs2, by simpa only [List.append_assoc] using h2, ?_, ?_, ?_⟩
    · rw [List.map_append, hl1, hl2]
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · rcases hstep with ⟨rfl, -⟩ | ⟨rfl, h5, -⟩
        · simp at hb
        · rw [List.mem_singleton.1 hb, List.length_append, length_pend, h5]; rfl
      · exact hfull b hb
    · rw [List.flatten_append, List.append_assoc, heq, List.map_cons]
      rcases hstep with ⟨rfl, hp⟩ | ⟨rfl, -, hp⟩
      · rw [hp]; simp
      · rw [hp]; simp

end Ops

/-! ## Programs that flush pending inputs -/

/-- Started with pending inputs, `P` makes at least one permutation call. -/
def ChCall (π : Equiv.Perm St12) {α : Type} (P : Challenger.T α) : Prop :=
  ∀ c xs bs, ChInv π c xs bs → c.input.size ≠ 0 → (P.run c).log (liftPerm12 π) ≠ []

section Closure

variable {π : Equiv.Perm St12}

theorem chCall_bind_left {α β : Type} {P : Challenger.T α} {g : α → Challenger.T β}
    (hP : ChCall π P) : ChCall π (P >>= g) := by
  intro c xs bs h hne
  rw [StateT.run_bind, Prog.log_bind]
  intro he
  exact hP c xs bs h hne (List.append_eq_nil_iff.1 he).1

theorem chCall_bind_right {α β : Type} {P : Challenger.T α} {g : α → Challenger.T β}
    (hP : ChSpec π P) (hg : ∀ a, ChCall π (g a)) : ChCall π (P >>= g) := by
  intro c xs bs h hne
  rw [StateT.run_bind, Prog.log_bind]
  intro he
  obtain ⟨he1, he2⟩ := List.append_eq_nil_iff.1 he
  obtain ⟨xs1, bs1, h1, hl1, hp1⟩ := hP c xs bs h
  rw [he1, List.map_nil] at hl1
  subst hl1
  have hlen := h1.length_eq
  rw [List.append_nil, h.length_eq] at hlen
  have hbs1 : bs1 = [] := by
    simp only [List.length_append] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hbs1
  have hpre : pend c <+: pend ((P.run c).eval (liftPerm12 π)).2 := hp1
  have hsz := hpre.length_le
  rw [length_pend, length_pend] at hsz
  exact hg _ _ _ _ (by simpa using h1) (by omega) he2

theorem duplexing_log_ne (c : Challenger) (f : S12 → S12) : (duplexing c).log f ≠ [] := by
  obtain ⟨s, k, hsk⟩ : ∃ s k, duplexing c = Prog.call s k := ⟨_, _, rfl⟩
  rw [hsk, Prog.log_call]
  exact List.cons_ne_nil _ _

theorem chCall_sample : ChCall π sample := by
  intro c xs bs h hne
  have hcond : (!c.input.isEmpty || c.output.isEmpty) = true := by
    have : c.input.isEmpty = false := by
      rw [Bool.eq_false_iff]
      intro h0
      exact hne (Array.isEmpty_iff_size_eq_zero.1 h0)
    simp [this]
  rw [sample_run_dup c hcond, Prog.log_bind]
  intro he
  exact duplexing_log_ne c _ (List.append_eq_nil_iff.1 he).1

theorem chCall_sampleEF : ChCall π sampleEF := chCall_bind_left chCall_sample

theorem chCall_sampleBits (bits : ℕ) : ChCall π (sampleBits bits) :=
  chCall_bind_left chCall_sample

end Closure

/-! ## Chains and their prefixes -/

/-- Every call of a duplex chain is the last call of the chain's prefix. -/
theorem dchain_take {π : St12 → St12} {xs : List St12} {x : St12} {bs : List (List Fp)}
    (hc : DChain π xs x bs) :
    ∀ n ≤ xs.length, ∃ y, (xs ++ [x])[n]? = some y ∧
      DChain π ((xs ++ [x]).take n) y (bs.take (n + 1)) := by
  induction hc with
  | init b hb =>
    intro n hn
    simp only [List.length_nil, Nat.le_zero] at hn
    subst hn
    exact ⟨_, rfl, by simpa using DChain.init b hb⟩
  | @step xs x bs b hb hc ih =>
    intro n hn
    have hl := dchain_length hc
    simp only [List.length_append, List.length_singleton] at hn
    rcases Nat.lt_or_eq_of_le hn with hn | rfl
    · obtain ⟨y, hy, hcy⟩ := ih n (by omega)
      refine ⟨y, ?_, ?_⟩
      · rw [List.getElem?_append_left (by simp; omega)]; exact hy
      · have e1 : ((xs ++ [x]) ++ [duplexIn (π x) b]).take n = (xs ++ [x]).take n :=
          List.take_append_of_le_length (by simp; omega)
        have e2 : (bs ++ [b]).take (n + 1) = bs.take (n + 1) :=
          List.take_append_of_le_length (by omega)
        rw [e1, e2]
        exact hcy
    · refine ⟨duplexIn (π x) b, by simp, ?_⟩
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
        List.take_of_length_le (by simp [hl])]
      exact DChain.step b hb hc

/-! ## Digests -/

/-- **Which call absorbs a digest.**  Observing `d` from a ghost state, then running a program
`Q` that flushes pending inputs: some call `x'` of the run is the last call of a duplex chain
(extending the ghost chain `xs`) whose blocks absorb `d`, aligned or split across two calls. -/
theorem observeDigest_absorbed {π : Equiv.Perm St12} {c : Challenger} {xs : List St12}
    {bs : List (List Fp)} (hc : ChInv π c xs bs) (d : Digest) {β : Type} {Q : Challenger.T β}
    (hQ : ChSpec π Q) (hQc : ChCall π Q) :
    ∃ x' ys bs', DChain π ys x' bs' ∧ DigestIn (digestBlk d) bs' ∧
      ys ++ [x'] <+: xs ++ (((observeDigest d >>= fun _ => Q).run c).log (liftPerm12 π)).map
        (·.1.toSt) := by
  rw [StateT.run_bind, Prog.log_bind, List.map_append]
  obtain ⟨xs1, bs1, h1, hl1, hfull, heq⟩ := observeList_spec π hc d.toList
  set c1 := (((observeList d.toList).run c).eval (liftPerm12 π)).2 with hc1
  have hdig : observeDigest d = observeList d.toList := rfl
  rw [hdig, hl1]
  set D := d.toList.map FE.toF with hD
  have hDlen : D.length = 6 := by simp [hD, Digest.toList]
  have hk := hc.1
  have hk1 := h1.1
  -- exactly one block
  have hlenE := congrArg List.length heq
  rw [List.length_append, List.length_append, length_flatten_six hfull, length_pend,
    length_pend, hDlen] at hlenE
  have hone : bs1.length = 1 := by omega
  obtain ⟨b1, rfl⟩ : ∃ b1, bs1 = [b1] := List.length_eq_one_iff.1 hone
  have hxs1 : xs1.length = 1 := by
    have := h1.length_eq
    simp only [List.length_append, hc.length_eq] at this
    omega
  obtain ⟨x1, rfl⟩ : ∃ x1, xs1 = [x1] := List.length_eq_one_iff.1 hxs1
  have hb1 : b1.length = 6 := hfull b1 (by simp)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at heq
  -- the chain to `x1`
  have hchain1 : DChain π xs x1 (bs ++ [b1]) := by
    rcases h1.2.1 with ⟨h0, -, -⟩ | ⟨xs0, x, hx, hcx, -⟩
    · simp at h0
    · obtain ⟨rfl, rfl⟩ := List.append_inj' hx rfl |>.imp_right List.singleton_inj.1
      exact hcx
  -- the split of `pend c ++ D` into `b1` and the new pending inputs
  set k := c.input.size with hkdef
  have hb1eq : b1 = pend c ++ D.take (6 - k) := by
    have := congrArg (List.take 6) heq
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.take_append, List.take_of_length_le (by rw [length_pend]; omega),
      length_pend] at this
    exact this
  have hp1eq : pend c1 = D.drop (6 - k) := by
    have := congrArg (List.drop 6) heq
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, List.drop_append,
      List.drop_of_length_le (by rw [length_pend]; omega), List.nil_append, length_pend] at this
    exact this
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · -- aligned: `x1` absorbs the whole digest
    refine ⟨x1, xs, bs ++ [b1], hchain1, Or.inl ⟨bs, ?_⟩, ?_⟩
    · rw [ofFn_digestBlk, hb1eq]
      have : pend c = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [length_pend]; omega
      rw [this, hk0, Nat.sub_zero, List.take_of_length_le (by omega), List.nil_append]
    · exact List.prefix_append_right_inj _ |>.2 (List.prefix_append _ _)
  · -- split: the next call absorbs the rest
    obtain ⟨xs2, bs2, h2, hl2, hp2⟩ := hQ c1 (xs ++ [x1]) (bs ++ [b1]) h1
    have hc1k : c1.input.size = k := by
      have := congrArg List.length hp1eq
      rw [length_pend, List.length_drop, hDlen] at this
      omega
    have hne := hQc c1 _ _ h1 (by omega)
    rw [hl2]
    have hxs2 : xs2 ≠ [] := by
      intro h; rw [h] at hl2
      exact hne (List.map_eq_nil_iff.1 hl2)
    obtain ⟨x2, rest, rfl⟩ := List.exists_cons_of_ne_nil hxs2
    have hlen2 := h2.length_eq
    simp only [List.length_append, List.length_cons, hc.length_eq] at hlen2
    obtain ⟨b2, rest', rfl⟩ : ∃ b2 rest', bs2 = b2 :: rest' := by
      cases bs2 with
      | nil => simp at hlen2
      | cons b2 rest' => exact ⟨b2, rest', rfl⟩
    have hpre : pend c1 <+: b2 := hp2
    -- the chain to `x2`
    rcases h2.2.1 with ⟨h0, -, -⟩ | ⟨xs0, xl, hx, hcx, -⟩
    · simp at h0
    have hn : xs.length + 1 ≤ xs0.length := by
      have := congrArg List.length hx
      simp only [List.length_append, List.length_cons] at this
      omega
    obtain ⟨y, hy, hcy⟩ := dchain_take hcx (xs.length + 1) hn
    rw [← hx] at hy hcy
    have hyx2 : y = x2 := by
      rw [List.getElem?_append_right (by simp), List.length_append, List.length_singleton,
        Nat.sub_self] at hy
      simpa using hy.symm
    subst hyx2
    have htake : (xs ++ [x1] ++ y :: rest).take (xs.length + 1) = xs ++ [x1] := by
      rw [List.take_append_of_le_length (by simp)]
      exact List.take_of_length_le (by simp)
    have htakeb : (bs ++ [b1] ++ b2 :: rest').take (xs.length + 1 + 1) = bs ++ [b1, b2] := by
      rw [hc.length_eq, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
        show bs.length + 1 + 1 - bs.length = 2 by omega]
      rfl
    rw [htake, htakeb] at hcy
    refine ⟨y, xs ++ [x1], bs ++ [b1, b2], hcy, Or.inr ⟨bs, b1, b2, 6 - k, rfl, hb1, by omega,
      by omega, ?_⟩, ?_⟩
    · rw [ofFn_digestBlk, show 6 - (6 - k) = k by omega, hb1eq,
        List.drop_left' (length_pend c)]
      have : b2.take k = D.drop (6 - k) := by
        rw [← hp1eq, List.prefix_iff_eq_take.1 hpre, length_pend, hc1k]
      rw [this, List.take_append_drop]
    · simp

/-- **A digest observed by the transcript is absorbed by one of its calls** (`AbsorbedIn`),
when the calls are in the trace. -/
theorem observeDigest_absorbedIn {π : Equiv.Perm St12} {t : Hist 6} {c : Challenger}
    {xs : List St12} {bs : List (List Fp)} (hc : ChInv π c xs bs) (d : Digest) {β : Type}
    {Q : Challenger.T β} (hQ : ChSpec π Q) (hQc : ChCall π Q)
    (hin : ∀ y ∈ xs ++ (((observeDigest d >>= fun _ => Q).run c).log (liftPerm12 π)).map
      (·.1.toSt), y ∈ t.map inp) :
    ∃ x' ys, ys ++ [x'] <+: xs ++ (((observeDigest d >>= fun _ => Q).run c).log
        (liftPerm12 π)).map (·.1.toSt) ∧ AbsorbedIn π t (digestBlk d) x' := by
  obtain ⟨x', ys, bs', hch, hdig, hpre⟩ := observeDigest_absorbed hc d hQ hQc
  exact ⟨x', ys, hpre, ys, bs', hch, fun y hy => hin y (hpre.subset hy), hdig⟩

end Verifier.V4.Hash
