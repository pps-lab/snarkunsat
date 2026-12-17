import Verifier.V4.Proof.Exec.Log

/-!
# Running the PCS verifier against a function: sequencing, loops, logs

The PCS check is written in `Prog` (permutation calls) and in the transcript monad
`T = StateT Challenger Prog`.  Against a fixed function `f : S12 → S12` a program `P` has a
value `P.eval f` and a log `P.log f` (the calls it makes, `Proof/Exec/Log.lean`).  This file
gives the rules used to read an accepting run:

* `T.eval_bind`, `T.log_bind`, `T.eval_lift`, `T.log_lift`: sequencing in `T`;
* `forIn_inv` (`Prog`), `T.forIn_inv` (`T`), and their `Std.Range` versions: a loop invariant
  rule for loops whose body either yields (the invariant goes on) or stops (`done`, with a
  property `Q` — an early `return`).  In the step one may assume that **the body's log is
  contained in any list `W` containing the whole loop's log**: this is how the Merkle checks a
  loop body makes are seen to be calls of the whole run.
-/

namespace Verifier.V4.Pcs

open _root_.Verifier.V4.Prog _root_.Verifier.V4.Challenger

variable {α β γ : Type}

/-! ## Sequencing in `T` -/

namespace T

theorem eval_bind (f : S12 → S12) (x : T α) (g : α → T β) (c : Challenger) :
    ((x >>= g).run c).eval f =
      ((g ((x.run c).eval f).1).run ((x.run c).eval f).2).eval f := by
  rw [StateT.run_bind, Prog.eval_bind]

theorem log_bind (f : S12 → S12) (x : T α) (g : α → T β) (c : Challenger) :
    ((x >>= g).run c).log f =
      (x.run c).log f ++ ((g ((x.run c).eval f).1).run ((x.run c).eval f).2).log f := by
  rw [StateT.run_bind, Prog.log_bind]

theorem run_lift (x : Prog α) (c : Challenger) :
    ((liftM x : T α).run c) = x >>= fun a => Pure.pure (a, c) := rfl

theorem eval_lift (f : S12 → S12) (x : Prog α) (c : Challenger) :
    ((liftM x : T α).run c).eval f = (x.eval f, c) := by
  rw [run_lift, Prog.eval_bind]; rfl

theorem log_lift (f : S12 → S12) (x : Prog α) (c : Challenger) :
    ((liftM x : T α).run c).log f = x.log f := by
  rw [run_lift, Prog.log_bind]; simp

theorem eval_pure (f : S12 → S12) (a : α) (c : Challenger) :
    ((Pure.pure a : T α).run c).eval f = (a, c) := rfl

theorem log_pure (f : S12 → S12) (a : α) (c : Challenger) :
    ((Pure.pure a : T α).run c).log f = [] := rfl

end T

/-! ## Loops in `Prog` -/

theorem forIn_cons_eval (f : S12 → S12) (x : α) (xs : List α) (b : β)
    (body : α → β → Prog (ForInStep β)) :
    (forIn (x :: xs) b body).eval f =
      match (body x b).eval f with
      | .done b' => b'
      | .yield b' => (forIn xs b' body).eval f := by
  rw [List.forIn_cons, Prog.eval_bind]
  cases (body x b).eval f <;> rfl

theorem forIn_cons_log (f : S12 → S12) (x : α) (xs : List α) (b : β)
    (body : α → β → Prog (ForInStep β)) :
    (forIn (x :: xs) b body).log f =
      (body x b).log f ++
        match (body x b).eval f with
        | .done _ => []
        | .yield b' => (forIn xs b' body).log f := by
  rw [List.forIn_cons, Prog.log_bind]
  cases (body x b).eval f <;> rfl

/-- **Loop invariant rule** (`Prog`, list): each iteration either yields a state satisfying
the next invariant, or stops with a state satisfying `Q`; in the step, the body's log may be
assumed to be inside `W`. -/
theorem forIn_inv (f : S12 → S12) (l : List α) (init : β) (body : α → β → Prog (ForInStep β))
    (W : List (S12 × S12)) (hW : ∀ e ∈ (forIn l init body).log f, e ∈ W)
    (P : ℕ → β → Prop) (Q : β → Prop) (h0 : P 0 init)
    (hstep : ∀ i (hi : i < l.length) b, P i b → (∀ e ∈ (body l[i] b).log f, e ∈ W) →
      (∃ b', (body l[i] b).eval f = .yield b' ∧ P (i + 1) b') ∨
      (∃ b', (body l[i] b).eval f = .done b' ∧ Q b')) :
    P l.length ((forIn l init body).eval f) ∨ Q ((forIn l init body).eval f) := by
  suffices h : ∀ (l₁ l₂ : List α), l₁ ++ l₂ = l → ∀ b, P l₁.length b →
      (∀ e ∈ (forIn l₂ b body).log f, e ∈ W) →
      P l.length ((forIn l₂ b body).eval f) ∨ Q ((forIn l₂ b body).eval f) from
    h [] l rfl init h0 hW
  intro l₁ l₂
  induction l₂ generalizing l₁ with
  | nil => intro h b hb _; simp at h; subst h; left; exact hb
  | cons x l₂ ih =>
    intro h b hb hlog
    have hi : l₁.length < l.length := by rw [← h]; simp
    have hx : l[l₁.length] = x := by subst h; simp
    rw [forIn_cons_log] at hlog
    have hbody : ∀ e ∈ (body x b).log f, e ∈ W := fun e he => hlog e (List.mem_append_left _ he)
    rcases hstep l₁.length hi b hb (hx ▸ hbody) with ⟨b', hf, hb'⟩ | ⟨b', hf, hq⟩
    · rw [hx] at hf
      rw [forIn_cons_eval, hf]
      rw [hf] at hlog
      exact ih (l₁ ++ [x]) (by rw [← h]; simp) b' (by simpa using hb')
        (fun e he => hlog e (List.mem_append_right _ he))
    · rw [hx] at hf
      rw [forIn_cons_eval, hf]
      exact Or.inr hq

/-- **Loop invariant rule** (`Prog`, `for i in [0:n]`). -/
theorem forIn_range_inv (f : S12 → S12) (n : ℕ) (init : β) (body : ℕ → β → Prog (ForInStep β))
    (W : List (S12 × S12)) (hW : ∀ e ∈ (forIn [:n] init body).log f, e ∈ W)
    (P : ℕ → β → Prop) (Q : β → Prop) (h0 : P 0 init)
    (hstep : ∀ i < n, ∀ b, P i b → (∀ e ∈ (body i b).log f, e ∈ W) →
      (∃ b', (body i b).eval f = .yield b' ∧ P (i + 1) b') ∨
      (∃ b', (body i b).eval f = .done b' ∧ Q b')) :
    P n ((forIn [:n] init body).eval f) ∨ Q ((forIn [:n] init body).eval f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hW ⊢
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at hW ⊢
  have := forIn_inv f (List.range' 0 n 1) init body W hW P Q h0 (fun i hi b hb hl => by
    simp only [List.length_range'] at hi
    simp only [List.getElem_range', Nat.zero_add, Nat.one_mul] at hl ⊢
    exact hstep i hi b hb hl)
  simpa using this

/-! ## Loops in `T` -/

namespace T

theorem forIn_cons_run (x : α) (xs : List α) (b : β) (body : α → β → T (ForInStep β))
    (c : Challenger) :
    (forIn (x :: xs) b body).run c =
      (body x b).run c >>= fun p => match p.1 with
        | .done b' => Pure.pure (b', p.2)
        | .yield b' => (forIn xs b' body).run p.2 := by
  rw [List.forIn_cons, StateT.run_bind]
  congr 1
  funext p
  rcases p with ⟨s, c'⟩
  cases s <;> rfl

theorem forIn_cons_eval (f : S12 → S12) (x : α) (xs : List α) (b : β)
    (body : α → β → T (ForInStep β)) (c : Challenger) :
    ((forIn (x :: xs) b body).run c).eval f =
      match ((body x b).run c).eval f with
      | (.done b', c') => (b', c')
      | (.yield b', c') => ((forIn xs b' body).run c').eval f := by
  rw [forIn_cons_run, Prog.eval_bind]
  rcases ((body x b).run c).eval f with ⟨s, c'⟩
  cases s <;> rfl

theorem forIn_cons_log (f : S12 → S12) (x : α) (xs : List α) (b : β)
    (body : α → β → T (ForInStep β)) (c : Challenger) :
    ((forIn (x :: xs) b body).run c).log f =
      ((body x b).run c).log f ++
        match ((body x b).run c).eval f with
        | (.done _, _) => []
        | (.yield b', c') => ((forIn xs b' body).run c').log f := by
  rw [forIn_cons_run, Prog.log_bind]
  rcases ((body x b).run c).eval f with ⟨s, c'⟩
  cases s <;> rfl

/-- **Loop invariant rule** (`T`, list): as `Pcs.forIn_inv`, with the challenger state. -/
theorem forIn_inv (f : S12 → S12) (l : List α) (init : β) (body : α → β → T (ForInStep β))
    (c : Challenger) (W : List (S12 × S12))
    (hW : ∀ e ∈ ((forIn l init body).run c).log f, e ∈ W)
    (P : ℕ → β → Challenger → Prop) (Q : β → Challenger → Prop) (h0 : P 0 init c)
    (hstep : ∀ i (hi : i < l.length) b c', P i b c' →
      (∀ e ∈ ((body l[i] b).run c').log f, e ∈ W) →
      (∃ b' c'', ((body l[i] b).run c').eval f = (.yield b', c'') ∧ P (i + 1) b' c'') ∨
      (∃ b' c'', ((body l[i] b).run c').eval f = (.done b', c'') ∧ Q b' c'')) :
    P l.length (((forIn l init body).run c).eval f).1 (((forIn l init body).run c).eval f).2 ∨
      Q (((forIn l init body).run c).eval f).1 (((forIn l init body).run c).eval f).2 := by
  suffices h : ∀ (l₁ l₂ : List α), l₁ ++ l₂ = l → ∀ b c', P l₁.length b c' →
      (∀ e ∈ ((forIn l₂ b body).run c').log f, e ∈ W) →
      P l.length (((forIn l₂ b body).run c').eval f).1 (((forIn l₂ b body).run c').eval f).2 ∨
      Q (((forIn l₂ b body).run c').eval f).1 (((forIn l₂ b body).run c').eval f).2 from
    h [] l rfl init c h0 hW
  intro l₁ l₂
  induction l₂ generalizing l₁ with
  | nil => intro h b c' hb _; simp at h; subst h; left; exact hb
  | cons x l₂ ih =>
    intro h b c' hb hlog
    have hi : l₁.length < l.length := by rw [← h]; simp
    have hx : l[l₁.length] = x := by subst h; simp
    rw [forIn_cons_log] at hlog
    have hbody : ∀ e ∈ ((body x b).run c').log f, e ∈ W :=
      fun e he => hlog e (List.mem_append_left _ he)
    rcases hstep l₁.length hi b c' hb (hx ▸ hbody) with ⟨b', c'', hf, hb'⟩ | ⟨b', c'', hf, hq⟩
    · rw [hx] at hf
      rw [forIn_cons_eval, hf]
      rw [hf] at hlog
      exact ih (l₁ ++ [x]) (by rw [← h]; simp) b' c'' (by simpa using hb')
        (fun e he => hlog e (List.mem_append_right _ he))
    · rw [hx] at hf
      rw [forIn_cons_eval, hf]
      exact Or.inr hq

/-- **Loop invariant rule** (`T`, `for i in [0:n]`). -/
theorem forIn_range_inv (f : S12 → S12) (n : ℕ) (init : β) (body : ℕ → β → T (ForInStep β))
    (c : Challenger) (W : List (S12 × S12))
    (hW : ∀ e ∈ ((forIn [:n] init body).run c).log f, e ∈ W)
    (P : ℕ → β → Challenger → Prop) (Q : β → Challenger → Prop) (h0 : P 0 init c)
    (hstep : ∀ i < n, ∀ b c', P i b c' → (∀ e ∈ ((body i b).run c').log f, e ∈ W) →
      (∃ b' c'', ((body i b).run c').eval f = (.yield b', c'') ∧ P (i + 1) b' c'') ∨
      (∃ b' c'', ((body i b).run c').eval f = (.done b', c'') ∧ Q b' c'')) :
    P n (((forIn [:n] init body).run c).eval f).1 (((forIn [:n] init body).run c).eval f).2 ∨
      Q (((forIn [:n] init body).run c).eval f).1 (((forIn [:n] init body).run c).eval f).2 := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hW ⊢
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at hW ⊢
  have := forIn_inv f (List.range' 0 n 1) init body c W hW P Q h0 (fun i hi b c' hb hl => by
    simp only [List.length_range'] at hi
    simp only [List.getElem_range', Nat.zero_add, Nat.one_mul] at hl ⊢
    exact hstep i hi b c' hb hl)
  simpa using this

end T

end Verifier.V4.Pcs
