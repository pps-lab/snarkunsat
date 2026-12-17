import Init.Internal.Order.While
import Mathlib.Tactic.Ring
import Verifier.Exec.Goldilocks

/-!
# Loop invariants for `Id.run do` code

Hoare-style rules for the three loop forms the numeric verifier code uses, in the `Id` monad:

* `forIn_range_inv` — `for i in [0:n]`, with an invariant indexed by the iteration count;
* `forIn_list_inv` — `for x in l`, with an invariant indexed by the processed prefix length;
* `loop_inv` — `while c do …` (`Lean.Loop`), with an invariant and a decreasing measure.

Each rule asks, for one iteration, that the body *is* `pure (.yield b')` (or `pure (.done b')`
for `while`) for some `b'` satisfying the next invariant; in `Id` the witness `b'` is found by
unification (`⟨_, rfl, _⟩`).
-/

namespace Verifier

/-- Invariant rule for `for i in [0:n]` in `Id` whose body always yields. -/
theorem forIn_range_inv {β : Type} {n : ℕ} {init : β} {f : ℕ → β → Id (ForInStep β)}
    (P : ℕ → β → Prop) (h0 : P 0 init)
    (hstep : ∀ i < n, ∀ b, P i b → ∃ b', f i b = pure (.yield b') ∧ P (i + 1) b') :
    P n (Id.run (forIn [:n] init f)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  suffices h : ∀ k ≤ n, ∀ b, P (n - k) b →
      P n (Id.run (forIn (List.range' (n - k) k 1) b f)) by
    simpa using h n le_rfl init (by simpa using h0)
  intro k
  induction k with
  | zero => intro _ b hb; simpa using hb
  | succ k ih =>
    intro hk b hb
    obtain ⟨b', hf, hb'⟩ := hstep (n - (k + 1)) (by omega) b hb
    rw [List.range'_succ, List.forIn_cons, hf]
    have e : n - (k + 1) + 1 = n - k := by omega
    rw [e] at hb' ⊢
    exact ih (by omega) b' hb'

/-- Invariant rule for `for x in l` in `Id` whose body always yields. -/
theorem forIn_list_inv {α β : Type} (l : List α) {init : β} {f : α → β → Id (ForInStep β)}
    (P : ℕ → β → Prop) (h0 : P 0 init)
    (hstep : ∀ i (hi : i < l.length), ∀ b, P i b →
      ∃ b', f l[i] b = pure (.yield b') ∧ P (i + 1) b') :
    P l.length (Id.run (forIn l init f)) := by
  suffices h : ∀ (l₁ l₂ : List α), l₁ ++ l₂ = l → ∀ b, P l₁.length b →
      P l.length (Id.run (forIn l₂ b f)) from h [] l rfl init h0
  intro l₁ l₂
  induction l₂ generalizing l₁ with
  | nil => intro h b hb; simp at h; subst h; simpa using hb
  | cons x l₂ ih =>
    intro h b hb
    have hi : l₁.length < l.length := by rw [← h]; simp
    obtain ⟨b', hf, hb'⟩ := hstep l₁.length hi b hb
    have hx : l[l₁.length] = x := by subst h; simp
    rw [hx] at hf
    rw [List.forIn_cons, hf]
    exact ih (l₁ ++ [x]) (by rw [← h]; simp) b' (by simpa using hb')

/-- Invariant rule for `while` (a `Lean.Loop`) in `Id`: every iteration either yields a state
satisfying the invariant with a smaller measure, or stops with a state satisfying `Q`. -/
theorem loop_inv {β : Type} {init : β} {f : Unit → β → Id (ForInStep β)}
    (P Q : β → Prop) (μ : β → ℕ) (h0 : P init)
    (hstep : ∀ b, P b → (∃ b', f () b = pure (.yield b') ∧ P b' ∧ μ b' < μ b) ∨
      (∃ b', f () b = pure (.done b') ∧ Q b')) :
    Q (Id.run (forIn Lean.Loop.mk init f)) := by
  show Q (Id.run (Lean.Loop.forIn Lean.Loop.mk init f))
  suffices h : ∀ m, ∀ b, μ b ≤ m → P b → Q (Id.run (Lean.Loop.forIn Lean.Loop.mk b f)) from
    h _ init le_rfl h0
  intro m
  induction m with
  | zero =>
    intro b hμ hb
    rw [Lean.Loop.forIn_eq_of_monadTail]
    rcases hstep b hb with ⟨b', hf, _, hlt⟩ | ⟨b', hf, hq⟩
    · omega
    · rw [hf]; exact hq
  | succ m ih =>
    intro b hμ hb
    rw [Lean.Loop.forIn_eq_of_monadTail]
    rcases hstep b hb with ⟨b', hf, hb', hlt⟩ | ⟨b', hf, hq⟩
    · rw [hf]; exact ih b' (by omega) hb'
    · rw [hf]; exact hq

end Verifier
