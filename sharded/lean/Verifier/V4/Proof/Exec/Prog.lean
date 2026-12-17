import Verifier.V4.Spec.Ideal
import Verifier.Proof.Exec.Oracle

/-!
# Running a width-12 permutation-calling program

The v4 analogue of `Proof/Exec/Prog.lean` and `Proof/Exec/Oracle.lean`, for the width-12
`Prog` of `V4/Exec/Poseidon2.lean`:

* `Prog` is a lawful monad; `runWith` is a monad morphism (`runWith_pure`, `runWith_bind`,
  `runWith_perm`) and commutes with monad morphisms (`runWith_hom`);
* `Prog.eval f P`: the program run against a plain function;
* `S12.toSt_ofSt`, `toSt_liftPerm12`: canonical words denote what they encode;
* `Prog.run_runWith_oracle`: run against the oracle `π`, a program returns what it returns
  against `liftPerm12 π`; `experimentV4_run`: the experiment's result is the sharded verifier
  on the prover's certificate, both read against `π`.
-/

namespace Verifier.V4

open OracleComp

/-- The permutation the sharded verifier sees when the oracle is `π`. -/
def liftPerm12 (π : Equiv.Perm St12) : S12 → S12 := fun s => S12.ofSt (π s.toSt)

/-- **The experiment** of the v4 soundness theorem: the prover `A` computes a certificate with
oracle access to the permutation (and its inverse); the sharded verifier then checks it
against the formula `cnfText`, its permutation calls answered by the same oracle. -/
def experimentV4 (A : OracleComp St12 ByteArray) (cnfText : String) : OracleComp St12 Bool :=
  A >>= verifySharded oraclePerm12 cnfText

namespace Prog

variable {m : Type → Type} [Monad m] {α β : Type}

@[simp] theorem runWith_pure (perm : S12 → m S12) (a : α) :
    (Pure.pure a : Prog α).runWith perm = Pure.pure a := rfl

@[simp] theorem runWith_pure' (perm : S12 → m S12) (a : α) :
    (Prog.pure a).runWith perm = Pure.pure a := rfl

@[simp] theorem runWith_call (perm : S12 → m S12) (s : S12) (k : S12 → Prog α) :
    (Prog.call s k).runWith perm = perm s >>= fun y => (k y).runWith perm := rfl

theorem bind_pure' (a : α) (f : α → Prog β) : (Pure.pure a >>= f : Prog β) = f a := rfl

theorem bind_call (s : S12) (k : S12 → Prog α) (f : α → Prog β) :
    (Prog.call s k >>= f : Prog β) = Prog.call s fun y => k y >>= f := rfl

instance : LawfulMonad Prog := LawfulMonad.mk'
  (id_map := fun x => by
    induction x with
    | pure a => rfl
    | call s k ih => exact congrArg (Prog.call s) (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    induction x with
    | pure a => rfl
    | call s k ih => exact congrArg (Prog.call s) (funext ih))

/-- `runWith` maps sequencing to sequencing. -/
theorem runWith_bind [LawfulMonad m] (perm : S12 → m S12) (P : Prog α) (f : α → Prog β) :
    (P >>= f).runWith perm = P.runWith perm >>= fun a => (f a).runWith perm := by
  induction P with
  | pure a =>
    show (f a).runWith perm = (Pure.pure a : m α) >>= fun a => (f a).runWith perm
    rw [pure_bind]
  | call s k ih =>
    show (Prog.call s fun y => k y >>= f).runWith perm = _
    simp only [runWith_call, ih, bind_assoc]

@[simp] theorem runWith_map [LawfulMonad m] (perm : S12 → m S12) (f : α → β) (P : Prog α) :
    (f <$> P).runWith perm = f <$> P.runWith perm := by
  rw [map_eq_pure_bind, map_eq_pure_bind, runWith_bind]
  rfl

@[simp] theorem runWith_perm [LawfulMonad m] (perm : S12 → m S12) (s : S12) :
    (Prog.perm s).runWith perm = perm s := by
  simp [Prog.perm]

/-- **Running commutes with monad morphisms.** -/
theorem runWith_hom {n : Type → Type} [Monad n] (φ : ∀ {γ : Type}, m γ → n γ)
    (hpure : ∀ {γ : Type} (c : γ), φ (Pure.pure c : m γ) = Pure.pure c)
    (hbind : ∀ {γ δ : Type} (x : m γ) (g : γ → m δ), φ (x >>= g) = φ x >>= fun c => φ (g c))
    (perm : S12 → m S12) (P : Prog α) :
    φ (P.runWith perm) = P.runWith (fun s => φ (perm s)) := by
  induction P with
  | pure a => exact hpure a
  | call s k ih => simp only [runWith_call, hbind, ih]

/-- Against a plain function (`m := Id`): `P.eval f`. -/
abbrev eval (f : S12 → S12) (P : Prog α) : α := P.runWith (m := Id) f

@[simp] theorem eval_pure (f : S12 → S12) (a : α) : (Pure.pure a : Prog α).eval f = a := rfl

@[simp] theorem eval_call (f : S12 → S12) (s : S12) (k : S12 → Prog α) :
    (Prog.call s k).eval f = (k (f s)).eval f := rfl

@[simp] theorem eval_bind (f : S12 → S12) (P : Prog α) (g : α → Prog β) :
    (P >>= g).eval f = (g (P.eval f)).eval f := runWith_bind (m := Id) f P g

@[simp] theorem eval_perm (f : S12 → S12) (s : S12) : (Prog.perm s).eval f = f s := rfl

end Prog

/-! ## Words and states -/

@[simp] theorem S12.toSt_ofSt (y : St12) : (S12.ofSt y).toSt = y := by
  funext i
  fin_cases i <;> simp [S12.toSt, S12.ofSt, S12.get]

theorem liftPerm12_apply (π : Equiv.Perm St12) (s : S12) :
    liftPerm12 π s = S12.ofSt (π s.toSt) := rfl

@[simp] theorem toSt_liftPerm12 (π : Equiv.Perm St12) (s : S12) :
    (liftPerm12 π s).toSt = π s.toSt := by
  simp [liftPerm12_apply]

/-! ## The oracle -/

/-- An oracle call is a single forward query. -/
theorem oraclePerm12_eq (s : S12) :
    oraclePerm12 s = OracleComp.query (.fwd s.toSt) fun y => OracleComp.pure (S12.ofSt y) := rfl

@[simp] theorem run_oraclePerm12 (π : Equiv.Perm St12) (s : S12) :
    (oraclePerm12 s).run π = liftPerm12 π s := rfl

/-- **Running against the oracle `π` is running against `liftPerm12 π`.** -/
theorem Prog.run_runWith_oracle {α : Type} (π : Equiv.Perm St12) (P : Prog α) :
    (P.runWith oraclePerm12).run π = P.eval (liftPerm12 π) := by
  induction P with
  | pure a => rfl
  | call s k ih => exact ih (liftPerm12 π s)

/-- **The sharded verifier against the oracle `π`** is the verifier against `liftPerm12 π`. -/
theorem verifySharded_run (π : Equiv.Perm St12) (cnfText : String) (certBytes : ByteArray) :
    (verifySharded oraclePerm12 cnfText certBytes).run π =
      verifySharded (m := Id) (liftPerm12 π) cnfText certBytes :=
  Prog.run_runWith_oracle π _

/-- **The experiment's result**: the sharded verifier, against `liftPerm12 π`, on the
certificate the prover outputs against `π`. -/
theorem experimentV4_run (A : OracleComp St12 ByteArray) (cnfText : String)
    (π : Equiv.Perm St12) :
    (experimentV4 A cnfText).run π =
      verifySharded (m := Id) (liftPerm12 π) cnfText (A.run π) := by
  rw [← verifySharded_run]
  show (A.bind (verifySharded oraclePerm12 cnfText)).run π = _
  induction A with
  | pure a => rfl
  | query q k ih => exact ih _

end Verifier.V4
