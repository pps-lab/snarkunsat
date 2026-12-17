import Verifier.Exec.Verify

/-!
# Running a permutation-calling program

`Prog α` (`Exec/Poseidon2.lean`) is the free monad of the permutation call; `runWith perm`
interprets it in a monad `m`.  This file proves:

* `Prog` is a lawful monad; `runWith` is a monad morphism (`runWith_pure`, `runWith_bind`, `runWith_perm`), and it
  commutes with every monad morphism `φ : m → n`: `φ (P.runWith perm) = P.runWith (φ ∘ perm)`
  (`runWith_hom`).  This is what lets one program text be read against Poseidon2, a logging
  wrapper or an oracle;
* `verifyWith_eq`: unfolded, `verify perm` is `prepareWith perm`, then `pcsOKWith perm && checks`;
  `verify_eq`: the same against Poseidon2, `prepare`, then `pcsOK && checks`;
* `commitsOK_of_prepareWith`: a run that `prepare` produces, against any permutation, has
  single-root commitments.
-/

namespace Verifier

namespace Prog

variable {m : Type → Type} [Monad m] {α β : Type}

@[simp] theorem runWith_pure (perm : S8 → m S8) (a : α) :
    (Pure.pure a : Prog α).runWith perm = Pure.pure a := rfl

@[simp] theorem runWith_pure' (perm : S8 → m S8) (a : α) :
    (Prog.pure a).runWith perm = Pure.pure a := rfl

@[simp] theorem runWith_call (perm : S8 → m S8) (s : S8) (k : S8 → Prog α) :
    (Prog.call s k).runWith perm = perm s >>= fun y => (k y).runWith perm := rfl

theorem bind_pure' (a : α) (f : α → Prog β) : (Pure.pure a >>= f : Prog β) = f a := rfl

theorem bind_call (s : S8) (k : S8 → Prog α) (f : α → Prog β) :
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
theorem runWith_bind [LawfulMonad m] (perm : S8 → m S8) (P : Prog α) (f : α → Prog β) :
    (P >>= f).runWith perm = P.runWith perm >>= fun a => (f a).runWith perm := by
  induction P with
  | pure a =>
    show (f a).runWith perm = (Pure.pure a : m α) >>= fun a => (f a).runWith perm
    rw [pure_bind]
  | call s k ih =>
    show (Prog.call s fun y => k y >>= f).runWith perm = _
    simp only [runWith_call, ih, bind_assoc]

@[simp] theorem runWith_map [LawfulMonad m] (perm : S8 → m S8) (f : α → β) (P : Prog α) :
    (f <$> P).runWith perm = f <$> P.runWith perm := by
  rw [map_eq_pure_bind, map_eq_pure_bind, runWith_bind]
  rfl

@[simp] theorem runWith_perm [LawfulMonad m] (perm : S8 → m S8) (s : S8) :
    (Prog.perm s).runWith perm = perm s := by
  simp [Prog.perm]

/-- **Running commutes with monad morphisms**: for `φ : m → n` preserving `pure` and `>>=`,
running a program in `m` and mapping by `φ` is running it in `n` against `φ ∘ perm`. -/
theorem runWith_hom {n : Type → Type} [Monad n] (φ : ∀ {γ : Type}, m γ → n γ)
    (hpure : ∀ {γ : Type} (c : γ), φ (Pure.pure c : m γ) = Pure.pure c)
    (hbind : ∀ {γ δ : Type} (x : m γ) (g : γ → m δ), φ (x >>= g) = φ x >>= fun c => φ (g c))
    (perm : S8 → m S8) (P : Prog α) :
    φ (P.runWith perm) = P.runWith (fun s => φ (perm s)) := by
  induction P with
  | pure a => exact hpure a
  | call s k ih => simp only [runWith_call, hbind, ih]

/-- Against a plain function (`m := Id`): `P.eval f`. -/
abbrev eval (f : S8 → S8) (P : Prog α) : α := P.runWith (m := Id) f

@[simp] theorem eval_pure (f : S8 → S8) (a : α) : (Pure.pure a : Prog α).eval f = a := rfl

@[simp] theorem eval_call (f : S8 → S8) (s : S8) (k : S8 → Prog α) :
    (Prog.call s k).eval f = (k (f s)).eval f := rfl

@[simp] theorem eval_bind (f : S8 → S8) (P : Prog α) (g : α → Prog β) :
    (P >>= g).eval f = (g (P.eval f)).eval f := runWith_bind (m := Id) f P g

@[simp] theorem eval_perm (f : S8 → S8) (s : S8) : (Prog.perm s).eval f = f s := rfl

end Prog

/-! ## The verifier -/

theorem prepare_eq_prepareWith : prepare = prepareWith (m := Id) Poseidon2.permute := rfl

theorem Run.pcsOK_eq_pcsOKWith : Run.pcsOK = Run.pcsOKWith (m := Id) Poseidon2.permute := rfl

theorem Run.challengerAtZeta_eq_challengerAtZetaWith :
    Run.challengerAtZeta = Run.challengerAtZetaWith (m := Id) Poseidon2.permute := rfl

/-- `verify` is `prepareWith`, then `pcsOKWith && checks`. -/
theorem verifyWith_eq {m : Type → Type} [Monad m] [LawfulMonad m] (perm : S8 → m S8)
    (cnfText : String) (certBytes : ByteArray) :
    verify perm cnfText certBytes = (do
      match ← prepareWith perm cnfText certBytes with
      | some r => do
        let ok ← r.pcsOKWith perm
        pure (ok && r.checks)
      | none => pure false) := by
  simp only [verify, verifyProg, prepareWith, Prog.runWith_bind]
  congr 1
  funext o
  cases o <;> simp [Run.pcsOKWith]

/-- **`verify` unfolded** (against Poseidon2): `prepare`, then the PCS check and `checks`. -/
theorem verify_eq (cnfText : String) (certBytes : ByteArray) :
    verify (m := Id) Poseidon2.permute cnfText certBytes =
      match prepare cnfText certBytes with
      | some r => r.pcsOK && r.checks
      | none => false := by
  rw [verifyWith_eq]
  rfl

/-! ## What `prepare` guarantees of every run -/

/-- **Every commitment of a prepared run is a single root**, whatever the permutation `f`:
`prepareProg` rejects a certificate failing `commitsOK` before any permutation call. -/
theorem commitsOK_of_prepareWith (f : S8 → S8) {cnfText : String} {certBytes : ByteArray}
    {r : Run} (h : prepareWith (m := Id) f cnfText certBytes = some r) :
    commitsOK r.cert.proof = true := by
  change (prepareProg cnfText certBytes).eval f = some r at h
  simp only [prepareProg] at h
  split at h
  · split at h
    · simp at h
    · split at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i hc
            simp only [Prog.eval_bind, Prog.eval_pure, Option.some.injEq] at h
            subst h
            simpa using hc
      · simp at h
  · simp at h

/-- `commitsOK_of_prepareWith` for the verifier's own permutation. -/
theorem commitsOK_of_prepare {cnfText : String} {certBytes : ByteArray} {r : Run}
    (h : prepare cnfText certBytes = some r) : commitsOK r.cert.proof = true :=
  commitsOK_of_prepareWith Poseidon2.permute h

end Verifier
