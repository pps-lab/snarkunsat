import Verifier.Proof.Exec.Oracle
import Verifier.Proof.IPM.Basic

/-!
# Logging semantics: which permutation calls the verifier makes

The interface for extracting Merkle trees and transcript chains from the oracle's trace.

* `logPerm f`: the permutation `f`, run in `StateM (List (S8 × S8))`, appending every call
  `(input, f input)` to the log.
* `Prog.log f P`: the calls `P` makes against `f`, in order, each with its answer.
* `runWith_logPerm`: the logged run returns the plain result `P.eval f` and appends exactly
  `P.log f`; `log_bind` splits the log of a sequence.
* `trace_runWith_oracle`: the oracle's trace of `P` (`OracleComp.trace`, `Proof/IPM/Basic`)
  is `P.log (liftPerm π)` read as forward queries on the denoted states — every call is a
  forward query, made in the order of the log.
* `trace_verifyWith`, `trace_experiment`: the same for the verifier and the experiment.
-/

namespace Verifier

open OracleComp

/-- The permutation `f`, logging every call `(input, output)`. -/
def logPerm (f : S8 → S8) (s : S8) : StateM (List (S8 × S8)) S8 := do
  modify (· ++ [(s, f s)])
  pure (f s)

/-- The calls `P` makes when its calls are answered by `f`, in order, each with its answer. -/
def Prog.log {α : Type} (f : S8 → S8) : Prog α → List (S8 × S8)
  | .pure _ => []
  | .call s k => (s, f s) :: log f (k (f s))

/-- A logged call read as the oracle's trace entry: a forward query on the denoted state, and
the denoted answer. -/
def logEntry (e : S8 × S8) : Query St × St := (.fwd e.1.toSt, e.2.toSt)

namespace Prog

variable {α β : Type}

@[simp] theorem log_pure (f : S8 → S8) (a : α) : (Pure.pure a : Prog α).log f = [] := rfl

@[simp] theorem log_call (f : S8 → S8) (s : S8) (k : S8 → Prog α) :
    (Prog.call s k).log f = (s, f s) :: (k (f s)).log f := rfl

@[simp] theorem log_perm (f : S8 → S8) (s : S8) : (Prog.perm s).log f = [(s, f s)] := rfl

/-- The log of a sequence: the first part's, then the second's. -/
theorem log_bind (f : S8 → S8) (P : Prog α) (g : α → Prog β) :
    (P >>= g).log f = P.log f ++ (g (P.eval f)).log f := by
  induction P with
  | pure a => rfl
  | call s k ih => exact congrArg ((s, f s) :: ·) (ih (f s))

/-- Every logged call is answered by `f`. -/
theorem snd_eq_of_mem_log (f : S8 → S8) (P : Prog α) {e : S8 × S8} (he : e ∈ P.log f) :
    e.2 = f e.1 := by
  induction P with
  | pure a => simp [Prog.log] at he
  | call s k ih =>
    rcases List.mem_cons.mp he with h | h
    · subst h; rfl
    · exact ih _ h

/-- **The logged run**: the result is the plain run's, and the log grows by `P.log f`. -/
theorem runWith_logPerm (f : S8 → S8) (P : Prog α) (l : List (S8 × S8)) :
    (P.runWith (logPerm f)).run l = (P.eval f, l ++ P.log f) := by
  induction P generalizing l with
  | pure a =>
    simp only [runWith_pure', Prog.log, List.append_nil]
    rfl
  | call s k ih =>
    simp only [runWith_call, logPerm, bind_assoc, pure_bind, StateT.run_bind, StateT.run_modify,
      ih, log_call, List.append_assoc, List.singleton_append]
    rfl

/-- **The oracle's trace is the log**: against `π`, the queries of `P` are its logged calls
against `liftPerm π`, each a forward query on the denoted state. -/
theorem trace_runWith_oracle (π : Equiv.Perm St) (P : Prog α) :
    (P.runWith oraclePerm).trace π = (P.log (liftPerm π)).map logEntry := by
  induction P with
  | pure a => rfl
  | call s k ih =>
    show (OracleComp.query (.fwd s.toSt) fun y => (k (S8.ofSt y)).runWith oraclePerm).trace π = _
    simp only [OracleComp.trace, OracleComp.answer, log_call, List.map_cons, logEntry,
      toSt_liftPerm]
    exact congrArg _ (ih (liftPerm π s))

end Prog

/-! ## The verifier -/

/-- The verifier against a logged `f`: its verdict, and the log of its calls. -/
theorem verifyWith_logPerm (f : S8 → S8) (cnfText : String) (certBytes : ByteArray)
    (l : List (S8 × S8)) :
    (verify (logPerm f) cnfText certBytes).run l =
      (verify (m := Id) f cnfText certBytes, l ++ (verifyProg cnfText certBytes).log f) :=
  Prog.runWith_logPerm f _ l

/-- **The verifier's oracle trace is its log** against `liftPerm π`. -/
theorem trace_verifyWith (π : Equiv.Perm St) (cnfText : String) (certBytes : ByteArray) :
    (verify oraclePerm cnfText certBytes).trace π =
      ((verify (logPerm (liftPerm π)) cnfText certBytes).run []).2.map logEntry := by
  rw [verifyWith_logPerm, List.nil_append]
  exact Prog.trace_runWith_oracle π _

/-- **The experiment's trace**: the prover's queries, then the verifier's calls (forward
queries, the log of the verifier against `liftPerm π` on the prover's certificate). -/
theorem trace_experiment (A : OracleComp St ByteArray) (cnfText : String) (π : Equiv.Perm St) :
    (experiment A cnfText).trace π =
      A.trace π ++ ((verifyProg cnfText (A.run π)).log (liftPerm π)).map logEntry := by
  rw [← Prog.trace_runWith_oracle]
  show (A.bind (verify oraclePerm cnfText)).trace π = _
  induction A with
  | pure a => rfl
  | query q k ih => exact congrArg _ (ih _)

end Verifier

namespace Verifier

/-- The cheating probability of `A`, as a fraction of permutations (`probPerm`): the
experiment accepts. -/
noncomputable def cheatProb (A : OracleComp St ByteArray) (cnfText : String) : ℚ :=
  probPerm fun π => (experiment A cnfText).run π = true

end Verifier
