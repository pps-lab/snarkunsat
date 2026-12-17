import Verifier.V4.Proof.Exec.Prog
import Verifier.Proof.IPM.Basic

/-!
# Logging semantics of width-12 programs

The v4 analogue of `Proof/Exec/Log.lean`: which permutation calls a program makes.

* `logPerm12 f`: the permutation `f` in `StateM (List (S12 × S12))`, logging every call;
* `Prog.log f P`: the calls `P` makes against `f`, in order, each with its answer;
* `runWith_logPerm12`: the logged run returns `P.eval f` and appends `P.log f`; `log_bind`
  splits the log of a sequence;
* `trace_runWith_oracle`: the oracle's trace of `P` is `P.log (liftPerm12 π)` read as forward
  queries on the denoted states (`logEntry12`);
* `trace_experimentV4`: the experiment's trace is the prover's queries, then the sharded
  verifier's calls.
-/

namespace Verifier.V4

open OracleComp

/-- The permutation `f`, logging every call `(input, output)`. -/
def logPerm12 (f : S12 → S12) (s : S12) : StateM (List (S12 × S12)) S12 := do
  modify (· ++ [(s, f s)])
  pure (f s)

/-- The calls `P` makes when its calls are answered by `f`, in order, each with its answer. -/
def Prog.log {α : Type} (f : S12 → S12) : Prog α → List (S12 × S12)
  | .pure _ => []
  | .call s k => (s, f s) :: log f (k (f s))

/-- A logged call read as the oracle's trace entry: a forward query on the denoted state, and
the denoted answer. -/
def logEntry12 (e : S12 × S12) : Query St12 × St12 := (.fwd e.1.toSt, e.2.toSt)

namespace Prog

variable {α β : Type}

@[simp] theorem log_pure (f : S12 → S12) (a : α) : (Pure.pure a : Prog α).log f = [] := rfl

@[simp] theorem log_call (f : S12 → S12) (s : S12) (k : S12 → Prog α) :
    (Prog.call s k).log f = (s, f s) :: (k (f s)).log f := rfl

@[simp] theorem log_perm (f : S12 → S12) (s : S12) : (Prog.perm s).log f = [(s, f s)] := rfl

/-- The log of a sequence: the first part's, then the second's. -/
theorem log_bind (f : S12 → S12) (P : Prog α) (g : α → Prog β) :
    (P >>= g).log f = P.log f ++ (g (P.eval f)).log f := by
  induction P with
  | pure a => rfl
  | call s k ih => exact congrArg ((s, f s) :: ·) (ih (f s))

/-- Every logged call is answered by `f`. -/
theorem snd_eq_of_mem_log (f : S12 → S12) (P : Prog α) {e : S12 × S12} (he : e ∈ P.log f) :
    e.2 = f e.1 := by
  induction P with
  | pure a => simp [Prog.log] at he
  | call s k ih =>
    rcases List.mem_cons.mp he with h | h
    · subst h; rfl
    · exact ih _ h

/-- **The logged run**: the result is the plain run's, and the log grows by `P.log f`. -/
theorem runWith_logPerm12 (f : S12 → S12) (P : Prog α) (l : List (S12 × S12)) :
    (P.runWith (logPerm12 f)).run l = (P.eval f, l ++ P.log f) := by
  induction P generalizing l with
  | pure a =>
    simp only [runWith_pure', Prog.log, List.append_nil]
    rfl
  | call s k ih =>
    simp only [runWith_call, logPerm12, bind_assoc, pure_bind, StateT.run_bind,
      StateT.run_modify, ih, log_call, List.append_assoc, List.singleton_append]
    rfl

/-- **The oracle's trace is the log**. -/
theorem trace_runWith_oracle (π : Equiv.Perm St12) (P : Prog α) :
    (P.runWith oraclePerm12).trace π = (P.log (liftPerm12 π)).map logEntry12 := by
  induction P with
  | pure a => rfl
  | call s k ih =>
    show (OracleComp.query (.fwd s.toSt) fun y =>
      (k (S12.ofSt y)).runWith oraclePerm12).trace π = _
    simp only [OracleComp.trace, OracleComp.answer, log_call, List.map_cons, logEntry12,
      toSt_liftPerm12]
    exact congrArg _ (ih (liftPerm12 π s))

end Prog

/-- **The experiment's trace**: the prover's queries, then the sharded verifier's calls
(forward queries, the log of the verifier against `liftPerm12 π` on the prover's
certificate). -/
theorem trace_experimentV4 (A : OracleComp St12 ByteArray) (cnfText : String)
    (π : Equiv.Perm St12) :
    (experimentV4 A cnfText).trace π =
      A.trace π ++ ((verifyShardedProg cnfText (A.run π)).log (liftPerm12 π)).map logEntry12 := by
  rw [← Prog.trace_runWith_oracle]
  show (A.bind (verifySharded oraclePerm12 cnfText)).trace π = _
  induction A with
  | pure a => rfl
  | query q k ih => exact congrArg _ (ih _)

/-- A logged call's trace entry reveals the edge `(s.toSt, π s.toSt)`. -/
theorem logEntry12_edge (π : Equiv.Perm St12) (s : S12) :
    logEntry12 (s, liftPerm12 π s) = (.fwd s.toSt, π s.toSt) := by
  simp [logEntry12]

/-- The cheating probability of `A`, as a fraction of permutations (`probPerm`): the
experiment accepts. -/
noncomputable def cheatProbV4 (A : OracleComp St12 ByteArray) (cnfText : String) : ℚ :=
  probPerm fun π => (experimentV4 A cnfText).run π = true

end Verifier.V4
