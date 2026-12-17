/-
Machine-checks the audit surface of the sharded theorem: its statement must unfold only
to constants defined under `Soundness/V4/Model/` or `Soundness/Model/` (the field,
formulas, `Unsat` and the LRUP certificate vocabulary).

Seeding from a theorem's *type* rather than its value is the crux: the proof may use
anything; only the statement is constrained.
-/
import Lean

open Lean Elab Command

namespace Soundness.V4.Meta

/-- All `Soundness` constants reachable from a seed, through both types and values. -/
private partial def closureAux (env : Environment) :
    NameSet → List Name → NameSet → NameSet
  | _, [], acc => acc
  | seen, c :: rest, acc =>
    if seen.contains c then closureAux env seen rest acc
    else
      let seen := seen.insert c
      let acc := if (`Soundness).isPrefixOf c then acc.insert c else acc
      match env.find? c with
      | none => closureAux env seen rest acc
      | some ci =>
        let next := ci.type.getUsedConstants.toList
          ++ (match ci.value? with | some v => v.getUsedConstants.toList | none => [])
        closureAux env seen (next ++ rest) acc

/-- Which module defines a constant (see `Soundness.Meta.moduleOf`). -/
private def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some idx => (env.allImportedModuleNames[idx.toNat]?).getD `«unknown»
  | none => env.mainModule

/-- The modules a v4 statement may unfold to. -/
private def allowed (mod : Name) : Bool :=
  (`Soundness.V4.Model).isPrefixOf mod || (`Soundness.Model).isPrefixOf mod

/-- Constants not defined under an allowed module, paired with the module defining them. -/
private def outsideModel (env : Environment) (cls : NameSet) : List (Name × Name) :=
  cls.toList.filterMap fun c =>
    let mod := moduleOf env c
    if allowed mod then none else some (c, mod)

/-- Seeded from a definition's own body — use this on the read-off. -/
elab "#v4ModelClosure " id:ident : command => do
  let env ← getEnv
  let n ← liftCoreM <| Lean.realizeGlobalConstNoOverload id
  let cls := (closureAux env {} [n] {}).erase n
  match outsideModel env cls with
  | [] => logInfo m!"OK — closure of {n} is defined entirely under V4/Model/ and Model/ \
      ({cls.toList.length})"
  | bad => throwError m!"OUTSIDE V4/Model/ and Model/ in closure of {n}: {bad}"

/-- Seeded from a theorem's *type*, so the statement — not the proof — unfolds. -/
elab "#v4ModelClosureOfType " id:ident : command => do
  let env ← getEnv
  let some ci := env.find? (← liftCoreM <| Lean.realizeGlobalConstNoOverload id)
    | throwError "unknown constant"
  let cls := closureAux env {} ci.type.getUsedConstants.toList {}
  match outsideModel env cls with
  | [] => logInfo m!"OK — the STATEMENT is defined entirely under V4/Model/ and Model/ \
      ({cls.toList.length})"
  | bad => throwError m!"OUTSIDE V4/Model/ and Model/ in the statement: {bad}"

end Soundness.V4.Meta
