/-
Machine-checks the v4 verifier's audit surface: the *statement* of a headline theorem may
unfold only to definitions in `Verifier/Spec/` and `Verifier/V4/Spec/` (what it claims),
`Verifier/Exec/` and `Verifier/V4/Exec/` (the program it is about), and `Soundness/Model/`
(the LRUP semantics), besides Lean core, Std and Mathlib.

Like `Soundness/V4/Meta/ModelClosure.lean`, with one difference: theorems are not
followed and are allowed anywhere.  A statement can mention a proof only inside an
instance or a definition (e.g. the `Fact` that `goldilocks` is prime, which makes `Fp` a
field); which proof fills it does not change what the statement means, so proof files
may supply it.  Definitions, structures and instances are followed through their types
and their bodies.
-/
import Lean

open Lean Elab Command

namespace Verifier.V4.Meta

private def onSurface (mod : Name) : Bool :=
  (`Verifier.Spec).isPrefixOf mod || (`Verifier.Exec).isPrefixOf mod ||
    (`Verifier.V4.Spec).isPrefixOf mod || (`Verifier.V4.Exec).isPrefixOf mod ||
    (`Soundness.Model).isPrefixOf mod

private def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some idx => (env.allImportedModuleNames[idx.toNat]?).getD `«unknown»
  | none => env.mainModule

/-- Project definitions reachable from the seeds, not entering theorem bodies. -/
private partial def closure (env : Environment) :
    NameSet → List Name → NameSet → NameSet
  | _, [], acc => acc
  | seen, c :: rest, acc =>
    if seen.contains c then closure env seen rest acc
    else
      let seen := seen.insert c
      match env.find? c with
      | none => closure env seen rest acc
      | some ci =>
        let isThm := ci matches .thmInfo _
        let ours := (`Verifier).isPrefixOf c || (`Soundness).isPrefixOf c
        let acc := if ours && !isThm then acc.insert c else acc
        let next := ci.type.getUsedConstants.toList ++
          (if isThm then [] else match ci.value? with
            | some v => v.getUsedConstants.toList
            | none => [])
        closure env seen (next ++ rest) acc

/-- `#specClosureV4 thm`: the statement of `thm` unfolds only to surface definitions. -/
elab "#specClosureV4 " id:ident : command => do
  let env ← getEnv
  let n ← liftCoreM <| Lean.realizeGlobalConstNoOverload id
  let some ci := env.find? n | throwError "unknown constant"
  let cls := closure env {} ci.type.getUsedConstants.toList {}
  let bad := cls.toList.filterMap fun c =>
    let m := moduleOf env c
    if onSurface m then none else some (c, m)
  match bad with
  | [] => logInfo m!"OK — the statement of {n} unfolds only to Spec/, Exec/, V4/Spec/, V4/Exec/ and \
      Model/ definitions ({cls.toList.length})"
  | _ => throwError m!"OUTSIDE the surface in the statement of {n}: {bad}"

end Verifier.V4.Meta
