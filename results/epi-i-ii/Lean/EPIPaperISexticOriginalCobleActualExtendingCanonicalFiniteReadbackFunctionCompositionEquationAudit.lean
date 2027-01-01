import EPIPaperISexticOriginalCobleActualExtendingCanonicalFiniteReadbackFunction
import Lean.Meta.Tactic.Delta
import Lean.Util.FindExpr
import Lean.Util.FoldConsts
import Lean.Elab.Command

/-! An independent definitional equation audit. Lean's pinned
mkSimpleEqThm creates the ordinary eq_def using a kernel-checked
reflexivity proof. The checks below inspect its actual equation type,
not a re-elaborated large native term. -/
noncomputable section
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

private def checkedLocalDeltaName (n : Name) : Bool :=
  n.toString.startsWith "_private.EPIPaperISexticOriginalCobleActualExtendingCanonicalFiniteReadbackFunction."

set_option linter.defProp false in
def literal_actual_extending_readback_composition_equation := @originalCobleActualExtendingCanonicalFiniteReadbackFunction.eq_def

run_cmd
  liftTermElabM do
    let info ← getConstInfo ``literal_actual_extending_readback_composition_equation
    forallTelescope info.type fun xs prop => do
      let some (_, lhs, rhs) := (← whnf prop).eq? |
        throwError "expected a literal equation"
      unless lhs.getAppFn.isConstOf ``originalCobleActualExtendingCanonicalFiniteReadbackFunction && lhs.getAppArgs == xs &&
          (xs.size == 6 || xs.size == 7) do
        throwError "wrong actual extending-readback lhs"
      let ps := xs.extract 0 6
      let isW (e : Expr) := e.getAppFn.isConstOf ``originalCobleActualWCanonicalFiniteReadbackFunction && e.getAppArgs == ps
      let isA (e : Expr) := e.getAppFn.isConstOf ``originalCobleActualExtendingToWRestrictionFunction && e.getAppArgs == ps
      let ar := rhs.getAppArgs
      if rhs.getAppFn.isConstOf ``Function.comp then
        let k := if xs.size == 7 then 3 else 2
        unless ar.size ≥ k && isW ar[ar.size-k]! && isA ar[ar.size-k+1]! do
          throwError "wrong literal order of actual coefficient and restriction"
        if xs.size == 7 then
          unless ar.back! == xs.back! do
            throwError "wrong extending representative"
      else
        unless xs.size == 7 && rhs.getAppFn.isConstOf ``originalCobleActualWCanonicalFiniteReadbackFunction &&
            ar.extract 0 6 == ps && ar.size == 7 &&
            ar.back!.getAppFn.isConstOf ``originalCobleActualExtendingToWRestrictionFunction &&
            ar.back!.getAppArgs == xs do
          throwError "not the literal original coefficient of the actual restriction"

end EPIPaperISexticProj.E0AlgebraicSpecialization
