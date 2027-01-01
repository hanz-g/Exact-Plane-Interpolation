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

open OriginalWNativeHomGeometry

universe u
private def checkedOriginalFiniteCell : Cell.{u} := (ULift.up 1, ULift.up 0)

set_option linter.defProp false in
def literal_actual_W_finite_readback_equation := @originalCobleActualWCanonicalFiniteReadbackFunction.eq_def

run_cmd
  liftTermElabM do
    let info ← getConstInfo ``literal_actual_W_finite_readback_equation
    forallTelescope info.type fun xs prop => do
      let some (_, lhs, rhs) := (← whnf prop).eq? |
        throwError "expected a literal equation"
      unless lhs.getAppFn.isConstOf ``originalCobleActualWCanonicalFiniteReadbackFunction && lhs.getAppArgs == xs && xs.size == 7 do
        throwError "wrong original W readback lhs"
      let some raw := Lean.Expr.find? (fun e =>
        e.getAppFn.isConstOf ``originalCobleActualWPolynomialReadback && e.getAppNumArgs == 8) rhs |
        throwError "missing exact original raw native polynomial readback"
      let rawArgs := raw.getAppArgs
      unless rawArgs[0]! == xs[0]! && rawArgs[1]! == xs[1]! && rawArgs[2]! == xs[2]! &&
          rawArgs[3]! == xs[3]! && rawArgs[5]! == xs[4]! && rawArgs[6]! == xs[5]! do
        throwError "wrong K, actual instances, d or t in raw readback"
      let expectedArc := mkAppN
        (mkConst ``originalCobleDVRActualEulerCechArc (info.levelParams.map Level.param))
        (xs.extract 0 4)
      unless (← isDefEq rawArgs[4]! expectedArc) do
        throwError "wrong actual original Coble arc"
      let C := rawArgs[7]!
      unless C.getAppFn.isConstOf ``originalCobleWCanonicalActualFramedPolynomialCell &&
          C.getAppNumArgs == 7 do
        throwError "wrong canonical original framed polynomial cell"
      let cs := C.getAppArgs
      unless cs[0]! == xs[0]! && cs[1]! == xs[1]! && cs[2]! == xs[2]! &&
          cs[3]! == xs[3]! && cs[4]! == xs[4]! && cs[5]! == xs[5]! do
        throwError "wrong parameters of actual finite framed cell"
      let finite ← mkConstWithFreshMVarLevels ``checkedOriginalFiniteCell
      unless (← isDefEq cs[6]! finite) do
        throwError "the actual finite cell is not literal (1,0)"
      unless rhs.getAppArgs.back! == xs.back! do
        throwError "wrong actual W Hom representative"

end EPIPaperISexticProj.E0AlgebraicSpecialization
