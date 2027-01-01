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

open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev checkedOriginalOrderedClosedPullback (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] :=
  Scheme.Modules.pullback
      (originalCobleDVRSecondCentralToGlobal K (originalCobleDVRActualEulerCechArc K)) ⋙
    Scheme.Modules.pullback
      (originalCobleDVRSecondGlobalWToCentral K (originalCobleDVRActualEulerCechArc K))

set_option linter.defProp false in
def literal_actual_extending_W_restriction_equation := @originalCobleActualExtendingToWRestrictionFunction.eq_def

run_cmd
  liftTermElabM do
    let info ← getConstInfo ``literal_actual_extending_W_restriction_equation
    forallTelescope info.type fun xs prop => do
      let some (_, lhs, rhs) := (← whnf prop).eq? |
        throwError "expected a literal equation"
      unless lhs.getAppFn.isConstOf ``originalCobleActualExtendingToWRestrictionFunction && lhs.getAppArgs == xs && xs.size == 7 do
        throwError "wrong actual extending-to-W restriction lhs"
      unless rhs.getAppFn.isConstOf ``CategoryTheory.Functor.map &&
          rhs.getAppArgs.back! == xs.back! do
        throwError "not the actual functor map of the same native Hom"
      let ar := rhs.getAppArgs
      let expected := mkAppN
        (mkConst ``checkedOriginalOrderedClosedPullback (info.levelParams.map Level.param))
        (xs.extract 0 4)
      unless (← isDefEq ar[ar.size-4]! expected) do
        throwError "not the exact ordered pair of original actual closed pullback functors"

end EPIPaperISexticProj.E0AlgebraicSpecialization
