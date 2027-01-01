import EPIPaperISexticOriginalCobleActualExtendingResidueRawRange
import Lean.Elab.Command
import Lean.Util.FindExpr
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
run_cmd
  liftTermElabM do
    let n := ``original_Coble_actual_extending_residue_raw_range
    let info ← getConstInfo n
    forallTelescope info.type fun xs prop => do
      unless xs.size==9 && prop.getAppFn.isConstOf ``Membership.mem do
        throwError "wrong original weighted representative telescope"
      let args := prop.getAppArgs
      let S := args[args.size-2]!
      let q := args.back!
      unless S.getAppFn.isConstOf ``OriginalCobleOldWeightedPolynomialSpace &&
          S.getAppArgs.back! == xs[5]! && xs[6]!.occurs S &&
          xs[4]!.occurs S do throwError "wrong actual old weighted space h,d/6,t"
      unless (Lean.Expr.find? (fun e =>
        e.getAppFn.isConstOf ``originalCobleActualExtendingResiduePolynomialLinear) q).isSome &&
        (Lean.Expr.find? (fun e =>
          e.getAppFn.isConstOf ``Submodule.Quotient.mk && e.isApp &&
          e.getAppArgs.back! == xs[8]!) q).isSome do
        throwError "not the actual original residue polynomial on the same representative"
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_original_Coble_actual_extending_residue_raw_range
      levelParams := info.levelParams
      type := info.type
      value := mkConst n (info.levelParams.map Level.param)
    })
end EPIPaperISexticProj.E0AlgebraicSpecialization
