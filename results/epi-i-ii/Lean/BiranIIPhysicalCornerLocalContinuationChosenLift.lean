import BiranIIPhysicalCornerLocalContinuationChosenLiftSchema
import BiranIIPhysicalCornerLocalContinuation
import BiranIIOriginalSelectedCornerTransportOnGivenLift
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Actual D producer alignment, checked against the separately elaborated
literal original chosen-lift proposition. The existing actual local
continuation already supplies all graph/cut/rank operands. Reconstruct
only its hAll from the packet's chosen actual lift and integral/off row;
then use the actual full residual transport to preserve this same lift.
No numeric calculation, whole physical existential, or terminal proof. -/
namespace BiranII.PhysicalCornerLocalContinuationChosenLift
open Lean Lean.Meta Lean.Elab Command
open BiranII.PhysicalCornerLocalContinuationSchema
open BiranII.PhysicalCornerLocalContinuationChosenLiftSchema
set_option autoImplicit false

private def originalHAllFromChosen (hAll vE hvE hSelected : Expr) : MetaM Expr := do
  forallTelescopeReducing (← inferType hAll) fun is result => do
    let result := (← whnf result).consumeMData
    unless is.size == 1 && result.getAppFn.isConstOf ``Exists do
      throwError "Expected one exact per-label selected existential: {is.size} binders, head {result.getAppFn.constName?}"
    let eArgs := result.getAppArgs
    let .lam _ _ body _ := eArgs[1]!.consumeMData
      | throwError "Expected original selected witness binder"
    let v := mkApp vE is[0]!
    let a ← whnf (body.instantiate1 v)
    unless a.getAppFn.isConstOf ``And do
      throwError "Expected original vertical-cut equation and integral/off row"
    let aa := a.getAppArgs
    let hp := mkAppN (mkConst ``And.intro)
      #[aa[0]!,aa[1]!,mkApp hvE is[0]!,mkApp hSelected is[0]!]
    let he := mkAppN (mkConst ``Exists.intro result.getAppFn.constLevels!)
      #[eArgs[0]!,eArgs[1]!,v,hp]
    mkLambdaFVars is he

private def originalContinuationProof (xs : Array Expr) (hAll : Expr) : MetaM Expr := do
  let nm := ``BiranII.PhysicalCornerLocalContinuation.actual_physical_corner_local_continuation
  let ci ← getConstInfo nm
  let mut args : Array Expr := #[]
  for x in xs do
    let d ← x.fvarId!.getDecl
    unless d.isLet true do
      args := args.push x
  pure (mkAppN (mkConst nm (ci.levelParams.map Level.param)) (args.push hAll))

/-- The coordinates let inside the exact original D residual is independent
of the selected lift. Read the literal actual local let, refusing escape
of any intermediate dependent local scheme or line. -/
private partial def actualCoordsValue (raw : Expr) (opened : Array Expr := #[]) : MetaM Expr := do
  match raw.consumeMData with
  | .letE n ty val body _ =>
    if n.eraseMacroScopes == `coords then
      unless opened.all (fun x => !val.containsFVar x.fvarId!) do
        throwError "Original moved coordinates unexpectedly depend on selected local schemes"
      pure val
    else
      withLetDecl n ty val fun x => actualCoordsValue (body.instantiate1 x) (opened.push x)
  | _ => throwError "Missing exact original moved coordinates let"

private def transferOuterArg (xs : Array Expr) (coords : Expr) (n : Name) : MetaM Expr := do
  match n.eraseMacroScopes with
  | `R => do
    inferType (← physicalLocalLookup xs `t)
  | `coords0 => physicalLocalLookup xs `coord
  | `hKer0 => physicalLocalLookup xs `hKer
  | `G => do
    let g ← physicalLocalLookup xs `G
    pure (mkProj ``BiranII.OriginalSecondRelativeReesBlowup.GluedSecondRees 0 g)
  | `coords => pure coords
  | m => physicalLocalLookup xs m

private def transferOuter (xs : Array Expr) (coords : Expr) : MetaM Expr := do
  let nm := ``BiranII.OriginalSelectedCornerTransportOnGivenLift.actual_original_selected_corner_transport_on_given_lift
  let ci ← getConstInfo nm
  let con := mkConst nm (ci.levelParams.map Level.param)
  let raw ← inferType con
  let mut ty := raw
  let mut args : Array Expr := #[]
  while ty.consumeMData.isForall do
    let .forallE n dom body bi := ty.consumeMData
      | throwError "Expected actual D result transport outer forall"
    let arg ← if bi == .instImplicit then synthInstance dom else transferOuterArg xs coords n
    args := args.push arg
    ty := body.instantiate1 arg
  pure (mkAppN con args)

run_cmd do
  let schema := ``BiranII.PhysicalCornerLocalContinuationChosenLiftSchema.actual_physical_corner_local_continuation_chosen_lift_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected checked chosen-lift original proposition"
  let proof ← liftTermElabM <| withExactChosenPhysicalContinuation fun xs oldAll vE hvE hSelected raw => do
    let all ← originalHAllFromChosen oldAll vE hvE hSelected
    let hD ← originalContinuationProof xs all
    let coords ← actualCoordsValue raw
    let tr ← transferOuter xs coords
    let term := mkAppN tr #[← physicalLocalLookup xs `J,← physicalLocalLookup xs `α,
      vE,hvE,← physicalLocalLookup xs `bV,hD]
    let term ← instantiateMVars term
    if term.hasMVar || term.containsFVar oldAll.fvarId! then
      throwError "Actual fixed-lift continuation has escaped metavariables or old hAll"
    mkLambdaFVars (xs ++ #[vE,hvE,hSelected]) term (generalizeNondepLet := false)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalCornerLocalContinuationChosenLift.actual_physical_corner_local_continuation_chosen_lift
    levelParams := d.levelParams
    type := d.value
    value := proof })

end BiranII.PhysicalCornerLocalContinuationChosenLift
