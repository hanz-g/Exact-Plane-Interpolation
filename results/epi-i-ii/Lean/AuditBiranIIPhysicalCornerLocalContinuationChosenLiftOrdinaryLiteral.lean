import BiranIIPhysicalCornerLocalContinuationChosenLiftOrdinary
import AuditBiranIIOriginalSecondSelectedCentralFixedOuterOrdinaryDerivedCornerLiteral
import AuditBiranIINativeFixedOrdinaryLayerRosterTransportLiteral
import Lean.Elab.Command
import Lean.Meta.AppBuilder

namespace BiranII.PhysicalCornerLocalContinuationChosenLiftOrdinary.Literal
open Lean Lean.Meta Lean.Elab Command
open BiranII.PhysicalCornerLocalContinuationSchema
open BiranII.PhysicalCornerLocalContinuationChosenLiftSchema
open BiranII.PhysicalCornerLocalContinuationChosenLiftOrdinary
set_option autoImplicit false

set_option maxRecDepth 4096 in
run_cmd do
  let .defnInfo d ← getConstInfo ``BiranII.PhysicalCornerLocalContinuationChosenLiftSchema.actual_physical_corner_local_continuation_chosen_lift_statement
    | throwError "Expected independently checked original actual chosen D proposition"
  let ty ← liftTermElabM <| withExactChosenPhysicalContinuation fun xs _ vE hvE hSel raw => do
    let (r,_) ← physicalGivenOrdinaryRoster xs vE hvE ``BiranII.OriginalSecondSelectedCentralFixedOuterOrdinaryDerivedCorner.Literal.literal_actual_original_second_selected_central_fixed_outer_ordinary_derived_corner ``BiranII.NativeFixedOrdinaryLayerRosterTransport.Literal.LiteralNativeFixedOrdinaryLayerRosterOnActualMaps
    mkForallFVars (xs ++ #[vE,hvE,hSel]) (mkAppN (mkConst ``And) #[raw,r])
      (usedLetOnly := false) (generalizeNondepLet := false)
  let p := mkConst ``BiranII.PhysicalCornerLocalContinuationChosenLiftOrdinary.actual_physical_corner_local_continuation_chosen_lift_ordinary (d.levelParams.map Level.param)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalCornerLocalContinuationChosenLiftOrdinary.Literal.literal_actual_physical_corner_local_continuation_chosen_lift_ordinary
    levelParams := d.levelParams, type := ty, value := p })
end BiranII.PhysicalCornerLocalContinuationChosenLiftOrdinary.Literal
