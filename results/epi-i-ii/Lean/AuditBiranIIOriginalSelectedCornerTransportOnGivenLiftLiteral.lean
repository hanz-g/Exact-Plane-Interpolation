import BiranIIOriginalSelectedCornerTransportOnGivenLiftLiteralStatement
import BiranIIOriginalSelectedCornerTransportOnGivenLift
import Lean.Elab.Command
import Lean.Meta.AppBuilder

namespace BiranII.OriginalSelectedCornerTransportOnGivenLift.Literal
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

run_cmd do
  let independent := ``BiranII.OriginalSelectedCornerTransportOnGivenLift.Literal.literal_original_selected_corner_transport_on_given_lift_statement
  let held := ``BiranII.OriginalSelectedCornerTransportOnGivenLift.actual_original_selected_corner_transport_on_given_lift
  let .defnInfo d ← getConstInfo independent | throwError "Expected the independently elaborated full literal proposition"
  let c ← getConstInfo held
  unless c.levelParams.length == d.levelParams.length &&
      c.levelParams.all (fun n => d.levelParams.contains n) do
    throwError "Independent literal universe parameters differ from held original"
  let literalType ← liftTermElabM do
    forallTelescope d.type fun xs _ =>
      mkForallFVars xs (d.value.beta xs)
  let proof := mkConst held (c.levelParams.map Level.param)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSelectedCornerTransportOnGivenLift.Literal.literal_actual_original_selected_corner_transport_on_given_lift
    levelParams := d.levelParams
    type := literalType
    value := proof })

end BiranII.OriginalSelectedCornerTransportOnGivenLift.Literal
