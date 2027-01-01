import BiranIIPhysicalCornerLocalContinuationChosenLiftIndependentStatement
import BiranIIPhysicalCornerLocalContinuationChosenLift
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Actual kernel comparison of the independent original local
chosen-lift statement and the held checked D-producer alignment proof.
No argument elaboration or proof replay. -/
namespace BiranII.PhysicalCornerLocalContinuationChosenLift.Literal
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

run_cmd do
  let independent := ``BiranII.PhysicalCornerLocalContinuationChosenLift.Literal.literal_physical_corner_local_continuation_chosen_lift_statement
  let held := ``BiranII.PhysicalCornerLocalContinuationChosenLift.actual_physical_corner_local_continuation_chosen_lift
  let .defnInfo d ← getConstInfo independent | throwError "Expected independently elaborated original local chosen-lift proposition"
  let c ← getConstInfo held
  unless c.levelParams.length == d.levelParams.length &&
      c.levelParams.all (fun n => d.levelParams.contains n) do
    throwError "Independent literal universe parameters differ from held original"
  let proof := mkConst held (c.levelParams.map Level.param)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalCornerLocalContinuationChosenLift.Literal.literal_actual_physical_corner_local_continuation_chosen_lift
    levelParams := d.levelParams
    type := d.value
    value := proof })

end BiranII.PhysicalCornerLocalContinuationChosenLift.Literal
