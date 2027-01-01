import BiranIIOriginalSelectedCornerNumbersOnSameVerticalLift
import BiranIIOriginalSelectedCornerNumbersOnSameVerticalLiftLiteralStatement
import Lean.Elab.Command

open Lean Lean.Meta Lean.Elab Command

/- Reuse the separately elaborated proposition, whose source does not import
the proof. The kernel checks the original constant against that full type. -/
set_option maxRecDepth 4096 in
run_cmd do
  let .defnInfo d ← getConstInfo ``BiranII.OriginalSelectedCornerNumbersOnSameVerticalLift.Literal.literal_original_selected_corner_numbers_on_same_vertical_lift_statement
    | throwError "Missing independent corner statement"
  let n := ``BiranII.OriginalSelectedCornerNumbersOnSameVerticalLift.actual_original_selected_corner_numbers_on_same_vertical_lift
  let c ← getConstInfo n
  unless c.levelParams.length == d.levelParams.length &&
      c.levelParams.all d.levelParams.contains do
    throwError "Corner universes differ"
  let ty ← liftTermElabM do
    forallTelescope d.type fun xs body => do
      unless body.isProp do throwError "Expected a proposition"
      mkForallFVars xs (d.value.beta xs)
  unless !ty.hasLooseBVars && !ty.hasFVar && !ty.hasMVar do
    throwError "Open corner statement"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSelectedCornerNumbersOnSameVerticalLift.Literal.literal_actual_original_selected_corner_numbers_on_same_vertical_lift
    levelParams := d.levelParams, type := ty, value := Lean.mkConst n (c.levelParams.map Level.param) })
