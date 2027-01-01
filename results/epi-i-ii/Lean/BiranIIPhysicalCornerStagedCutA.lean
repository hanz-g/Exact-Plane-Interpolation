import BiranIIPhysicalCornerStagedRepacking

/-! Reassemble the five conditions on properness and flatness for the fixed residue and open
set, and apply the local conclusion. -/
namespace BiranII.PhysicalCornerStagedRepacking
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false
run_cmd do
  let schema := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact held v4A schema"
  let (actualType,proof) ← liftTermElabM <| proveExactPhysicalCut 22 14 27 14 none
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalCornerStagedRepacking.actual_physical_corner_selected_parameter_cut
    levelParams := d.levelParams
    type := actualType
    value := proof })
end BiranII.PhysicalCornerStagedRepacking
