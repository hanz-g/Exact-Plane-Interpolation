import BiranIIPhysicalCornerStagedCutD

/-! Apply the proper flat family to the cut D, preserving the witnesses for both the old and the selected marks. -/
namespace BiranII.PhysicalCornerStagedRepacking
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false
run_cmd do
  let schema := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact held v4A schema"
  let (actualType,proof) ← liftTermElabM <| proveExactPhysicalTailFromCut ``BiranII.PhysicalCornerStagedRepacking.actual_physical_corner_family_first_block_cut
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail
    levelParams := d.levelParams
    type := actualType
    value := proof })
end BiranII.PhysicalCornerStagedRepacking
