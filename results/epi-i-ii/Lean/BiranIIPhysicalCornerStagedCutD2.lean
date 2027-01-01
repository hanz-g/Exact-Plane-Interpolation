import BiranIIPhysicalCornerStagedCutD1

/-! Keep the étale map, left regularity of t and evaluation of β ≫ r at zero on the same marked family. -/
namespace BiranII.PhysicalCornerStagedRepacking
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false
run_cmd do
  let schema := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact held v4A schema"
  let (actualType,proof) ← liftTermElabM <| proveExactPhysicalCut 3 6 6 6 (some ``BiranII.PhysicalCornerStagedRepacking.actual_physical_corner_graph_coefficients_cut)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalCornerStagedRepacking.actual_physical_corner_etale_regular_residue_cut
    levelParams := d.levelParams
    type := actualType
    value := proof })
end BiranII.PhysicalCornerStagedRepacking
