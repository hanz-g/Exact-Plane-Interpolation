import BiranIIPhysicalCornerStagedCutC

/-! Identify the graph marks and axes on M using the retraction equation r(algebraMap k R z) = z. -/
namespace BiranII.PhysicalCornerStagedRepacking
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false
run_cmd do
  let schema := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact held v4A schema"
  let (actualType,proof) ← liftTermElabM <| proveExactPhysicalCut 6 6 9 6 (some ``BiranII.PhysicalCornerStagedRepacking.actual_physical_corner_marked_principal_cut)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalCornerStagedRepacking.actual_physical_corner_graph_coefficients_cut
    levelParams := d.levelParams
    type := actualType
    value := proof })
end BiranII.PhysicalCornerStagedRepacking
