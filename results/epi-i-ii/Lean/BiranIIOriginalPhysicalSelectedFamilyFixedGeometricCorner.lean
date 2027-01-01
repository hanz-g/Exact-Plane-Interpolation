import BiranIIPhysicalFinalOldTailCut7
import BiranIIPhysicalCornerOldSelectionForFinal

/-! Original full physical theorem, with EXACT same outer quantifiers,
old restriction maps, moved directions, common second family, selected
residue and derived β/γ. The already proven old-selection endpoint
is now fed to the exact seven old-tail kernel continuations, rather
than replaying the full elaborator application. -/
namespace BiranII.PhysicalFinalOldTailRepacking
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false
run_cmd do
  let .defnInfo d ← getConstInfo fullCornerSchemaName | throwError "Expected actual original raw schema"
  let (actualType,proof) ← liftTermElabM <| proveExactFullOriginalPhysicalCorner
    ``BiranII.PhysicalFinalOldTailRepacking.actual_physical_final_old_comparison_maps_cut
    ``BiranII.PhysicalCornerOldSelectionForFinal.actual_physical_corner_old_selection_for_final
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalPhysicalSelectedFamilyFixedGeometricCorner.actual_original_physical_selected_family_fixed_geometric_corner
    levelParams := d.levelParams
    type := actualType
    value := proof })
end BiranII.PhysicalFinalOldTailRepacking
