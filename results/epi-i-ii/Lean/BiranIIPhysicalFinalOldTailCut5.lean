import BiranIIPhysicalFinalOldTailCut4
/-! Exact continuation of the independently elaborated original full
 physical statement, exposing only the same actual old selection
 witnesses or old direction fields in this small stage. Prior
 physical tail E is an actual theorem, not a new hypothesis. -/
namespace BiranII.PhysicalFinalOldTailRepacking
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false
run_cmd do
  let .defnInfo d ← getConstInfo fullCornerSchemaName | throwError "Expected actual original raw schema"
  let (actualType,proof) ← liftTermElabM <| proveExactOldTailCut 0 4 0 6 (some ``BiranII.PhysicalFinalOldTailRepacking.actual_physical_final_old_count_direction_cut)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalFinalOldTailRepacking.actual_physical_final_old_geometry_finite_cut
    levelParams := d.levelParams
    type := actualType
    value := proof })
end BiranII.PhysicalFinalOldTailRepacking
