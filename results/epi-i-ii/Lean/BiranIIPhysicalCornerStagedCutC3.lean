import BiranIIPhysicalCornerStagedCutC2

/-! Fix δ with E ≤ D and r(δ) ≠ 0 for the chosen point e and open set D. -/
namespace BiranII.PhysicalCornerStagedRepacking
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false
run_cmd do
  let schema := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact held v4A schema"
  let (actualType,proof) ← liftTermElabM <| proveExactPhysicalCut 11 7 12 9 (some ``BiranII.PhysicalCornerStagedRepacking.actual_physical_corner_affine_own_roster_cut)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalCornerStagedRepacking.actual_physical_corner_principal_inclusion_cut
    levelParams := d.levelParams
    type := actualType
    value := proof })
end BiranII.PhysicalCornerStagedRepacking
