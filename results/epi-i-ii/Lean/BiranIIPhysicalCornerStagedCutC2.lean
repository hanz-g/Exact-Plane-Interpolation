import BiranIIPhysicalCornerStagedCutC1

/-! Use the affine witness hAff and labels V' on E with the same δ, hED and hδ. -/
namespace BiranII.PhysicalCornerStagedRepacking
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false
run_cmd do
  let schema := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact held v4A schema"
  let (actualType,proof) ← liftTermElabM <| proveExactPhysicalCut 12 9 12 11 (some ``BiranII.PhysicalCornerStagedRepacking.actual_physical_corner_own_proof_witnesses_cut)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalCornerStagedRepacking.actual_physical_corner_affine_own_roster_cut
    levelParams := d.levelParams
    type := actualType
    value := proof })
end BiranII.PhysicalCornerStagedRepacking
