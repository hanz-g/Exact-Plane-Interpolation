import BiranIIPhysicalCornerStagedCutA

/-! Exact small original physical reassembly block. Fixed actual V',hOwn,hForeign and common affine geometry; repackage actual hCover/hOverlap/hEach/hEtBase/hPointE/hGood and selected α fields; call strict Cut A only. -/
namespace BiranII.PhysicalCornerStagedRepacking
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false
run_cmd do
  let schema := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact held v4A schema"
  let (actualType,proof) ← liftTermElabM <| proveExactPhysicalCut 12 13 22 14 (some ``BiranII.PhysicalCornerStagedRepacking.actual_physical_corner_selected_parameter_cut)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalCornerStagedRepacking.actual_physical_corner_own_charts_cut
    levelParams := d.levelParams
    type := actualType
    value := proof })
end BiranII.PhysicalCornerStagedRepacking
