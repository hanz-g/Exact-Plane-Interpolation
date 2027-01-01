import BiranIIOriginalSameLVeryGeneralNumericFamily
import BiranIIOriginalSameLExplicitCentralBranchLiteral
import BiranIINativePhysicalProjectedChartGenericPointLiteral
import AuditBiranIINativeSamePhysicalBranchVGDetectorLiteral

/-! Reconstruct the same selected original model from the independently
audited same-l, actual projected chart and actual native real tensor
detector types. The literal assembly produces its own proof and checks
its own type; it never reads the new primary theorem's statement. -/
namespace BiranII.OriginalSameLVeryGeneralNumericFamily.Literal
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open BiranII.OriginalSameLVeryGeneralNumericFamily
set_option autoImplicit false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
run_cmd do
  let ds : AssemblyDonors := {
    sameL := ``BiranII.OriginalSameLExplicitCentralBranch.Literal.literal_actual_original_same_l_explicit_central_branch
    projected := ``BiranII.NativePhysicalProjectedChartGenericPoint.Literal.literal_actual_native_physical_projected_chart_generic_point
    target := ``BiranII.NativeSamePhysicalBranchVGDetector.Literal.literal_actual_native_same_physical_branch_vg_detector }
  let (levels,ty,pf) ← liftTermElabM <| buildOriginalSameLGivenModel ds
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSameLVeryGeneralNumericFamily.Literal.literal_actual_original_same_l_very_general_numeric_family
    levelParams := levels, type := ty, value := pf })

end BiranII.OriginalSameLVeryGeneralNumericFamily.Literal
