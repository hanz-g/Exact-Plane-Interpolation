import BiranIIOriginalSameLVeryGeneralNumericFamilyWithDirection
import BiranIIOriginalSameLExplicitCentralBranchMarkedDirectionLiteral
import BiranIINativePhysicalProjectedChartGenericPointLiteral
import AuditBiranIINativeSamePhysicalBranchVGDetectorLiteral
import BiranIIOriginalSameLPrintedCoordinateProvenanceLiteral

/-! Independent literal uses checked stronger same-branch literal, actual
projected chart literal and actual native detector literal. It does not
read the assembled main theorem's type or proof. -/
namespace BiranII.OriginalSameLVeryGeneralNumericFamilyWithDirection.Literal
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open BiranII.OriginalSameLVeryGeneralNumericFamilyWithDirection
set_option autoImplicit false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
run_cmd do
  let ds : AssemblyDonors := {
    sameL := ``BiranII.OriginalSameLExplicitCentralBranch.Literal.literal_actual_original_same_l_explicit_central_branch_with_direction
    projected := ``BiranII.NativePhysicalProjectedChartGenericPoint.Literal.literal_actual_native_physical_projected_chart_generic_point
    target := ``BiranII.NativeSamePhysicalBranchVGDetector.Literal.literal_actual_native_same_physical_branch_vg_detector }
  let (levels,ty,pf) ← liftTermElabM <| buildOriginalSameLGivenModelWithDirection ds
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSameLVeryGeneralNumericFamilyWithDirection.Literal.literal_actual_original_same_l_very_general_numeric_family_with_direction
    levelParams := levels,type := ty,value := pf })

end BiranII.OriginalSameLVeryGeneralNumericFamilyWithDirection.Literal
