import BiranIIOriginalNumericalGluingVeryGeneralWithDirection
import BiranIIOriginalNumericalGluingVeryGeneralLiteral
import BiranIIOriginalSameLVeryGeneralNumericFamilyWithDirectionLiteral
import AuditBiranIINativeOriginalCountableDirectionDriftModelLiteral

/-! Instantiate the same parameters with the given model and its strengthened coordinate
statement. -/
namespace BiranII.OriginalNumericalGluingVeryGeneralWithDirection.Literal
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open BiranII.OriginalNumericalGluingVeryGeneral
set_option autoImplicit false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
run_cmd do
  let ds : OuterDonors := {
    model := ``BiranII.NativeOriginalCountableDirectionDriftModel.Literal.literal_actual_native_original_countable_direction_drift_model
    given := ``BiranII.OriginalSameLVeryGeneralNumericFamilyWithDirection.Literal.literal_actual_original_same_l_very_general_numeric_family_with_direction }
  let (levels,t,p) ← liftTermElabM <| buildOriginalModelFirst ds
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalNumericalGluingVeryGeneralWithDirection.Literal.literal_actual_original_numerical_gluing_very_general_with_direction
    levelParams := levels,type := t,value := p })

end BiranII.OriginalNumericalGluingVeryGeneralWithDirection.Literal
