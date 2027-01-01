import BiranIIOriginalNumericalGluingVeryGeneral
import BiranIIOriginalSameLVeryGeneralNumericFamilyWithDirection

/-! Apply the outer construction to the given model and identify the coordinates on the same
branch. -/
namespace BiranII.OriginalNumericalGluingVeryGeneralWithDirection
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open BiranII.OriginalNumericalGluingVeryGeneral
set_option autoImplicit false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
run_cmd do
  let ds : OuterDonors := {
    model := ``BiranII.NativeOriginalCountableDirectionDriftModel.actual_native_exists_original_countable_direction_drift_model
    given := ``BiranII.OriginalSameLVeryGeneralNumericFamilyWithDirection.actual_original_same_l_very_general_numeric_family_with_direction }
  let (levels,t,p) ← liftTermElabM <| buildOriginalModelFirst ds
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalNumericalGluingVeryGeneralWithDirection.actual_original_numerical_gluing_very_general_with_direction
    levelParams := levels,type := t,value := p })

end BiranII.OriginalNumericalGluingVeryGeneralWithDirection
