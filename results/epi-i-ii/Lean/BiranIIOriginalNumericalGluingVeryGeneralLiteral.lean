import BiranIIOriginalNumericalGluingVeryGeneral
import BiranIIOriginalSameLVeryGeneralNumericFamilyLiteral
import AuditBiranIINativeOriginalCountableDirectionDriftModelLiteral

/-! Independently construct the original physical model-first numerical
statement from the two independent literal donor proofs, not from the
generated primary declaration's type/value. -/
namespace BiranII.OriginalNumericalGluingVeryGeneral.Literal
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open BiranII.OriginalNumericalGluingVeryGeneral
set_option autoImplicit false
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
run_cmd do
  let ds : OuterDonors := {
    model := ``BiranII.NativeOriginalCountableDirectionDriftModel.Literal.literal_actual_native_original_countable_direction_drift_model
    given := ``BiranII.OriginalSameLVeryGeneralNumericFamily.Literal.literal_actual_original_same_l_very_general_numeric_family }
  let (levels,t,p) ← liftTermElabM <| buildOriginalModelFirst ds
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalNumericalGluingVeryGeneral.Literal.literal_actual_original_numerical_gluing_very_general
    levelParams := levels,type := t,value := p })
end BiranII.OriginalNumericalGluingVeryGeneral.Literal
