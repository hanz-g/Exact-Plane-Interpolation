import BiranIIOriginalSecondSelectedCentralFixedResidueSeamRowHOneDataRawLiteralSchema
import BiranIIOriginalSecondSelectedCentralFixedResidueHigherJointComparison
import AuditBiranIINativeSelectedCentralHigherJointComparisonLiteral
import Lean.Elab.Command
import Lean.Meta.AppBuilder

namespace BiranII.OriginalSecondSelectedCentralFixedResidueHigherJointComparison.Literal
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false
set_option maxRecDepth 4096 in
run_cmd do
  let independent := ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamRowHOneData.Literal.literal_actual_original_second_selected_central_seam_row_HOne_data_on_residue_statement
  let oldTail := ``BiranII.OriginalCentralSeamRowHOneData.LiteralStatement.LiteralSelectedSeamRowHOneData
  let tailName := ``BiranII.OriginalCentralHigherJointComparison.LiteralStatement.LiteralSelectedCentralHigherJointComparison
  let rigid := ``BiranII.OriginalCentralHigherJointComparison.SelectedCentralHigherJointComparison
  let held := ``BiranII.OriginalSecondSelectedCentralFixedResidueHigherJointComparison.actual_original_second_selected_central_higher_joint_comparison_on_residue
  let .defnInfo d ← getConstInfo independent | throwError "Expected independent original actual full seam schema"
  let .defnInfo dt ← getConstInfo tailName | throwError "Expected independent original raw higher bijective joint map"
  let c ← getConstInfo held
  unless c.levelParams.length == d.levelParams.length && c.levelParams.all (fun n => d.levelParams.contains n) do
    throwError "Independent actual original universes differ"
  let literalType ← liftTermElabM do
    forallTelescope d.type fun xs _ => do
      unless xs.size == 44 do throwError "Independent actual original seam outer telescope changed"
      let body := d.value.beta xs
      let some t := body.find? (fun e => e.isAppOfArity oldTail 10)
        | throwError "Expected independent ten actual original seam geometry operands"
      let .const _ us := t.getAppFn | throwError "Expected independent original seam tail head"
      let expanded := (dt.value.instantiateLevelParams dt.levelParams us).beta (t.getAppArgs.extract 0 9)
      let raw := Lean.Expr.replace (fun e => if e == t then some expanded else none) body
      unless (raw.find? (fun e => e.isConstOf oldTail || e.isConstOf tailName || e.isConstOf rigid)).isNone do
        throwError "Independent actual raw higher joint map still contains rigid abbreviation"
      unless (expanded.find? (fun e => e.isConstOf ``Function.Bijective)).isSome &&
          (expanded.find? (fun e => e.isConstOf ``BiranII.NativeFiniteSchematicUnionLineRow.nativeUnionJointMap)).isSome do
        throwError "Actual original raw joint bijectivity proposition missing"
      mkForallFVars xs raw
  unless !literalType.hasLooseBVars && !literalType.hasFVar && !literalType.hasMVar do
    throwError "Independent full actual original higher statement not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedResidueHigherJointComparison.Literal.literal_actual_original_second_selected_central_higher_joint_comparison_on_residue
    levelParams := d.levelParams, type := literalType, value := Lean.mkConst held (c.levelParams.map Level.param) })

end BiranII.OriginalSecondSelectedCentralFixedResidueHigherJointComparison.Literal
