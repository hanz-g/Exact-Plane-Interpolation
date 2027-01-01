import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalFrameValue
import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalFrameSchemaLiteral
import Lean.Elab.Command

/-! Independent full same original local-frame literal: use the already
checked explicit Schema2 Iff, not the type of the new local proof.
The kernel checks the entire literal conclusion under the actual
original cofinal chart and cubic restrictions. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

run_cmd
  liftTermElabM do
    let g ← getConstInfo ``OriginalCobleActualEiPhysicalNormalLocalProofGoal
    withActualEiPhysicalNormalLocalGoal fun us xs _ => do
      let args := xs.extract 0 4 ++ #[xs[5]!,xs[6]!,xs[7]!,xs[8]!]
      let info ← getConstInfo ``literal_original_Coble_actual_Ei_normal_local_frame_schema
      unless info.levelParams.length == us.length do throwError "wrong Schema2 literal universes"
      let t ← instantiateForall (info.instantiateTypeLevelParams us) args
      let tt ← whnf t
      unless tt.getAppFn.isConstOf ``Iff && tt.getAppNumArgs == 2 do
        throwError "wrong independently checked full Schema2 literal Iff"
      let a := tt.getAppArgs
      let iffProof := mkAppN (mkConst ``literal_original_Coble_actual_Ei_normal_local_frame_schema us) args
      let held := mkAppN (mkConst ``original_coble_actual_Ei_physical_normal_local_frame_value us) xs
      let v := mkApp4 (mkConst ``Iff.mp) a[0]! a[1]! iffProof held
      let ty' ← mkForallFVars xs a[1]!
      let val' ← mkLambdaFVars xs v
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_original_coble_actual_Ei_physical_normal_local_frame_value
        levelParams := g.levelParams
        type := ty'
        value := val'
      })

end EPIPaperISexticProj.E0AlgebraicSpecialization
