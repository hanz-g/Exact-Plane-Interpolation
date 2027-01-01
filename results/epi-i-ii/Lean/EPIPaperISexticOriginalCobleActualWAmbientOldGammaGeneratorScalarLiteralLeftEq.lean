import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalarLiteralLeftBase
import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalarLiteralLeftFunction3
import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalarLiteralLeftFunction2
import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalarLiteralLeftFunction1
import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalarLiteralLeftFunction0

/-! Reassemble the original actual literal left operand equality
only by the individually checked native application function/base
equalities and generic application congruence. The original large
section expression is not compared definitionally again. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

def actualStage10LiteralLeftLayerCompositionSpec : Lean.Elab.Term.TermElabM Stage10LiteralLeafSpec := do
  let E ← stage10LiteralApplicationData false
  let D := E.D
  let args := (List.range 15).reverse.toArray.map mkBVar
  let base := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization "actual_stage10_literal_left_base_generator_eq"
  let mut hp := mkAppN (mkConst base D.us) args
  for j in (List.range E.layers.size).reverse do
    let some L := E.layers[j]? | throwError "actual native layer index"
    let n := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization ("actual_stage10_literal_left_function_" ++ toString j ++ "_eq")
    let hf := mkAppN (mkConst n D.us) args
    hp := mkAppN (mkConst ``stage10_literal_actual_application_eq [D.eqLevel,D.eqLevel])
      #[L.argTy,L.resultTy,L.fnA,L.fnB,L.argA,L.argB,hf,hp]
  let s ← stage10LiteralOperandSpec false
  let some value := stage10LiteralClose true 15 D.mainTel hp
    | throwError "actual literal operand layer-composed telescope"
  return { s with value := value }
run_cmd
  liftTermElabM do
    let d ← actualStage10LiteralLeftLayerCompositionSpec
    Lean.addDecl (.thmDecl {
      name := d.name,levelParams := d.levelNames,type := d.type,value := d.value
    })
end EPIPaperISexticProj.E0AlgebraicSpecialization
