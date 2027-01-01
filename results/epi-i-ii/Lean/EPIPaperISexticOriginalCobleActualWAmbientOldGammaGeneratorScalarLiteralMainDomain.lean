import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalarLiteralLeftEq
import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalarLiteralRightEq

/-! Combine the two independently checked raw native operands with the
held actual original section equality, retaining the held telescope. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
def actualStage10LiteralMainDomainSpec : Lean.Elab.Term.TermElabM Stage10LiteralLeafSpec := do
  let D ← stage10LiteralOperandData
  let args := (List.range 15).reverse.toArray.map mkBVar
  let hl := mkAppN (mkConst ``actual_stage10_literal_left_operand_eq D.us) args
  let hr := mkAppN (mkConst ``actual_stage10_literal_right_operand_eq D.us) args
  let h := mkAppN (mkConst ``original_Coble_actual_W_ambient_native_old_Gamma_generator_scalar D.us) args
  let hs := mkAppN (mkConst ``Eq.symm [D.eqLevel]) #[D.mainTy,D.mainLeft,D.literalLeft,hl]
  let q := mkAppN (mkConst ``Eq.trans [D.eqLevel]) #[D.mainTy,D.literalLeft,D.mainLeft,D.mainRight,hs,h]
  let proof := mkAppN (mkConst ``Eq.trans [D.eqLevel]) #[D.mainTy,D.literalLeft,D.mainRight,D.literalRight,q,hr]
  let prop := mkApp3 (mkConst ``Eq [D.eqLevel]) D.mainTy D.literalLeft D.literalRight
  let some t := stage10LiteralClose false 15 D.mainTel prop
    | throwError "literal exact main-domain telescope"
  let some v := stage10LiteralClose true 15 D.mainTel proof
    | throwError "literal exact main-domain proof"
  return {
    name := `EPIPaperISexticProj.E0AlgebraicSpecialization.actual_stage10_literal_section_equality_on_held_domain,
    levelNames := D.levelNames, type := t, value := v
  }
run_cmd
  liftTermElabM do
    let d ← actualStage10LiteralMainDomainSpec
    Lean.addDecl (.thmDecl {
      name := d.name, levelParams := d.levelNames, type := d.type, value := d.value
    })
end EPIPaperISexticProj.E0AlgebraicSpecialization
