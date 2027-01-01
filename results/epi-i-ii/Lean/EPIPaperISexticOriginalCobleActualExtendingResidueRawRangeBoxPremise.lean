import EPIPaperISexticOriginalCobleActualRawRangeOperandEqualitiesLiteral
import EPIPaperISexticOriginalCobleActualRawRangeBoxApplicationLiteral

/-! Checked equality of the exact polynomial operand is now explicit.
Transport only the original algebraic box/weight predicate along it.
The original complete expected quotient representative proposition
is retained; no comparison of different native frame maps is needed. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
run_cmd
  liftTermElabM do
    let D ← actualRawRangeKernelData
    let args7 := (D.fullArgs.extract 0 6).push (mkBVar 0)
    let rawF := D.rawBoxProp.getAppArgs.back!
    let pred := D.rawBoxProp.appFn!
    let rawProof := mkAppN (mkConst ``literal_original_actual_W_raw_box_application D.us) D.fullArgs
    let eqF := mkAppN (mkConst ``literal_original_actual_W_box_operand_eq_qRepresentative D.us) args7
    let newRawProp := mkApp pred D.rawPoly
    let hc := mkAppN (mkConst ``congrArg [D.eqLevel,.succ .zero])
      #[D.T,mkSort .zero,rawF,D.rawPoly,pred,eqF]
    let proof := mkAppN (mkConst ``Eq.mp [.zero]) #[D.rawBoxProp,newRawProp,hc,rawProof]
    let some type := actualRawRangeCloseAs false 9 D.tel D.boxProp | throwError "box type closure"
    let some value := actualRawRangeCloseAs true 9 D.tel proof | throwError "box proof closure"
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_actual_extending_residue_raw_box_premise,
      levelParams := D.levelNames,type := type,value := value
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
