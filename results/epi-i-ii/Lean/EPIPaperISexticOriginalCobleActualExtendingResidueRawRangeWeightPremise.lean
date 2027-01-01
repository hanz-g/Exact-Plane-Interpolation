import EPIPaperISexticOriginalCobleActualRawRangeOperandEqualitiesLiteral
import EPIPaperISexticOriginalCobleActualRawRangeWeightApplicationLiteral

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
    let .forallE name dom w bi := D.rawWeightProp | throwError "wrong actual branch telescope"
    let args7 := (D.fullArgs.extract 0 6).push (mkBVar 0)
    let args7B := args7.map (fun x => x.liftLooseBVars 0 1)
    let rawProof := mkAppN (mkConst ``literal_original_actual_W_raw_weight_application D.us)
      (args7B.push (mkBVar 0))
    let eqF := mkAppN (mkConst ``literal_original_actual_W_weight_operand_eq_qRepresentative D.us) args7B
    let series := w.getAppArgs.back!
    let rawF := series.getAppArgs.back!
    let qF := D.rawPoly.liftLooseBVars 0 1
    let seriesFn := series.appFn!
    let dvdFn := w.appFn!
    let ty := D.T.liftLooseBVars 0 1
    let pred := Expr.lam `F ty
      (mkApp (dvdFn.liftLooseBVars 0 1) (mkApp (seriesFn.liftLooseBVars 0 1) (mkBVar 0))) .default
    let newRawProp := mkApp dvdFn (mkApp seriesFn qF)
    let hc := mkAppN (mkConst ``congrArg [D.eqLevel,.succ .zero])
      #[ty,mkSort .zero,rawF,qF,pred,eqF]
    let proof := Expr.lam name dom
      (mkAppN (mkConst ``Eq.mp [.zero]) #[w,newRawProp,hc,rawProof]) bi
    let some type := actualRawRangeCloseAs false 9 D.tel D.weightProp | throwError "weight type closure"
    let some value := actualRawRangeCloseAs true 9 D.tel proof | throwError "weight proof closure"
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_actual_extending_residue_raw_weight_premise,
      levelParams := D.levelNames,type := type,value := value
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
