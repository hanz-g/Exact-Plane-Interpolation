import EPIPaperISexticOriginalCobleActualManuscriptRankLiteralPairReadbackEquality

/-! On the same actual extending m domain, the entire original
paired-row condition changes only by the checked pointwise raw
readback equality. All f and paired rows are the exact shared operands. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

def actualNamedRankLiteralPairCanonicalCommonSpec : Lean.Elab.Term.TermElabM ActualNamedRankLiteralPairLeafSpec := do
  let D ← actualNamedRankLiteralPairData
  let lm ← literalPairExactAppSort D.mDom
  let lf ← literalPairExactAppSort D.fDom
  let lr ← literalPairExactAppSort D.rangeTy
  let a := Expr.lam D.mName D.mDom D.mReadA D.mInfo
  let b := Expr.lam D.mName D.mDom D.mReadB D.mInfo
  let g := Expr.lam D.fName D.fDom D.fValue D.fInfo
  let rows := Expr.lam D.fName D.fDom D.rowsZero D.fInfo
  -- Under the 12 original pair parameters and m: K...d,t,m.
  let args := #[mkBVar 12,mkBVar 11,mkBVar 10,mkBVar 9,mkBVar 8,mkBVar 7,mkBVar 0]
  let hv := Expr.lam D.mName D.mDom
    (mkAppN (mkConst ``actual_named_rank_literal_pair_native_readback_eq D.us) args) D.mInfo
  let proof := mkAppN (mkConst ``actual_named_rank_pair_predicate_congr_on_same_domain [lm,lf,lr])
    #[D.mDom,D.fDom,D.rangeTy,a,b,g,rows,hv]
  let prop := mkApp3 (mkConst ``Eq [Level.succ .zero]) (.sort .zero) D.canonicalProp D.commonBody
  let some t := actualRawRangeCloseAs false 12 D.pairTel prop
    | throwError "canonical-to-common exact pair proposition telescope"
  let some value := actualRawRangeCloseAs true 12 D.pairTel proof
    | throwError "canonical-to-common exact pair proof telescope"
  return {
    name := `EPIPaperISexticProj.E0AlgebraicSpecialization.actual_named_rank_literal_pair_canonical_common_eq, levelNames := D.levelNames,
    type := t, value := value }
run_cmd
  liftTermElabM do
    let d ← actualNamedRankLiteralPairCanonicalCommonSpec
    Lean.addDecl (.thmDecl {
      name := d.name, levelParams := d.levelNames, type := d.type, value := d.value
    })
end EPIPaperISexticProj.E0AlgebraicSpecialization
