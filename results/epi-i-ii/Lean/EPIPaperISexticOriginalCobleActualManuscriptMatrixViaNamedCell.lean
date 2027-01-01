import EPIPaperISexticOriginalCobleActualManuscriptNamedRankProofLiteral
import Lean.Elab.Command

/-! Publish the exact original outer theorem telescope by the single
definition equation of the actually checked statement. Its eW, hPair
and conclusion refer to the already checked exact native operands.
Do not recursively expand large dependent scheme operands in this step:
the independent, byte-identical explicit native signature checks them. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

private def rankFinalClose : Nat → Expr → Expr → Option Expr
  | 0, _, body => some body
  | n+1, .forallE name dom rest bi, body => do
    let r ← rankFinalClose n rest body
    return .forallE name dom r bi
  | _+1, _, _ => none

private def rankFinalTail : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .forallE _ _ b _ => rankFinalTail n b
  | _+1, _ => none

def actualNamedRankFullExactType : Lean.Elab.Term.TermElabM (List Name × Expr) := do
  let .defnInfo info ← getConstInfo ``CobleNamedRankScope.statement
    | throwError "the checked rank statement is not a definition"
  let us := info.levelParams.map Level.param
  let args := (List.range 4).reverse.toArray.map mkBVar
  let body := (info.value.instantiateLevelParams info.levelParams us).beta args
  -- The last two binders must be exactly eW and the genuine physical hPair.
  let some last := rankFinalTail 9 body | throwError "wrong explicit d,t,h,p,w,u,ht,hN,hNum telescope"
  let .forallE _ eW (.forallE _ hPair conclusion _) _ := last
    | throwError "wrong actual eW/hPair telescope"
  unless eW.getAppFn.isConstOf ``CobleNamedRankScope.NamedIso do
    throwError "not the actual named W line iso"
  unless hPair.getAppFn.isConstOf ``CobleNamedRankScope.PairCondition do
    throwError "not the original actual physical hPair premise"
  unless conclusion.getAppFn.isConstOf ``CobleNamedRankScope.Conclusion do
    throwError "not the original generic Hom and literal matrix rank conclusion"
  let some t := rankFinalClose 4 info.type body | throwError "wrong original named-rank telescope"
  return (info.levelParams,t)

run_cmd
  liftTermElabM do
    let (ls,t) ← actualNamedRankFullExactType
    let n := ``literal_original_Coble_actual_named_rank_statement_proof
    let proof := mkConst n (ls.map Level.param)
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_coble_actual_generic_rank_le_manuscript_matrix_via_named_cell,
      levelParams := ls,type := t,value := proof
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
