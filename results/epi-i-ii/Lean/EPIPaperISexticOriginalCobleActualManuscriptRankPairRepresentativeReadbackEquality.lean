import EPIPaperISexticOriginalCobleActualManuscriptRankPairReadbackEquality
import EPIPaperISexticOriginalCobleActualManuscriptRankPairRepresentativeAliases

/-! Compose only checked actual polynomial equalities: the Scope
representative equals the original q-representative LHS, its strict
native theorem gives the RHS, and the checked Scope readback equality
identifies that same polynomial. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

def actualNamedRankPairRepresentativeReadbackEqualitySpec :
    Lean.Elab.Term.TermElabM (List Name × Expr × Expr) := do
  let D ← actualNamedRankPairOperandData
  let args := (List.range 7).reverse.toArray.map mkBVar
  let eRep := mkAppN (mkConst ``actual_named_rank_pair_representative_eq D.us) args
  let eRaw := mkAppN (mkConst ``actual_named_rank_pair_scope_to_original_readback_eq D.us) args
  let tr := mkConst ``Eq.trans [D.eqLevel]
  let es := mkAppN (mkConst ``Eq.symm [D.eqLevel]) #[D.T,D.scopeReadback,D.originalReadback,eRaw]
  let h₁ := mkAppN tr #[D.T,D.scopeRepresentative,D.originalRepresentative,D.originalReadback,eRep,D.originalRepEqProof]
  let proof := mkAppN tr #[D.T,D.scopeRepresentative,D.originalReadback,D.scopeReadback,h₁,es]
  let prop := mkApp3 (mkConst ``Eq [D.eqLevel]) D.T D.scopeRepresentative D.scopeReadback
  let some t := actualRawRangeCloseAs false 7 D.tel prop | throwError "actual representative readback equality type closure"
  let some value := actualRawRangeCloseAs true 7 D.tel proof | throwError "actual representative readback equality proof closure"
  return (D.levelNames,t,value)

run_cmd
  liftTermElabM do
    let (ls,t,value) ← actualNamedRankPairRepresentativeReadbackEqualitySpec
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.actual_named_rank_pair_scope_representative_to_readback_eq,
      levelParams := ls,type := t,value := value
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
