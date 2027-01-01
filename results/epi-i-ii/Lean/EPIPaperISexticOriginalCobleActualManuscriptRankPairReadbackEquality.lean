import EPIPaperISexticOriginalCobleActualManuscriptRankPairArcChartAliases
import EPIPaperISexticOriginalCobleActualManuscriptRankPairMappedHomAliases

/-! The exact Scope readback is the original q-representative RHS.
Use actual small alias equalities and the already checked dependent
readback transport; no comparison of a whole paired predicate. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

def actualNamedRankPairReadbackEqualitySpec :
    Lean.Elab.Term.TermElabM (List Name × Expr × Expr) := do
  let D ← actualNamedRankPairOperandData
  let a ← actualNamedRankPairReadbackArguments D.scopeReadback
  let b ← actualNamedRankPairReadbackArguments D.originalReadback
  let args := (List.range 7).reverse.toArray.map mkBVar
  let args4 := args.extract 0 4
  let args6 := args.extract 0 6
  let hv := mkAppN (mkConst ``actual_named_rank_pair_arc_eq D.us) args4
  let hp := mkAppN (mkConst ``actual_named_rank_pair_chart_heq D.us) args6
  let hm := mkAppN (mkConst ``actual_named_rank_pair_mapped_hom_heq D.us) args
  let proof := mkAppN (mkConst ``original_actual_W_polynomial_readback_eq_of_dependent_operands D.us)
    (args4 ++ #[a.args[4]!,b.args[4]!,hv,args[4]!,args[5]!,a.args[7]!,b.args[7]!,hp,a.morphism,b.morphism,hm])
  let prop := mkApp3 (mkConst ``Eq [D.eqLevel]) D.T D.scopeReadback D.originalReadback
  let some t := actualRawRangeCloseAs false 7 D.tel prop | throwError "actual rank-pair readback type closure"
  let some value := actualRawRangeCloseAs true 7 D.tel proof | throwError "actual rank-pair readback proof closure"
  return (D.levelNames,t,value)

run_cmd
  liftTermElabM do
    let (ls,t,value) ← actualNamedRankPairReadbackEqualitySpec
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.actual_named_rank_pair_scope_to_original_readback_eq,
      levelParams := ls,type := t,value := value
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
