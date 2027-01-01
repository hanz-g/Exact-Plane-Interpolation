import EPIPaperISexticOriginalCobleActualManuscriptRankLiteralPairArcChart
import EPIPaperISexticOriginalCobleActualManuscriptRankLiteralPairMappedHom

/-! The true same literal and canonical native readbacks, using the
three independently checked actual arc/chart/mapped Hom operands. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
def actualNamedRankLiteralPairReadbackSpec : Lean.Elab.Term.TermElabM ActualNamedRankLiteralPairLeafSpec := do
  let D ← actualNamedRankLiteralPairData
  let a ← actualNamedRankPairReadbackArguments D.smallReadA
  let b ← actualNamedRankPairReadbackArguments D.smallReadB
  let args := (List.range 7).reverse.toArray.map mkBVar
  let args4 := args.extract 0 4
  let args6 := args.extract 0 6
  let hv := mkAppN (mkConst ``actual_named_rank_literal_pair_arc_eq D.us) args4
  let hp := mkAppN (mkConst ``actual_named_rank_literal_pair_chart_heq D.us) args6
  let hm := mkAppN (mkConst ``actual_named_rank_literal_pair_mapped_hom_heq D.us) args
  let proof := mkAppN (mkConst ``original_actual_W_polynomial_readback_eq_of_dependent_operands D.us)
    (args4 ++ #[a.args[4]!,b.args[4]!,hv,args[4]!,args[5]!,a.args[7]!,b.args[7]!,hp,a.morphism,b.morphism,hm])
  let prop := mkApp3 (mkConst ``Eq [D.eqLevel]) D.smallRange D.smallReadA D.smallReadB
  let some t := actualRawRangeCloseAs false 7 D.smallTel prop
    | throwError "actual literal readback equality telescope"
  let some value := actualRawRangeCloseAs true 7 D.smallTel proof
    | throwError "actual literal readback proof telescope"
  return {
    name := `EPIPaperISexticProj.E0AlgebraicSpecialization.actual_named_rank_literal_pair_native_readback_eq, levelNames := D.levelNames,
    type := t, value := value }
run_cmd
  liftTermElabM do
    let d ← actualNamedRankLiteralPairReadbackSpec
    Lean.addDecl (.thmDecl {
      name := d.name, levelParams := d.levelNames, type := d.type, value := d.value
    })
end EPIPaperISexticProj.E0AlgebraicSpecialization
