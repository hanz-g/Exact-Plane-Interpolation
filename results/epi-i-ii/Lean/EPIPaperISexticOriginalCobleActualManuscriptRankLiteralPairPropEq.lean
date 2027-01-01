import EPIPaperISexticOriginalCobleActualManuscriptRankLiteralPairCanonicalCommon
import EPIPaperISexticOriginalCobleActualManuscriptRankLiteralPairCommonDomain

/-! The original all-20 physical hPair proposition equality. Its
readback and the actual m domain have already been independently
checked. Only compose the two exact equalities; no hPair proof. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
def actualNamedRankLiteralPairFinalSpec : Lean.Elab.Term.TermElabM ActualNamedRankLiteralPairLeafSpec := do
  let D ← actualNamedRankLiteralPairData
  let args := (List.range 12).reverse.toArray.map mkBVar
  let e₁ := mkAppN (mkConst ``actual_named_rank_literal_pair_canonical_common_eq D.us) args
  let e₂ := mkAppN (mkConst ``actual_named_rank_literal_pair_common_domain_eq D.us) args
  let prop := mkApp3 (mkConst ``Eq [Level.succ .zero]) (.sort .zero) D.canonicalProp D.literalProp
  let proof := mkAppN (mkConst ``Eq.trans [Level.succ .zero])
    #[.sort .zero,D.canonicalProp,D.commonBody,D.literalProp,e₁,e₂]
  let some t := actualRawRangeCloseAs false 12 D.pairTel prop
    | throwError "exact original pair proposition equality telescope"
  let some value := actualRawRangeCloseAs true 12 D.pairTel proof
    | throwError "exact original pair proposition proof telescope"
  return {
    name := `EPIPaperISexticProj.E0AlgebraicSpecialization.actual_named_rank_literal_pair_prop_eq, levelNames := D.levelNames, type := t, value := value }
run_cmd
  liftTermElabM do
    let d ← actualNamedRankLiteralPairFinalSpec
    Lean.addDecl (.thmDecl {
      name := d.name, levelParams := d.levelNames, type := d.type, value := d.value
    })
end EPIPaperISexticProj.E0AlgebraicSpecialization
