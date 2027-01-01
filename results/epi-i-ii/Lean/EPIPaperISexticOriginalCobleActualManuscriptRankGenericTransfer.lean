import EPIPaperISexticOriginalCobleDVRSecondExtendingHomGenericRank
import EPIPaperISexticOriginalCobleActualWHomFiniteAllDegrees
import Lean.Elab.Command

/-! Specialize only the already checked actual generic Hom rank theorem
to the actual chosen arc and its already checked finite whole W Hom.
No polynomial matrix, paired row, or named frame telescope is involved.
Construct the exact expected result from the original checked type. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

private def namedRankPeel : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .forallE _ _ b _ => namedRankPeel n b
  | _+1, _ => none

private def namedRankClose (isLambda : Bool) :
    Nat → Expr → Expr → Option Expr
  | 0, _, b => some b
  | n+1, .forallE name dom rest bi, b => do
    let r ← namedRankClose isLambda n rest b
    return if isLambda then .lam name dom r bi else .forallE name dom r bi
  | _+1, _, _ => none

def actualNamedRankGenericTransferSpec :
    Lean.Elab.Term.TermElabM (List Name × Expr × Expr) := do
  let w ← getConstInfo ``original_Coble_actual_whole_W_Hom_finite
  let gi ← getConstInfo ``originalCoble_extending_Hom_generic_finrank_le_actual_W
  let ai ← getConstInfo ``originalCobleDVRActualEulerCechArc
  let us := w.levelParams.map Level.param
  unless gi.levelParams.length==us.length && ai.levelParams.length==us.length do
    throwError "unexpected actual generic Hom universes"
  let args := (List.range 6).reverse.toArray.map mkBVar
  let ka := args.extract 0 4
  let arc := mkAppN (mkConst ``originalCobleDVRActualEulerCechArc us) ka
  let hw := mkAppN (mkConst ``original_Coble_actual_whole_W_Hom_finite us) args
  let ga := ka ++ #[arc,args[4]!,args[5]!,hw]
  let some body := namedRankPeel 8 gi.type | throwError "wrong original generic Hom telescope"
  let prop := (body.instantiateLevelParams gi.levelParams us).instantiateRev ga
  let proof := mkAppN (mkConst ``originalCoble_extending_Hom_generic_finrank_le_actual_W us) ga
  let some t := namedRankClose false 6 w.type prop | throwError "wrong actual generic Hom type closure"
  let some value := namedRankClose true 6 w.type proof | throwError "wrong actual generic Hom proof closure"
  return (w.levelParams,t,value)

run_cmd
  liftTermElabM do
    let (ls,t,value) ← actualNamedRankGenericTransferSpec
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_actual_named_rank_generic_transfer,
      levelParams := ls,type := t,value := value
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
