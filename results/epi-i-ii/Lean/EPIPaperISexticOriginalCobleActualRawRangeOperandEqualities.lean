import EPIPaperISexticOriginalCobleActualRawRangeChartAliasIdentities
import EPIPaperISexticOriginalCobleActualRawRangeHomAliasIdentities
import EPIPaperISexticOriginalCobleActualWPolynomialReadbackDependentOperandTransport

/-! Assemble actual operand equalities from checked small arc, chart,
and mapped-Hom identities. The compared terms are exactly the selected
raw source predicate operands and actual quotient representative RHS.
No membership predicate is involved in this conversion. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

private def rawOperandArgs (e : Expr) :
    Lean.Elab.Term.TermElabM (Array Expr × Expr) := do
  unless e.getAppFn.isConstOf ``DFunLike.coe && e.getAppNumArgs==6 do
    throwError "not original actual readback application"
  let ea := e.getAppArgs
  let r := ea[4]!
  unless r.getAppFn.isConstOf ``originalCobleActualWPolynomialReadback &&
      r.getAppNumArgs==8 do throwError "not exact original W readback"
  return (r.getAppArgs,ea[5]!)

private def dropBoxTelescope (e : Expr) :
    Lean.Elab.Term.TermElabM Expr := do
  unless !(e.hasLooseBVar 1) && !(e.hasLooseBVar 2) do
    throwError "operand unexpectedly depends on h/eW"
  return e.lowerLooseBVars 3 2

def actualRawRangeOperandEqualityTypeProof (which : Bool) :
    Lean.Elab.Term.TermElabM (Name × List Name × Expr × Expr) := do
  let D ← actualRawRangeKernelData
  let rawB := D.rawBoxProp.getAppArgs.back!
  let .forallE _ _ w _ := D.rawWeightProp | throwError "wrong exact weight telescope"
  let rawWIn := w.getAppArgs.back!.getAppArgs.back!
  unless !(rawWIn.hasLooseBVar 0) do throwError "raw polynomial depends on branch"
  let rawF := if which then rawWIn.lowerLooseBVars 1 1 else rawB
  let (a,m) ← rawOperandArgs rawF
  let (b,n) ← rawOperandArgs D.rawPoly
  let info ← getConstInfo ``original_Coble_actual_extending_residue_polynomial_on_representative
  let tr ← getConstInfo ``original_actual_W_polynomial_readback_eq_of_dependent_operands
  unless tr.levelParams.length==D.us.length do throwError "unexpected operand transport universes"
  let args6 := D.fullArgs.extract 0 6
  let args4 := args6.extract 0 4
  let args7 := args6.push (mkBVar 0)
  let vName := if which then ``original_actual_W_weight_arc_alias_eq else ``original_actual_W_box_arc_alias_eq
  let pName := if which then ``original_actual_W_weight_chart_alias_heq else ``original_actual_W_box_chart_alias_heq
  let mName := if which then ``original_actual_W_weight_hom_alias_heq else ``original_actual_W_box_hom_alias_heq
  let hv := mkAppN (mkConst vName D.us) args4
  let hp := mkAppN (mkConst pName D.us) args6
  let hm := mkAppN (mkConst mName D.us) args7
  let proof := mkAppN (mkConst ``original_actual_W_polynomial_readback_eq_of_dependent_operands D.us)
    (args4 ++ #[a[4]!,b[4]!,hv,args6[4]!,args6[5]!,a[7]!,b[7]!,hp,m,n,hm])
  let prop := mkApp3 (mkConst ``Eq [D.eqLevel]) D.T rawF D.rawPoly
  let prop ← dropBoxTelescope prop
  let proof ← dropBoxTelescope proof
  let some type := actualRawRangeCloseAs false 7 info.type prop | throwError "operand equality type closure"
  let some value := actualRawRangeCloseAs true 7 info.type proof | throwError "operand equality proof closure"
  let name := if which then `EPIPaperISexticProj.E0AlgebraicSpecialization.original_actual_W_weight_operand_eq_qRepresentative
    else `EPIPaperISexticProj.E0AlgebraicSpecialization.original_actual_W_box_operand_eq_qRepresentative
  return (name,D.levelNames,type,value)

run_cmd
  liftTermElabM do
    for b in [false,true] do
      let (n,ls,t,v) ← actualRawRangeOperandEqualityTypeProof b
      Lean.addDecl (.thmDecl {name := n,levelParams := ls,type := t,value := v})

end EPIPaperISexticProj.E0AlgebraicSpecialization
