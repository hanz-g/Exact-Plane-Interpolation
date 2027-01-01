import EPIPaperISexticOriginalCobleActualExtendingResidueRawRangeKernelSetup
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
/-! Extract only exact native readback operands from the already checked Setup. The aliases are
checked by the kernel in separate small telescopes: arc parameters K+classes, chart parameters
K,d,t, mapped native morphism parameters K,d,t,m. No actual geometric membership proposition is
compared in these leaves. -/
private def peelAlias : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .forallE _ _ b _ => peelAlias n b
  | _+1, _ => none

private def exactAppBinderDomain (e : Expr) (i : Nat) :
    Lean.Elab.Term.TermElabM Expr := do
  let .const n us := e.getAppFn | throwError "expected exact constant application"
  let info ← getConstInfo n
  let some t := peelAlias i (info.type.instantiateLevelParams info.levelParams us)
    | throwError "wrong exact readback binder count"
  let .forallE _ a _ _ := t | throwError "missing exact readback argument domain"
  return a.instantiateRev (e.getAppArgs.extract 0 i)

private def exactAppSort (e : Expr) : Lean.Elab.Term.TermElabM Level := do
  let .const n us := e.getAppFn | throwError "expected constant type head"
  let info ← getConstInfo n
  let args := e.getAppArgs
  let some t := peelAlias args.size (info.type.instantiateLevelParams info.levelParams us)
    | throwError "wrong exact type application binder count"
  let .sort l := t.instantiateRev args | throwError "expected exact type sort"
  return l

private def checkedDrop (e : Expr) (start count : Nat) :
    Lean.Elab.Term.TermElabM Expr := do
  if (List.range count).any (fun i => e.hasLooseBVar (start-count+i)) then
    throwError "operand unexpectedly depends on dropped actual parameters"
  return e.lowerLooseBVars start count

private structure ActualAliasOperand where
  arc : Expr
  chart : Expr
  morphism : Expr
  arcType : Expr
  chartType : Expr
  morphismType : Expr

private def extractAliasOperand (e : Expr) :
    Lean.Elab.Term.TermElabM ActualAliasOperand := do
  unless e.getAppFn.isConstOf ``DFunLike.coe && e.getAppNumArgs==6 do
    throwError "not exact raw native readback application"
  let args := e.getAppArgs
  let r := args[4]!
  unless r.getAppFn.isConstOf ``originalCobleActualWPolynomialReadback &&
      r.getAppNumArgs==8 do throwError "not the original native polynomial readback"
  let ra := r.getAppArgs
  return {
    arc := ra[4]!, chart := ra[7]!, morphism := args[5]!,
    arcType := ← exactAppBinderDomain r 4,
    chartType := ← exactAppBinderDomain r 7,
    morphismType := args[1]!
  }

private def rawAliasPair (which : Bool) :
    Lean.Elab.Term.TermElabM (ActualRawRangeKernelData × ActualAliasOperand × ActualAliasOperand) := do
  let D ← actualRawRangeKernelData
  let rawB := D.rawBoxProp.getAppArgs.back!
  let .forallE _ _ w _ := D.rawWeightProp | throwError "wrong original weighted telescope"
  let rawWIn := w.getAppArgs.back!.getAppArgs.back!
  unless !(rawWIn.hasLooseBVar 0) do throwError "raw W polynomial depends on branch index"
  let rawW := rawWIn.lowerLooseBVars 1 1
  let q ← extractAliasOperand D.rawPoly
  let b ← extractAliasOperand (if which then rawW else rawB)
  return (D,b,q)

structure ActualRawRangeAliasSpec where
  name : Name
  levelNames : List Name
  type : Expr
  value : Expr

/-- Construct the exact small expected kernel declaration. The theorem
is exposed only after Lean.addDecl checks it. -/
def actualRawRangeAliasSpec (kind : Nat) (which : Bool) :
    Lean.Elab.Term.TermElabM ActualRawRangeAliasSpec := do
  let (D,a,b) ← rawAliasPair which
  let (tel,n,start,count,lhs,rhs,ta,tb) ←
    match kind with
    | 0 => pure (D.tel,4,5,5,a.arc,b.arc,a.arcType,b.arcType)
    | 1 => pure (D.tel,6,3,3,a.chart,b.chart,a.chartType,b.chartType)
    | _ =>
      let info ← getConstInfo ``original_Coble_actual_extending_residue_polynomial_on_representative
      pure (info.type,7,3,2,a.morphism,b.morphism,a.morphismType,b.morphismType)
  let lhs ← checkedDrop lhs start count
  let rhs ← checkedDrop rhs start count
  let ta ← checkedDrop ta start count
  let tb ← checkedDrop tb start count
  let (prop,proof) ←
    if kind==0 then
      pure (mkApp3 (mkConst ``Eq [D.eqLevel]) ta lhs rhs,
        mkApp2 (mkConst ``Eq.refl [D.eqLevel]) ta lhs)
    else do
      let la ← exactAppSort ta
      let lb ← exactAppSort tb
      unless la==lb do throwError "unexpected distinct native operand universes"
      pure (mkAppN (mkConst ``HEq [la]) #[ta,lhs,tb,rhs],
        mkApp2 (mkConst ``HEq.refl [la]) ta lhs)
  let some type := actualRawRangeCloseAs false n tel prop | throwError "actual alias theorem type closure"
  let some value := actualRawRangeCloseAs true n tel proof | throwError "actual alias theorem proof closure"
  let leaf := if kind==0 then
      if which then "original_actual_W_weight_arc_alias_eq" else "original_actual_W_box_arc_alias_eq"
    else if kind==1 then
      if which then "original_actual_W_weight_chart_alias_heq" else "original_actual_W_box_chart_alias_heq"
    else
      if which then "original_actual_W_weight_hom_alias_heq" else "original_actual_W_box_hom_alias_heq"
  let ns := Name.str (Name.str Name.anonymous "EPIPaperISexticProj") "E0AlgebraicSpecialization"
  let nm := Name.str ns leaf
  return {
    name := nm
    levelNames := D.levelNames
    type := type
    value := value
  }

def admitActualRawRangeAlias (kind : Nat) (which : Bool) :
    Lean.Elab.Term.TermElabM Unit := do
  let x ← actualRawRangeAliasSpec kind which
  Lean.addDecl (.thmDecl {
    name := x.name, levelParams := x.levelNames,
    type := x.type,value := x.value
  })

def auditActualRawRangeAlias (kind : Nat) (which : Bool) :
    Lean.Elab.Term.TermElabM Unit := do
  let x ← actualRawRangeAliasSpec kind which
  let info ← getConstInfo x.name
  unless info.type==x.type && info.levelParams==x.levelNames do
    throwError "wrong actual alias theorem type"
  let ns := Name.str (Name.str Name.anonymous "EPIPaperISexticProj") "E0AlgebraicSpecialization"
  let nm := Name.str ns ("literal_"++x.name.getString!)
  Lean.addDecl (.thmDecl {
    name := nm
    levelParams := info.levelParams
    type := info.type
    value := mkConst x.name (info.levelParams.map Level.param)
  })

run_cmd
  liftTermElabM do
    admitActualRawRangeAlias 0 false
    admitActualRawRangeAlias 0 true

end EPIPaperISexticProj.E0AlgebraicSpecialization
