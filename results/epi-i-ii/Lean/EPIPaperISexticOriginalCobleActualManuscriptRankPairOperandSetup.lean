import EPIPaperISexticOriginalCobleActualManuscriptNamedRankProps
import Lean.Elab.Command

/-! Syntax-only readback of the genuinely checked Scope pair propositions and the original
actual q-representative equation. Extract the exact operands before comparing any native
geometric aliases. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

private def namedPairPeelLam : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .lam _ _ b _ => namedPairPeelLam n b
  | _+1, _ => none

private def namedPairPeelForall : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .forallE _ _ b _ => namedPairPeelForall n b
  | _+1, _ => none

private def namedPairCheckedDrop (e : Expr) (start count : Nat) :
    Lean.Elab.Term.TermElabM Expr := do
  if count==0 then return e
  if (List.range count).any (fun i => e.hasLooseBVar (start-count+i)) then
    throwError "actual named-rank pair operand depends on an irrelevant binder"
  return e.lowerLooseBVars start count

private def namedPairScopeDrop (e : Expr) : Lean.Elab.Term.TermElabM Expr := do
  let x ← namedPairCheckedDrop e 1 1
  namedPairCheckedDrop x 7 6

structure ActualNamedRankPairOperandData where
  levelNames : List Name
  us : List Level
  tel : Expr
  pairTel : Expr
  pairBody : Expr
  representativePairBody : Expr
  T : Expr
  eqLevel : Level
  scopeReadback : Expr
  originalReadback : Expr
  scopeRepresentative : Expr
  originalRepresentative : Expr
  originalRepEqProof : Expr

/-- Extract the actual two pair propositions, and each polynomial
operand in the small K,d,t,m telescope. -/
def actualNamedRankPairOperandData : Lean.Elab.Term.TermElabM ActualNamedRankPairOperandData := do
  let D ← actualRawRangeKernelData
  let q ← getConstInfo ``original_Coble_actual_extending_residue_polynomial_on_representative
  let .defnInfo p ← getConstInfo ``CobleNamedRankScope.PairCondition
    | throwError "not the checked actual PairCondition definition"
  let .defnInfo rp ← getConstInfo ``CobleNamedRankScope.RepresentativePairCondition
    | throwError "not the checked actual RepresentativePairCondition definition"
  let us := q.levelParams.map Level.param
  unless p.levelParams.length==us.length && rp.levelParams.length==us.length &&
      D.us==us do throwError "actual named-rank pair universe mismatch"
  let some pb := namedPairPeelLam 12 (p.value.instantiateLevelParams p.levelParams us)
    | throwError "wrong actual PairCondition small parameter telescope"
  let some rb := namedPairPeelLam 12 (rp.value.instantiateLevelParams rp.levelParams us)
    | throwError "wrong actual RepresentativePairCondition parameter telescope"
  let some pe := namedPairPeelForall 2 pb | throwError "wrong actual raw m,f telescope"
  let some re := namedPairPeelForall 2 rb | throwError "wrong actual residue m,f telescope"
  let .forallE _ peq _ _ := pe | throwError "missing actual raw coefficient equality"
  let .forallE _ req _ _ := re | throwError "missing actual residue coefficient equality"
  let some (_,_,pr) := peq.eq? | throwError "not the actual raw equality"
  let some (_,_,rr) := req.eq? | throwError "not the actual residue equality"
  let pr ← namedPairScopeDrop pr
  let rr ← namedPairScopeDrop rr
  let ql ← namedPairCheckedDrop D.leftPoly 3 2
  let qr ← namedPairCheckedDrop D.rawPoly 3 2
  let ty ← namedPairCheckedDrop D.T 3 2
  let hp ← namedPairCheckedDrop D.hq 3 2
  return {
    levelNames := q.levelParams, us := us, tel := q.type,
    pairTel := p.type.instantiateLevelParams p.levelParams us,
    pairBody := pb, representativePairBody := rb,
    T := ty, eqLevel := D.eqLevel,
    scopeReadback := pr, originalReadback := qr,
    scopeRepresentative := rr, originalRepresentative := ql,
    originalRepEqProof := hp
  }

private def namedPairExactAppDomain (e : Expr) (i : Nat) :
    Lean.Elab.Term.TermElabM Expr := do
  let .const n us := e.getAppFn | throwError "expected exact actual readback constant"
  let info ← getConstInfo n
  let some t := namedPairPeelForall i (info.type.instantiateLevelParams info.levelParams us)
    | throwError "wrong actual readback argument count"
  let .forallE _ a _ _ := t | throwError "missing exact actual argument domain"
  return a.instantiateRev (e.getAppArgs.extract 0 i)

private def namedPairExactAppSort (e : Expr) : Lean.Elab.Term.TermElabM Level := do
  let .const n us := e.getAppFn | throwError "expected actual operand type head"
  let info ← getConstInfo n
  let args := e.getAppArgs
  let some t := namedPairPeelForall args.size (info.type.instantiateLevelParams info.levelParams us)
    | throwError "wrong actual operand type binder count"
  let .sort l := t.instantiateRev args | throwError "expected exact actual operand sort"
  return l

structure ActualNamedRankPairReadbackArguments where
  args : Array Expr
  morphism : Expr
  arcType : Expr
  chartType : Expr
  morphismType : Expr

def actualNamedRankPairReadbackArguments (e : Expr) :
    Lean.Elab.Term.TermElabM ActualNamedRankPairReadbackArguments := do
  unless e.getAppFn.isConstOf ``DFunLike.coe && e.getAppNumArgs==6 do
    throwError "not the exact actual raw native W readback application"
  let a := e.getAppArgs
  let r := a[4]!
  unless r.getAppFn.isConstOf ``originalCobleActualWPolynomialReadback &&
      r.getAppNumArgs==8 do throwError "not the actual W polynomial readback"
  return {
    args := r.getAppArgs, morphism := a[5]!,
    arcType := ← namedPairExactAppDomain r 4,
    chartType := ← namedPairExactAppDomain r 7,
    morphismType := a[1]!
  }

structure ActualNamedRankPairAliasSpec where
  name : Name
  levelNames : List Name
  type : Expr
  value : Expr

/-- A separate small kernel declaration type/proof for each of the actual
arc, chart, mapped morphism, and q-representative aliases. -/
def actualNamedRankPairAliasSpec (kind : Nat) :
    Lean.Elab.Term.TermElabM ActualNamedRankPairAliasSpec := do
  let D ← actualNamedRankPairOperandData
  let a ← actualNamedRankPairReadbackArguments D.scopeReadback
  let b ← actualNamedRankPairReadbackArguments D.originalReadback
  let (n,start,count,lhs,rhs,ta,tb,hetero,leaf) :=
    match kind with
    | 0 => (4,3,3,a.args[4]!,b.args[4]!,a.arcType,b.arcType,false,"actual_named_rank_pair_arc_eq")
    | 1 => (6,1,1,a.args[7]!,b.args[7]!,a.chartType,b.chartType,true,"actual_named_rank_pair_chart_heq")
    | 2 => (7,0,0,a.morphism,b.morphism,a.morphismType,b.morphismType,true,"actual_named_rank_pair_mapped_hom_heq")
    | _ => (7,0,0,D.scopeRepresentative,D.originalRepresentative,D.T,D.T,false,"actual_named_rank_pair_representative_eq")
  let lhs ← namedPairCheckedDrop lhs start count
  let rhs ← namedPairCheckedDrop rhs start count
  let ta ← namedPairCheckedDrop ta start count
  let tb ← namedPairCheckedDrop tb start count
  let (prop,proof) ← if hetero then do
    let la ← namedPairExactAppSort ta
    let lb ← namedPairExactAppSort tb
    unless la==lb do throwError "different actual operand universes"
    pure (mkAppN (mkConst ``HEq [la]) #[ta,lhs,tb,rhs],
      mkApp2 (mkConst ``HEq.refl [la]) ta lhs)
  else
    pure (mkApp3 (mkConst ``Eq [D.eqLevel]) ta lhs rhs,
      mkApp2 (mkConst ``Eq.refl [D.eqLevel]) ta lhs)
  let some t := actualRawRangeCloseAs false n D.tel prop | throwError "actual rank-pair alias type closure"
  let some value := actualRawRangeCloseAs true n D.tel proof | throwError "actual rank-pair alias proof closure"
  let ns := Name.str (Name.str Name.anonymous "EPIPaperISexticProj") "E0AlgebraicSpecialization"
  return {
    name := Name.str ns leaf,levelNames := D.levelNames,
    type := t,value := value
  }

def admitActualNamedRankPairAlias (kind : Nat) : Lean.Elab.Term.TermElabM Unit := do
  let x ← actualNamedRankPairAliasSpec kind
  Lean.addDecl (.thmDecl {name := x.name,levelParams := x.levelNames,type := x.type,value := x.value})

def auditActualNamedRankPairAlias (kind : Nat) : Lean.Elab.Term.TermElabM Unit := do
  let x ← actualNamedRankPairAliasSpec kind
  let i ← getConstInfo x.name
  unless i.type==x.type && i.levelParams==x.levelNames do
    throwError "wrong literal actual rank-pair alias type"
  let ns := Name.str (Name.str Name.anonymous "EPIPaperISexticProj") "E0AlgebraicSpecialization"
  Lean.addDecl (.thmDecl {
    name := Name.str ns ("literal_"++x.name.getString!),
    levelParams := i.levelParams,type := i.type,value := mkConst x.name (i.levelParams.map Level.param)
  })

run_cmd
  liftTermElabM do
    let d ← actualNamedRankPairOperandData
    discard <| actualNamedRankPairReadbackArguments d.scopeReadback
    discard <| actualNamedRankPairReadbackArguments d.originalReadback
end EPIPaperISexticProj.E0AlgebraicSpecialization
