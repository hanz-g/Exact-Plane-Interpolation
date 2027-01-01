import EPIPaperISexticOriginalCobleActualManuscriptRankLiteralOperands

/-! Exact old and independently elaborated literal pair propositions.
Only extract the actual same weighted f and paired-row expressions,
the one actual m binder, and the two native readback operands. The
generic congruence below changes a readback function on a fixed domain;
it asserts no actual pair vanishing. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

universe u v w
theorem actual_named_rank_pair_predicate_congr_on_same_domain
    {M : Sort u} {F : Sort v} {R : Sort w}
    (a b : M → R) (g : F → R) (rowsZero : F → Prop)
    (h : ∀ m, a m = b m) :
    (∀ m f, g f = a m → rowsZero f) =
      (∀ m f, g f = b m → rowsZero f) := by
  have e : a = b := funext h
  rw [e]

private def literalPairPeelLam : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .lam _ _ b _ => literalPairPeelLam n b
  | _+1, _ => none

private def literalPairPeelForall : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .forallE _ _ b _ => literalPairPeelForall n b
  | _+1, _ => none

def literalPairCheckedDrop (e : Expr) (start count : Nat) :
    Lean.Elab.Term.TermElabM Expr := do
  if count == 0 then return e
  if (List.range count).any (fun i => e.hasLooseBVar (start-count+i)) then
    throwError "literal pair operand depends on an irrelevant binder"
  return e.lowerLooseBVars start count

private def literalPairDropReadback (e : Expr) : Lean.Elab.Term.TermElabM Expr := do
  let e ← literalPairCheckedDrop e 1 1
  literalPairCheckedDrop e 7 6

def literalPairExactAppSort (e : Expr) : Lean.Elab.Term.TermElabM Level := do
  let .const n us := e.getAppFn | throwError "expected exact literal pair type head"
  let info ← getConstInfo n
  let args := e.getAppArgs
  let some t := literalPairPeelForall args.size (info.type.instantiateLevelParams info.levelParams us)
    | throwError "wrong literal pair type binder count"
  let .sort l := t.instantiateRev args | throwError "expected exact literal pair operand sort"
  return l

structure ActualNamedRankLiteralPairData where
  levelNames : List Name
  us : List Level
  pairTel : Expr
  smallTel : Expr
  canonicalBody : Expr
  literalBody : Expr
  commonBody : Expr
  canonicalProp : Expr
  literalProp : Expr
  mName : Name
  mDom : Expr
  mInfo : BinderInfo
  fName : Name
  fDom : Expr
  fInfo : BinderInfo
  rangeTy : Expr
  eqLevel : Level
  mReadA : Expr
  mReadB : Expr
  fValue : Expr
  rowsZero : Expr
  smallRange : Expr
  smallReadA : Expr
  smallReadB : Expr

def actualNamedRankLiteralPairData : Lean.Elab.Term.TermElabM ActualNamedRankLiteralPairData := do
  let .defnInfo a ← getConstInfo ``CobleNamedRankScope.PairCondition
    | throwError "not actual checked PairCondition"
  let .defnInfo b ← getConstInfo ``CobleNamedRankLiteralScope.PairCondition
    | throwError "not independent literal PairCondition"
  let us := a.levelParams.map Level.param
  unless a.levelParams.length == b.levelParams.length do
    throwError "literal PairCondition universe mismatch"
  let some pb := literalPairPeelLam 12 (a.value.instantiateLevelParams a.levelParams us)
    | throwError "wrong canonical PairCondition telescope"
  let some lb := literalPairPeelLam 12 (b.value.instantiateLevelParams b.levelParams us)
    | throwError "wrong literal PairCondition telescope"
  let .forallE mn mt aRest mbi := pb | throwError "canonical actual m binder"
  let .forallE _ _ bRest _ := lb | throwError "literal actual m binder"
  let .forallE fn ft (.forallE _ ae ar _) fbi := aRest
    | throwError "canonical weighted f and raw equality binders"
  let .forallE _ lft (.forallE _ be br _) _ := bRest
    | throwError "literal weighted f and raw equality binders"
  let some (ra,al,av) := ae.eq? | throwError "canonical raw coefficient equality"
  let some (rb,bl,bv) := be.eq? | throwError "literal raw coefficient equality"
  let .const eqName [eqL] := ae.getAppFn | throwError "actual Eq universe"
  unless eqName == ``Eq do throwError "not actual Eq"
  unless ft == lft && ra == rb && al == bl && ar == br do
    throwError "literal independent algebraic operands need a separate exact transport"
  let ft0 ← literalPairCheckedDrop ft 1 1
  let range ← literalPairCheckedDrop ra 2 2
  let av0 ← literalPairCheckedDrop av 1 1
  let bv0 ← literalPairCheckedDrop bv 1 1
  let al0 ← literalPairCheckedDrop al 2 1
  let ar0 ← literalPairCheckedDrop ar 1 1
  let ar0 ← literalPairCheckedDrop ar0 2 1
  let mt0 ← literalPairCheckedDrop mt 6 6
  let some smallTel := actualRawRangeCloseAs false 6 a.type (.forallE mn mt0 (.sort .zero) mbi)
    | throwError "small actual K,d,t,m telescope"
  let args := (List.range 12).reverse.toArray.map mkBVar
  return {
    levelNames := a.levelParams, us := us, pairTel := a.type, smallTel := smallTel,
    canonicalBody := pb, literalBody := lb, commonBody := .forallE mn mt bRest mbi,
    canonicalProp := mkAppN (mkConst ``CobleNamedRankScope.PairCondition us) args,
    literalProp := mkAppN (mkConst ``CobleNamedRankLiteralScope.PairCondition us) args,
    mName := mn, mDom := mt, mInfo := mbi, fName := fn, fDom := ft0, fInfo := fbi,
    rangeTy := range, eqLevel := eqL, mReadA := av0, mReadB := bv0, fValue := al0,
    rowsZero := ar0, smallRange := ← literalPairDropReadback ra,
    smallReadA := ← literalPairDropReadback av, smallReadB := ← literalPairDropReadback bv }

structure ActualNamedRankLiteralPairLeafSpec where
  name : Name
  levelNames : List Name
  type : Expr
  value : Expr

def actualNamedRankLiteralPairLeafSpec (k : Nat) :
    Lean.Elab.Term.TermElabM ActualNamedRankLiteralPairLeafSpec := do
  let D ← actualNamedRankLiteralPairData
  let mk := fun leaf tel n prop proof =>
    match actualRawRangeCloseAs false n tel prop, actualRawRangeCloseAs true n tel proof with
    | some t, some v => some ({
        name := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization leaf,
        levelNames := D.levelNames, type := t, value := v } : ActualNamedRankLiteralPairLeafSpec)
    | _, _ => none
  if k == 3 then
    -- Only change the actual m binder type, not one bit of the literal body.
    let prop := mkApp3 (mkConst ``Eq [Level.succ .zero]) (.sort .zero) D.commonBody D.literalProp
    let value := mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (.sort .zero) D.commonBody
    let some d := mk "actual_named_rank_literal_pair_common_domain_eq" D.pairTel 12 prop value
      | throwError "literal common-domain proposition closure"
    return d
  let a ← actualNamedRankPairReadbackArguments D.smallReadA
  let b ← actualNamedRankPairReadbackArguments D.smallReadB
  let (n,start,count,lhs,rhs,ta,tb,hetero,leaf) := match k with
    | 0 => (4,3,3,a.args[4]!,b.args[4]!,a.arcType,b.arcType,false,"actual_named_rank_literal_pair_arc_eq")
    | 1 => (6,1,1,a.args[7]!,b.args[7]!,a.chartType,b.chartType,true,"actual_named_rank_literal_pair_chart_heq")
    | _ => (7,0,0,a.morphism,b.morphism,a.morphismType,b.morphismType,true,"actual_named_rank_literal_pair_mapped_hom_heq")
  let lhs ← literalPairCheckedDrop lhs start count
  let rhs ← literalPairCheckedDrop rhs start count
  let ta ← literalPairCheckedDrop ta start count
  let tb ← literalPairCheckedDrop tb start count
  let (prop,proof) ← if hetero then do
    let la ← literalPairExactAppSort ta
    let lb ← literalPairExactAppSort tb
    unless la == lb do throwError "different literal native operand universes"
    pure (mkAppN (mkConst ``HEq [la]) #[ta,lhs,tb,rhs], mkApp2 (mkConst ``HEq.refl [la]) ta lhs)
  else
    pure (mkApp3 (mkConst ``Eq [D.eqLevel]) ta lhs rhs, mkApp2 (mkConst ``Eq.refl [D.eqLevel]) ta lhs)
  let some d := mk leaf D.smallTel n prop proof
    | throwError "literal actual pair alias closure"
  return d

def admitActualNamedRankLiteralPairLeaf (k : Nat) : Lean.Elab.Term.TermElabM Unit := do
  let d ← actualNamedRankLiteralPairLeafSpec k
  Lean.addDecl (.thmDecl {
    name := d.name, levelParams := d.levelNames, type := d.type, value := d.value
  })

def auditActualNamedRankLiteralPairLeaf (k : Nat) : Lean.Elab.Term.TermElabM Unit := do
  let d ← actualNamedRankLiteralPairLeafSpec k
  let i ← getConstInfo d.name
  unless i.type == d.type && i.levelParams == d.levelNames do
    throwError "wrong exact literal pair operand equality"
  Lean.addDecl (.thmDecl {
    name := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization ("literal_" ++ d.name.getString!),
    levelParams := d.levelNames, type := d.type,
    value := mkConst d.name (d.levelNames.map Level.param)
  })

run_cmd
  liftTermElabM do
    let D ← actualNamedRankLiteralPairData
    discard <| actualNamedRankPairReadbackArguments D.smallReadA
    discard <| actualNamedRankPairReadbackArguments D.smallReadB
    for k in [0,1,2,3] do
      discard <| actualNamedRankLiteralPairLeafSpec k

end EPIPaperISexticProj.E0AlgebraicSpecialization
