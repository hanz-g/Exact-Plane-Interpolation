import EPIPaperISexticOriginalCobleActualNamedFiniteReadbackRawPredicates
import EPIPaperISexticOriginalCobleActualExtendingResiduePolynomialLinear
import EPIPaperISexticOriginalCobleOldWeightedSpaceMembership
import Lean.Elab.Command

/-! Direct alternative to the named coefficient operand transport.
The residue quotient's independently verified representative equation
already identifies its polynomial with the literal raw W coefficient
on the actual original extending morphism. Both raw box and all
twenty weights have independently checked exact proofs. Compose these
only on that actual polynomial and transport membership to the
actual quotient representative. No native geometry is re-elaborated,
and no numerical rank or new hypothesis is introduced. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
private def peel : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .forallE _ _ b _ => peel n b
  | _+1, _ => none

def actualRawRangeCloseAs (isLambda : Bool) :
    Nat → Expr → Expr → Option Expr
  | 0, _, body => some body
  | n+1, .forallE name dom b bi, body => do
      let rest ← actualRawRangeCloseAs isLambda n b body
      return if isLambda then .lam name dom rest bi else .forallE name dom rest bi
  | _+1, _, _ => none

private partial def zetaHead (e : Expr) : Expr :=
  match e with
  | .letE _ _ v b _ => zetaHead (b.instantiate1 v)
  | _ => e

/-- Representative operands under the nine binders, given as syntax. -/
structure ActualRawRangeKernelData where
  levelNames : List Name
  us : List Level
  tel : Expr
  T : Expr
  leftPoly : Expr
  rawPoly : Expr
  hb : Expr
  hw : Expr
  hq : Expr
  baseArgs : Array Expr
  boxProp : Expr
  weightProp : Expr
  rawBoxProp : Expr
  rawWeightProp : Expr
  rawMemberProp : Expr
  fullArgs : Array Expr
  eqLevel : Level

def actualRawRangeKernelData : Lean.Elab.Term.TermElabM ActualRawRangeKernelData := do
    let bName := ``literal_held_actual_finite_readback_box_raw
    let wName := ``literal_held_actual_extending_readback_weight_raw
    let qName := ``original_Coble_actual_extending_residue_polynomial_on_representative
    let sName := ``original_Coble_old_weighted_space_mem_of_box_and_divisibilities
    let bInfo ← getConstInfo bName
    let wInfo ← getConstInfo wName
    let qInfo ← getConstInfo qName
    let sInfo ← getConstInfo sName
    let us := bInfo.levelParams.map Level.param
    unless qInfo.levelParams == bInfo.levelParams && wInfo.levelParams == bInfo.levelParams &&
        sInfo.levelParams.length == us.length do
      throwError "raw quotient and literal predicate universe names require exact alignment"
    let some mb := peel 6 qInfo.type | throwError "wrong literal original quotient telescope"
    let .forallE mName mType _ bi := mb | throwError "missing actual extending Hom binder"
    let tail : Expr := .forallE mName (mType.liftLooseBVars 0 2) (mkSort .zero) bi
    let some tel := actualRawRangeCloseAs false 8 bInfo.type tail | throwError "wrong original raw representative closure"
    let some qt₀ := peel 7 qInfo.type | throwError "wrong literal representative equation telescope"
    let qt := zetaHead (qt₀.liftLooseBVars 1 2)
    let some (T,l,F) := qt.eq? | throwError "wrong actual residue representative equation"
    let wa := F.getAppArgs
    unless wa.size≥2 &&
        wa[wa.size-2]!.getAppFn.isConstOf ``originalCobleActualWPolynomialReadback do
      throwError "not exact raw actual W polynomial on the actual quotient representative"
    let wm := wa.back!
    let params := #[mkBVar 8,mkBVar 7,mkBVar 6,mkBVar 5,mkBVar 4,mkBVar 3]
    let qm := params ++ #[mkBVar 0]
    let ba := params ++ #[mkBVar 2,mkBVar 1,wm]
    let hb := mkAppN (mkConst bName us) ba
    let hw := mkAppN (mkConst wName us) qm
    let hq := mkAppN (mkConst qName us) qm
    let q₀ := mkApp2 (mkConst ``Nat.div) (mkBVar 4) (mkNatLit 6)
    let sa₀ := params.extract 0 4 ++ #[mkBVar 2,q₀,mkBVar 3,F]
    let some sTail := peel 8 sInfo.type | throwError "wrong original weighted-space premises"
    let .forallE _ bProp rest _ := sTail | throwError "missing literal coefficient box premise"
    let .forallE _ wProp _ _ := rest | throwError "missing literal all-20 weighted premise"
    let boxProp := (bProp.instantiateLevelParams sInfo.levelParams us).instantiateRev sa₀
    let weightProp := (wProp.instantiateLevelParams sInfo.levelParams us).instantiateRev (sa₀.push hb)
    let some bBody := peel 9 bInfo.type | throwError "wrong actual box literal telescope"
    let some wBody := peel 7 wInfo.type | throwError "wrong actual weighted literal telescope"
    let rawB := zetaHead (bBody.instantiateRev ba)
    let rawW := zetaHead (wBody.instantiateRev qm)
    let some sBody := peel 10 sInfo.type | throwError "wrong literal weighted-space telescope"
    let propRaw := (sBody.instantiateLevelParams sInfo.levelParams us).instantiateRev (sa₀ ++ #[hb,hw])
    unless propRaw.getAppFn.isConstOf ``Membership.mem && propRaw.getAppArgs.back! == F do
      throwError "wrong actual old weighted polynomial predicate"
    let .const _ [eqLevel] := qt.getAppFn | throwError "wrong original quotient equality universe"
    return {
      levelNames := bInfo.levelParams, us := us, tel := tel, T := T, leftPoly := l,
      rawPoly := F, hb := hb, hw := hw, hq := hq, baseArgs := sa₀,
      boxProp := boxProp, weightProp := weightProp, rawBoxProp := rawB, rawWeightProp := rawW,
      rawMemberProp := propRaw,
      fullArgs := (List.range 9).reverse.toArray.map mkBVar, eqLevel := eqLevel
    }

run_cmd
  liftTermElabM do
    let D ← actualRawRangeKernelData
    let .forallE _ _ _ _ := D.rawWeightProp | throwError "raw weight not universally labeled"
    pure ()

end EPIPaperISexticProj.E0AlgebraicSpecialization
