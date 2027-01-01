import EPISharedActualOriginalRowEvalFunctionBridge
import EPIPaperISexticOriginalCobleWNamedExceptionalPowerRowNativeCoercedLocalFunctionEq
import EPIPaperISexticOriginalCobleWNamedExceptionalPowerRowNativeRawCompositeFunctionHEq
import EPIPaperISexticOriginalCobleWNamedExceptionalPowerRowNativeNamedFunctionHEq
import Lean

/-! Combine the Coble row statement with the composite and comparison equalities. The argument
identifies the specified operand with its evaluation. -/
open Lean Elab Command EPISharedActualRowRawCompositeHelpers
set_option autoImplicit false

private partial def nativeCoercionValueArrows (appName : Name) (e : Expr) : Array Expr :=
  if e.consumeMData.isAppOfArity appName 5 then #[e.consumeMData]
  else
    match e with
    | .app f a => nativeCoercionValueArrows appName a ++ nativeCoercionValueArrows appName f
    | .proj _ _ x => nativeCoercionValueArrows appName x
    | .mdata _ x => nativeCoercionValueArrows appName x
    | _ => #[]

-- Only application/projection syntax in the literal morphism argument.
-- Never descend under binders, so replacing with a lifted bvar is
-- capture-free. Count exact occurrences and require uniqueness.
private partial def replaceNativeCoercionValue
    (needle replacement e : Expr) : Expr × Nat :=
  if e.consumeMData == needle.consumeMData then (replacement,1)
  else
    match e with
    | .app f a =>
      let (f',n) := replaceNativeCoercionValue needle replacement f
      let (a',m) := replaceNativeCoercionValue needle replacement a
      (.app f' a',n+m)
    | .proj n i x =>
      let (x',k) := replaceNativeCoercionValue needle replacement x
      (.proj n i x',k)
    | .mdata md x =>
      let (x',k) := replaceNativeCoercionValue needle replacement x
      (.mdata md x',k)
    | _ => (e,0)

set_option maxRecDepth 1600 in
run_cmd do
  let schema := ``EPIPaperISexticProj.E0AlgebraicSpecialization.Literal.literal_original_Coble_W_named_exceptional_power_calibrated_row_restricted_value_statement
  let rawName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_calibrated_row_raw_composite_value
  let localName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_comparison_app
  let cmpName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.originalActualWNamedExceptionalPowerComparison
  let appName := ``AlgebraicGeometry.Scheme.Modules.Hom.app
  let .defnInfo sc ← getConstInfo schema | throwError "missing independently checked literal A"
  let .thmInfo rawInfo ← getConstInfo rawName | throwError "missing actually checked raw C"
  let .thmInfo localInfo ← getConstInfo localName | throwError "missing actual local D"
  unless rawInfo.levelParams == sc.levelParams && localInfo.levelParams.length == sc.levelParams.length do
    throwError "original row universe parameters differ"
  let levels := sc.levelParams.map Level.param
  let xs : Array Expr := (List.range 15).toArray.map (fun i => mkBVar (14-i))
  let mut aTy := sc.type
  let mut av := sc.value
  for _ in List.range 15 do
    let .forallE _ ad ar abi := aTy.consumeMData | throwError "A schema must have fifteen original domains"
    let .lam _ vd vr vbi := av.consumeMData | throwError "A schema must have fifteen original lambda bodies"
    unless ad == vd && abi == vbi do throwError "actual independent A binder mismatch"
    aTy := ar
    av := vr
  unless aTy.consumeMData == .sort .zero do throwError "A schema must end in Prop"
  let expectedBody := zetaHead av
  let .ok rawBody := instTelescope rawInfo.type xs | throwError "raw original C fifteen-binder telescope"
  let .ok checkedRawType := closeRow 15 sc.type rawBody false | throwError "cannot close raw original C"
  unless checkedRawType == rawInfo.type do throwError "strict C raw binder domains differ from independent A"
  unless rawBody.isAppOfArity ``Eq 3 && expectedBody.isAppOfArity ``Eq 3 do
    throwError "actual C and A must be native section Eq"
  let ce := rawBody.getAppArgs
  let ae := expectedBody.getAppArgs
  let .const _ cLevels := rawBody.getAppFn | throwError "raw C Eq head not constant"
  let .const _ aLevels := expectedBody.getAppFn | throwError "original A Eq head not constant"
  unless cLevels == aLevels && cLevels.length == 1 do throwError "actual section Eq levels differ"
  let _u := cLevels.head!
  let .app fC sC := ce[1]!.consumeMData | throwError "raw C lhs is not native evaluation"
  let .app fA sA := ae[1]!.consumeMData | throwError "original A lhs is not native evaluation"
  let coeName := ``DFunLike.coe
  unless fC.isAppOfArity coeName 5 && fA.isAppOfArity coeName 5 do
    throwError "unexpected ordinary native function coercion shape"
  let fCa := fC.getAppArgs
  let fAa := fA.getAppArgs
  let morphC := fCa[4]!
  let morphA := fAa[4]!
  let cardC := nativeCoercionValueArrows appName morphC
  let cardA := nativeCoercionValueArrows appName morphA
  unless cardC.size == 1 && cardA.size == 1 do
    throwError "native morphism coercion value must have one literal actual Hom.app occurrence"
  let rawArrow := cardC[0]!
  let namedArrowA := cardA[0]!
  let actualOpen := rawArrow.getAppArgs[4]!
  let localArgs := #[xs[0]!,xs[1]!,xs[2]!,xs[3]!,xs[4]!,actualOpen]
  let .ok localBody := instTelescope
      (localInfo.type.instantiateLevelParams localInfo.levelParams levels) localArgs
    | throwError "actual D local comparison binder mismatch"
  unless localBody.isAppOfArity ``Eq 3 do throwError "D local comparison not native Eq"
  let de := localBody.getAppArgs
  let .const _ dLevels := localBody.getAppFn | throwError "D Eq head not constant"
  unless dLevels.length == 1 do throwError "unexpected D Eq universe"
  let namedArrowD := de[1]!
  let composedArrowD := de[2]!
  unless namedArrowD.isAppOfArity appName 5 && composedArrowD.isAppOfArity appName 5 do
    throwError "D must be actual native Hom.app endpoints"
  unless (Lean.Expr.find? (fun x => x.isAppOfArity cmpName 5) namedArrowD).isSome &&
      (Lean.Expr.find? (fun x => x.isAppOfArity cmpName 5) namedArrowA).isSome do
    throwError "wrong actual named comparison"
  let domC := fCa[1]!
  let domA := fAa[1]!
  let funTyC := Expr.forallE Name.anonymous domC (ce[0]!.liftLooseBVars 0 1) .default
  let funTyA := Expr.forallE Name.anonymous domA (ae[0]!.liftLooseBVars 0 1) .default
  let (morphNamedD,nNamed) := replaceNativeCoercionValue namedArrowA namedArrowD morphA
  let (morphCompD,nComp) := replaceNativeCoercionValue namedArrowA composedArrowD morphA
  let (morphVar,nVar) := replaceNativeCoercionValue (namedArrowA.liftLooseBVars 0 1)
    (mkBVar 0) (morphA.liftLooseBVars 0 1)
  unless nNamed == 1 && nComp == 1 && nVar == 1 do
    throwError "exact unique actual native Hom.app nested coercion value replacement failed"
  let fnDNamed := mkAppN fA.getAppFn (fAa.set! 4 morphNamedD)
  let fnDComp := mkAppN fA.getAppFn (fAa.set! 4 morphCompD)
  let phiArgs := (fAa.map (fun x => x.liftLooseBVars 0 1)).set! 4 morphVar
  let phiBody := mkAppN (fA.getAppFn.liftLooseBVars 0 1) phiArgs
  unless phiBody.instantiate1 namedArrowD == fnDNamed && phiBody.instantiate1 composedArrowD == fnDComp do
    throwError "exact nested coercion function map beta readback failed"
  let _phi := Expr.lam Name.anonymous de[0]! phiBody .default
  let mkH := fun A a B b => mkApp4 (mkConst ``HEq cLevels) A a B b
  let _mkR := fun A a => mkApp2 (mkConst ``HEq.refl cLevels) A a
  let _dGoal := localBody
  let mapGoal := mkApp3 (mkConst ``Eq cLevels) funTyA fnDNamed fnDComp
  let fcGoal := mkH funTyC fC funTyA fnDComp
  let faGoal := mkH funTyA fnDNamed funTyA fA
  let _sGoal := mkH domC sC domA sA
  let _rGoal := mkH ce[0]! ce[2]! ae[0]! ae[2]!
  let fGoal := mkH funTyC fC funTyA fA
  let hMapName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_native_coerced_eval_named_composite_eq
  let .thmInfo hMapInfo ← getConstInfo hMapName
    | throwError "missing checked map original row operand"
  let .ok hMapType := closeRow 15 sc.type mapGoal false
    | throwError "cannot close expected map operand type"
  unless hMapInfo.levelParams == sc.levelParams && hMapInfo.type == hMapType do
    throwError "checked map exact raw original operand type differs"
  let hMap := mkAppN (mkConst hMapName levels) xs
  let hCName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_native_raw_composite_function_HEq
  let .thmInfo hCInfo ← getConstInfo hCName
    | throwError "missing checked fc original row operand"
  let .ok hCType := closeRow 15 sc.type fcGoal false
    | throwError "cannot close expected fc operand type"
  unless hCInfo.levelParams == sc.levelParams && hCInfo.type == hCType do
    throwError "checked fc exact raw original operand type differs"
  let hC := mkAppN (mkConst hCName levels) xs
  let hAName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_native_named_function_HEq
  let .thmInfo hAInfo ← getConstInfo hAName
    | throwError "missing checked fa original row operand"
  let .ok hAType := closeRow 15 sc.type faGoal false
    | throwError "cannot close expected fa operand type"
  unless hAInfo.levelParams == sc.levelParams && hAInfo.type == hAType do
    throwError "checked fa exact raw original operand type differs"
  let hA := mkAppN (mkConst hAName levels) xs
  let bridgeName := ``EPISharedActualOriginalRowEvalFunctionBridge.heq_through_checked_reverse_eq
  let proof := mkAppN (mkConst bridgeName cLevels)
    #[funTyC,funTyA,funTyA,fC,fnDNamed,fnDComp,fA,hC,hMap,hA]
  let .ok type := closeRow 15 sc.type fGoal false | throwError "cannot close exact original named row type"
  let .ok value := closeRow 15 sc.type proof true | throwError "cannot close exact original named row proof"
  liftCoreM <| addDecl (Declaration.thmDecl {
    name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_native_eval_total_HEq
    levelParams := sc.levelParams
    type := type
    value := value
  })
