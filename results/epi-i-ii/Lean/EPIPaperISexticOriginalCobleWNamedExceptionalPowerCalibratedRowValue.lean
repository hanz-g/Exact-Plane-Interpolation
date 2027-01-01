import EPIPaperISexticOriginalCobleWNamedExceptionalPowerRowNativeTotalNamedEvalFunctionHEq
import EPIPaperISexticOriginalCobleWNamedExceptionalPowerRowNativeActualSourceGeneratorHEq
import EPIPaperISexticOriginalCobleWNamedExceptionalPowerRowNativeActualTargetFrameHEq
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
  let _mapGoal := mkApp3 (mkConst ``Eq cLevels) funTyA fnDNamed fnDComp
  let _fcGoal := mkH funTyC fC funTyA fnDComp
  let _faGoal := mkH funTyA fnDNamed funTyA fA
  let sGoal := mkH domC sC domA sA
  let rGoal := mkH ce[0]! ce[2]! ae[0]! ae[2]!
  let fGoal := mkH funTyC fC funTyA fA
  let hFnName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_native_eval_total_HEq
  let .thmInfo hFnInfo ← getConstInfo hFnName
    | throwError "missing checked f original row operand"
  let .ok hFnType := closeRow 15 sc.type fGoal false
    | throwError "cannot close expected f operand type"
  unless hFnInfo.levelParams == sc.levelParams && hFnInfo.type == hFnType do
    throwError "checked f exact raw original operand type differs"
  let hFn := mkAppN (mkConst hFnName levels) xs
  let hSName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_native_source_generator_HEq
  let .thmInfo hSInfo ← getConstInfo hSName
    | throwError "missing checked s original row operand"
  let .ok hSType := closeRow 15 sc.type sGoal false
    | throwError "cannot close expected s operand type"
  unless hSInfo.levelParams == sc.levelParams && hSInfo.type == hSType do
    throwError "checked s exact raw original operand type differs"
  let hS := mkAppN (mkConst hSName levels) xs
  let hRName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_native_target_frame_HEq
  let .thmInfo hRInfo ← getConstInfo hRName
    | throwError "missing checked r original row operand"
  let .ok hRType := closeRow 15 sc.type rGoal false
    | throwError "cannot close expected r operand type"
  unless hRInfo.levelParams == sc.levelParams && hRInfo.type == hRType do
    throwError "checked r exact raw original operand type differs"
  let hR := mkAppN (mkConst hRName levels) xs
  let hRaw := mkAppN (mkConst rawName levels) xs
  let transferName := ``EPISharedActualRowNativeEvalHEqTransport.exact_named_frame_eval_from_checked_operands
  let proof := mkAppN (mkConst transferName cLevels)
    #[domC,domA,ce[0]!,ae[0]!,fC,fA,sC,sA,ce[2]!,ae[2]!,hFn,hS,hR,hRaw]
  let .ok type := closeRow 15 sc.type expectedBody false | throwError "cannot close exact original named row type"
  let .ok value := closeRow 15 sc.type proof true | throwError "cannot close exact original named row proof"
  liftCoreM <| addDecl (Declaration.thmDecl {
    name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_calibrated_row_restricted_value
    levelParams := sc.levelParams
    type := type
    value := value
  })
