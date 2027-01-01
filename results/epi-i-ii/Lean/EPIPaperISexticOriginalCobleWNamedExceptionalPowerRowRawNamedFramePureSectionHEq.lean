import EPISharedActualRowNativeEvalHEqTransport
import EPIPaperISexticOriginalCobleWNamedExceptionalPowerRowRawNamedFrameSourceFrameHEq
import EPIPaperISexticOriginalCobleWNamedExceptionalPowerRowRawNamedFramePureMapHEq
import EPIPaperISexticOriginalCobleWNamedExceptionalPowerRowRawNamedFramePureCarrierEq
import Lean

/-! On the fifteen parameters of this row, combine the three generator and frame equalities with
the restriction and tensor comparison. This gives the composite arrow. Evaluation of the
ComparisonData isomorphism is a separate step. -/
open Lean Elab Command
set_option autoImplicit false

open EPISharedActualRowRawCompositeHelpers

set_option maxRecDepth 1600 in
run_cmd do
  let schema := ``EPIPaperISexticProj.E0AlgebraicSpecialization.Literal.literal_original_Coble_W_named_exceptional_power_calibrated_row_restricted_value_statement
  let pName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_pulled_generator_value_raw
  let eName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_normal_calibrated_row_actual_generator_restricted_value
  let bName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_named_frame_value_raw
  let compName := ``EPI.ActualNativeRegularIdealTensorPower.native_site_tensor_power_composite_restricted_generator_value
  let outName := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_raw_B_pure_section_HEq
  let .defnInfo sc ← getConstInfo schema | throwError "missing original independent row schema"
  let .thmInfo comp ← getConstInfo compName | throwError "missing admitted exact native composite theorem"
  let levels := sc.levelParams.map Level.param
  let .thmInfo pInfo ← getConstInfo pName | throwError "missing exact pulled row theorem"
  let .thmInfo eInfo ← getConstInfo eName | throwError "missing exact calibrated row theorem"
  let .thmInfo bInfo ← getConstInfo bName | throwError "missing exact named row frame theorem"
  let xs : Array Expr := (List.range 15).toArray.map (fun i => mkBVar (14-i))
  let pa := #[xs[0]!,xs[1]!,xs[2]!,xs[3]!,xs[4]!,xs[7]!,xs[8]!,xs[9]!,xs[10]!]
  let ea := #[xs[0]!,xs[1]!,xs[2]!,xs[3]!,xs[5]!,xs[6]!,xs[7]!,xs[8]!,xs[9]!,xs[10]!,xs[11]!,xs[12]!,xs[13]!,xs[14]!]
  let ba := #[xs[0]!,xs[1]!,xs[2]!,xs[3]!,xs[4]!,xs[5]!,xs[6]!,xs[11]!,xs[12]!]
  let .ok (hp,pe) := checkedEqBody pInfo pName levels pa | throwError "pulled row raw identity mismatch"
  let .ok (he,ee) := checkedEqBody eInfo eName levels ea | throwError "calibrated row raw identity mismatch"
  let .ok (hb,be) := checkedEqBody bInfo bName levels ba | throwError "named row raw identity mismatch"
  let .ok (pArrow,aIso) := arrowAndIso ``AlgebraicGeometry.Scheme.Modules.Hom.app pe[1]!
    ``EPIPaperISexticProj.E0AlgebraicSpecialization.originalActualWNamedNormalPulledPowerTensorIso 5
    | throwError "pulled row actual arrow mismatch"
  let .ok (eArrow,eIso) := arrowAndIso ``AlgebraicGeometry.Scheme.Modules.Hom.app ee[1]!
    ``EPIPaperISexticProj.E0AlgebraicSpecialization.originalActualWNamedNormalPairComparison 4
    | throwError "calibrated row actual arrow mismatch"
  let .ok (bArrow,bIso) := arrowAndIso ``AlgebraicGeometry.Scheme.Modules.Hom.app be[1]!
    ``EPIPaperISexticProj.E0AlgebraicSpecialization.originalActualWNamedNormalTensorPowerFrameIso 5
    | throwError "named row actual arrow mismatch"
  let .ok ps := pureArgs ``EPI.ActualNativeRegularIdealTensorPower.nativeSiteTensorPowerPureSection pe[1]! | throwError "pulled row pure section absent"
  let .ok bs := pureArgs ``EPI.ActualNativeRegularIdealTensorPower.nativeSiteTensorPowerPureSection be[1]! | throwError "named row pure section absent"
  unless ps[4]! == xs[4]! && bs[4]! == xs[4]! do
    throwError "not the same original natural tensor exponent"
  let nm := ``CategoryTheory.homOfLE
  let some inclusion := Lean.Expr.find? (fun x =>
    x.isAppOfArity nm 5 && x.getAppArgs[4]! == xs[13]!) ee[1]!
    | throwError "missing the exact original smaller-open inclusion h1"
  -- All objects, isomorphisms, source/target sections and actual
  -- inclusion are read from the existing native equalities.
  -- The raw proof application below checks all three premises
  -- against precisely those generic composite inputs.
  let compArgs := #[ps[0]!,ps[1]!,eArrow[2]!,pArrow[2]!,bArrow[2]!,
    ps[2]!,eArrow[4]!,inclusion,xs[4]!,aIso,eIso,bIso,
    ps[3]!,pe[2]!,ee[2]!,be[2]!,hp,he,hb]
  let .ok fullPartial := instTelescope comp.type (compArgs.extract 0 16)
    | throwError "missing exact generic composite three-premise telescope"
  let .ok before := instTelescope fullPartial #[hp,he]
    | throwError "missing actual earlier composite premise telescope"
  let .forallE _ premiseBody _ _ := before.consumeMData
    | throwError "missing exact generic composite named-frame premise"
  let .ok actualBody := instTelescope bInfo.type ba
    | throwError "missing literal original B row equality"
  unless actualBody.isAppOfArity ``Eq 3 && premiseBody.consumeMData.isAppOfArity ``Eq 3 do
    throwError "both actual B and exact generic named-frame premise must be native Eq"
  let want := premiseBody.getAppArgs
  let .const _ eqLevels := actualBody.getAppFn | throwError "actual B Eq head not constant"
  let .const _ expectedLevels := premiseBody.getAppFn | throwError "expected B Eq head not constant"
  unless eqLevels == expectedLevels && eqLevels.length == 1 do
    throwError "actual and expected B native section equality universe differs"
  let u := eqLevels.head!
  let .app fA sA := be[1]!.consumeMData | throwError "actual B lhs not ordinary native evaluation"
  let .app fE sE := want[1]!.consumeMData | throwError "expected B lhs not ordinary native evaluation"
  let pureName := ``EPI.ActualNativeRegularIdealTensorPower.nativeSiteTensorPowerPureSection
  unless sA.consumeMData.isAppOfArity pureName 5 && sE.consumeMData.isAppOfArity pureName 5 do
    throwError "actual final native evaluation arguments must be the original pure sections"
  let .const aHead aLevels := sA.consumeMData.getAppFn | throwError "actual pure head not constant"
  let .const eHead eLevels := sE.consumeMData.getAppFn | throwError "expected pure head not constant"
  unless aHead == pureName && eHead == pureName do throwError "changed pure section operation"
  let actualArgs := sA.consumeMData.getAppArgs
  let expectedArgs := sE.consumeMData.getAppArgs
  unless actualArgs == bs && actualArgs[4]! == xs[4]! && expectedArgs[4]! == xs[4]! do
    throwError "not same literal native B power arguments/exponent"
  let pureInfo ← getConstInfo pureName
  let aTy := pureInfo.type.instantiateLevelParams pureInfo.levelParams aLevels
  let eTy := pureInfo.type.instantiateLevelParams pureInfo.levelParams eLevels
  let .ok domA := instTelescope aTy actualArgs | throwError "cannot read actual pure section carrier"
  let .ok domE := instTelescope eTy expectedArgs | throwError "cannot read expected pure section carrier"
  let .ok beforeFrameA := instTelescope aTy (actualArgs.extract 0 3)
    | throwError "cannot read actual original frame carrier"
  let .ok beforeFrameE := instTelescope eTy (expectedArgs.extract 0 3)
    | throwError "cannot read expected original frame carrier"
  let .forallE _ frameDomA _ _ := beforeFrameA.consumeMData
    | throwError "actual frame domain not explicit"
  let .forallE _ frameDomE _ _ := beforeFrameE.consumeMData
    | throwError "expected frame domain not explicit"
  let pureMapA := Expr.lam Name.anonymous frameDomA
    (mkAppN (mkConst pureName aLevels)
      #[actualArgs[0]!.liftLooseBVars 0 1,actualArgs[1]!.liftLooseBVars 0 1,
        actualArgs[2]!.liftLooseBVars 0 1,mkBVar 0,actualArgs[4]!.liftLooseBVars 0 1])
    .default
  let pureMapE := Expr.lam Name.anonymous frameDomE
    (mkAppN (mkConst pureName eLevels)
      #[expectedArgs[0]!.liftLooseBVars 0 1,expectedArgs[1]!.liftLooseBVars 0 1,
        expectedArgs[2]!.liftLooseBVars 0 1,mkBVar 0,expectedArgs[4]!.liftLooseBVars 0 1])
    .default
  let pureFnTyA := Expr.forallE Name.anonymous frameDomA (domA.liftLooseBVars 0 1) .default
  let pureFnTyE := Expr.forallE Name.anonymous frameDomE (domE.liftLooseBVars 0 1) .default
  let evalFnTyA := Expr.forallE Name.anonymous domA (be[0]!.liftLooseBVars 0 1) .default
  let evalFnTyE := Expr.forallE Name.anonymous domE (want[0]!.liftLooseBVars 0 1) .default
  let mkH := fun A a B b => mkApp4 (mkConst ``HEq eqLevels) A a B b
  let _mkR := fun A a => mkApp2 (mkConst ``HEq.refl eqLevels) A a
  let frameGoal := mkH frameDomA actualArgs[3]! frameDomE expectedArgs[3]!
  let pureFnGoal := mkH pureFnTyA pureMapA pureFnTyE pureMapE
  let domGoal := mkApp3 (mkConst ``Eq [.succ u]) (.sort u) domA domE
  let sGoal := mkH domA sA domE sE
  let _fGoal := mkH evalFnTyA fA evalFnTyE fE
  let _rGoal := mkH be[0]! be[2]! want[0]! want[2]!
  let hFrameName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_raw_B_source_frame_HEq
  let .thmInfo hFrameInfo ← getConstInfo hFrameName
    | throwError "missing independently checked frame actual operand"
  let .ok hFrameType := closeRow 15 sc.type frameGoal false
    | throwError "cannot close exact frame operand type"
  unless hFrameInfo.levelParams == sc.levelParams && hFrameInfo.type == hFrameType do
    throwError "independently checked frame actual operand raw type differs"
  let hFrame := mkAppN (mkConst hFrameName levels) xs
  let hPureName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_raw_B_pure_map_HEq
  let .thmInfo hPureInfo ← getConstInfo hPureName
    | throwError "missing independently checked purefn actual operand"
  let .ok hPureType := closeRow 15 sc.type pureFnGoal false
    | throwError "cannot close exact purefn operand type"
  unless hPureInfo.levelParams == sc.levelParams && hPureInfo.type == hPureType do
    throwError "independently checked purefn actual operand raw type differs"
  let hPure := mkAppN (mkConst hPureName levels) xs
  let hDomName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_raw_B_pure_carrier_Eq
  let .thmInfo hDomInfo ← getConstInfo hDomName
    | throwError "missing independently checked dom actual operand"
  let .ok hDomType := closeRow 15 sc.type domGoal false
    | throwError "cannot close exact dom operand type"
  unless hDomInfo.levelParams == sc.levelParams && hDomInfo.type == hDomType do
    throwError "independently checked dom actual operand raw type differs"
  let hDom := mkAppN (mkConst hDomName levels) xs
  let hName := ``EPISharedActualRowNativeEvalHEqTransport.heq_eval_of_checked_domain_codomain
  let proof := mkAppN (mkConst hName eqLevels)
    #[frameDomA,frameDomE,domA,domE,pureMapA,pureMapE,actualArgs[3]!,expectedArgs[3]!,hPure,hFrame,hDom]
  let .ok type := closeRow 15 sc.type sGoal false | throwError "cannot close exact original row type"
  let .ok value := closeRow 15 sc.type proof true | throwError "cannot close exact original row proof"
  liftCoreM <| addDecl (Declaration.thmDecl {
    name := outName
    levelParams := sc.levelParams
    type := type
    value := value
  })
