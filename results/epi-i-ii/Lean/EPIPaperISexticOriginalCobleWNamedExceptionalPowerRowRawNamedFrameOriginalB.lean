import Lean
import EPISharedActualRowRawCompositeHelpers
import AuditEPIPaperISexticOriginalCobleWNamedExceptionalPowerCalibratedRowValueLiteralStatement
import EPIPaperISexticOriginalCobleWNamedExceptionalPowerRowPulledGeneratorValueRaw
import EPIPaperISexticOriginalCobleWNamedExceptionalPowerRowNamedFrameValueRaw
import EPIActualNativeTensorPowerCompositeRestrictedValue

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
  let outName := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_raw_named_frame_original_B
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
  let _want := premiseBody.getAppArgs
  let .ok type := closeRow 15 sc.type actualBody false | throwError "cannot close exact original row type"
  let .ok value := closeRow 15 sc.type hb true | throwError "cannot close exact original row proof"
  liftCoreM <| addDecl (Declaration.thmDecl {
    name := outName
    levelParams := sc.levelParams
    type := type
    value := value
  })
