import Lean
import EPIPaperISexticOriginalCobleWNamedExceptionalPowerCalibratedRowRawCompositeValue

/-! Combine the Coble row statement with the composite and comparison equalities. The argument
identifies the specified operand with its evaluation. -/
open Lean Elab Command EPISharedActualRowRawCompositeHelpers
set_option autoImplicit false

set_option maxRecDepth 1600 in
run_cmd do
  let schema := ``EPIPaperISexticProj.E0AlgebraicSpecialization.Literal.literal_original_Coble_W_named_exceptional_power_calibrated_row_restricted_value_statement
  let rawName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_calibrated_row_raw_composite_value
  let .defnInfo sc ← getConstInfo schema | throwError "missing independently checked literal A"
  let .thmInfo rawInfo ← getConstInfo rawName | throwError "missing actually checked raw C"
  unless rawInfo.levelParams == sc.levelParams do
    throwError "original row universe parameters differ"
  let _levels := sc.levelParams.map Level.param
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
  let domC := fCa[1]!
  let domA := fAa[1]!
  let mkH := fun A a B b => mkApp4 (mkConst ``HEq cLevels) A a B b
  let mkR := fun A a => mkApp2 (mkConst ``HEq.refl cLevels) A a
  let _sGoal := mkH domC sC domA sA
  let rGoal := mkH ce[0]! ce[2]! ae[0]! ae[2]!
  let proof := mkR ce[0]! ce[2]!
  let .ok type := closeRow 15 sc.type rGoal false | throwError "cannot close exact original named row type"
  let .ok value := closeRow 15 sc.type proof true | throwError "cannot close exact original named row proof"
  liftCoreM <| addDecl (Declaration.thmDecl {
    name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_exceptional_power_row_native_target_frame_HEq
    levelParams := sc.levelParams
    type := type
    value := value
  })
