import Lean
import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerDegreeTransportRawValue
import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerDegreeTransportTwoComponents

/-! The Hom.app in the eight-parameter equality agrees with the component of the chosen morphism. This comparison precedes evaluation on sections. -/

open Lean Meta Elab Command

set_option maxRecDepth 1600 in
run_cmd liftTermElabM do
  let rawName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_normal_tensor_power_degree_transport_raw_value
  let twoName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_normal_tensor_power_degree_transport_two_components
  let dataName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.originalActualWNamedNormalTensorPowerDegreeTransport
  let appName := ``AlgebraicGeometry.Scheme.Modules.Hom.app
  let outName := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_normal_tensor_power_degree_transport_occurrence_arrow
  let .thmInfo rawInfo ← getConstInfo rawName
    | throwError "degree occurrence: raw value is not a theorem"
  let appInfo ← getConstInfo appName
  let arity ← forallTelescope appInfo.type fun ys _ => pure ys.size
  forallTelescope rawInfo.type fun xs body => do
    unless xs.size == 8 do
      throwError "degree occurrence: expected eight original binders"
    let body ← whnf body
    unless body.isAppOfArity ``Eq 3 do
      throwError "degree occurrence: expected raw frame equality"
    let lhs := body.getAppArgs[1]!
    let some rawArrow := Lean.Expr.find? (fun e => e.isAppOfArity appName arity) lhs
      | throwError "degree occurrence: no literal native Hom.app on the raw lhs"
    let rawArgs := rawArrow.getAppArgs
    unless rawArgs.size ≥ 2 do
      throwError "degree occurrence: native arrow application has wrong arity"
    unless (← isDefEq rawArgs[rawArgs.size - 1]! xs[6]!) do
      throwError "degree occurrence: wrong original smaller open"
    let d ← mkAppOptM dataName
      #[some xs[0]!, some xs[1]!, some xs[2]!, some xs[3]!, some xs[4]!]
    let dh ← mkAppM ``CategoryTheory.Iso.hom #[d]
    let dataArrow ← instantiateMVars (mkAppN rawArrow.getAppFn (rawArgs.set! (rawArgs.size - 2) dh))
    let expectedBody ← mkEq rawArrow dataArrow
    let expectedType ← mkForallFVars xs expectedBody
    let levels := rawInfo.levelParams.map Level.param
    let proof := mkAppN (mkConst twoName levels)
      #[xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[6]!]
    unless (← isDefEq (← inferType proof) expectedBody) do
      throwError "degree occurrence: actual two-component proof has different native arrow equality"
    let value ← mkLambdaFVars xs proof
    addDecl <| Declaration.thmDecl {
      name := outName
      levelParams := rawInfo.levelParams
      type := expectedType
      value
    }
