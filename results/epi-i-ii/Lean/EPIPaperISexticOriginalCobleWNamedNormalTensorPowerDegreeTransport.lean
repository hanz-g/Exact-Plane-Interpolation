import Lean
import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerDegreeTransportOccurrenceEval

/-! Terminal named degree frame-value comparison on the same original W.
The strict occurrence evaluation identifies the exact raw left side with
its DATA evaluation. Compose its inverse with the original raw frame
value, keeping the original source frame, target frame and actual open.
No image alias, frame comparison hypothesis or changed degree convention. -/
open Lean Meta Elab Command

set_option maxRecDepth 1600 in
run_cmd liftTermElabM do
  let rawName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_normal_tensor_power_degree_transport_raw_value
  let evalName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_normal_tensor_power_degree_transport_occurrence_eval
  let dataName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.originalActualWNamedNormalTensorPowerDegreeTransport
  let appName := ``AlgebraicGeometry.Scheme.Modules.Hom.app
  let outName := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_normal_tensor_power_degree_transport_frame_value
  let .thmInfo rawInfo ← getConstInfo rawName
    | throwError "degree terminal: raw value must be a theorem"
  let appInfo ← getConstInfo appName
  let arity ← forallTelescope appInfo.type fun ys _ => pure ys.size
  forallTelescope rawInfo.type fun xs body => do
    unless xs.size == 8 do
      throwError "degree terminal: expected original eight binders"
    let body ← whnf body
    unless body.isAppOfArity ``Eq 3 do
      throwError "degree terminal: expected original raw frame equality"
    let rawEqArgs := body.getAppArgs
    let rawLhs := rawEqArgs[1]!
    let rawRhs := rawEqArgs[2]!
    let some rawArrow := Lean.Expr.find? (fun e => e.isAppOfArity appName arity) rawLhs
      | throwError "degree terminal: raw native Hom.app occurrence absent"
    let rawArgs := rawArrow.getAppArgs
    unless rawArgs.size ≥ 2 do
      throwError "degree terminal: wrong native Hom.app arity"
    unless (← isDefEq rawArgs[rawArgs.size - 1]! xs[6]!) do
      throwError "degree terminal: wrong original smaller open"
    let d ← mkAppOptM dataName
      #[some xs[0]!, some xs[1]!, some xs[2]!, some xs[3]!, some xs[4]!]
    let dh ← mkAppM ``CategoryTheory.Iso.hom #[d]
    let dataArrow ← instantiateMVars (mkAppN rawArrow.getAppFn (rawArgs.set! (rawArgs.size - 2) dh))
    let dataLhs := Lean.Expr.replace (fun e => if e == rawArrow then some dataArrow else none) rawLhs
    let levels := rawInfo.levelParams.map Level.param
    let evalProof := mkAppN (mkConst evalName levels) xs
    let evalBody ← whnf (← inferType evalProof)
    unless evalBody.isAppOfArity ``Eq 3 do
      throwError "degree terminal: expected strict actual evaluation equality"
    unless (← isDefEq evalBody.getAppArgs[1]! rawLhs) do
      throwError "degree terminal: exact original raw middle does not agree"
    unless (← isDefEq evalBody.getAppArgs[2]! dataLhs) do
      throwError "degree terminal: exact DATA evaluation does not agree"
    let rawProof := mkAppN (mkConst rawName levels) xs
    let symmProof ← mkEqSymm evalProof
    let α := rawEqArgs[0]!
    let u ← getLevel α
    let proof := mkEqTransCore u α dataLhs rawLhs rawRhs symmProof rawProof
    let expectedBody := mkApp3 body.getAppFn α dataLhs rawRhs
    let expectedType ← mkForallFVars xs expectedBody
    let value ← mkLambdaFVars xs proof
    addDecl <| Declaration.thmDecl {
      name := outName
      levelParams := rawInfo.levelParams
      type := expectedType
      value
    }
