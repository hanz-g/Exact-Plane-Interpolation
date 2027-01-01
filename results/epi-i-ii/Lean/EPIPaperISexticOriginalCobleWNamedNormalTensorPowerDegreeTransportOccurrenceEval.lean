import Lean
import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerDegreeTransportOccurrenceArrow

/-! Actual occurrence evaluation on the same original W. The already
checked Hom.app equality is transported through its exact original
raw frame evaluation context. No new frame, section or degree
comparison is introduced. -/
open Lean Meta Elab Command

set_option maxRecDepth 1600 in
run_cmd liftTermElabM do
  let rawName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_normal_tensor_power_degree_transport_raw_value
  let arrName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_normal_tensor_power_degree_transport_occurrence_arrow
  let dataName := ``EPIPaperISexticProj.E0AlgebraicSpecialization.originalActualWNamedNormalTensorPowerDegreeTransport
  let appName := ``AlgebraicGeometry.Scheme.Modules.Hom.app
  let outName := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_W_named_normal_tensor_power_degree_transport_occurrence_eval
  let .thmInfo rawInfo ← getConstInfo rawName
    | throwError "degree eval: raw value must be a theorem"
  let appInfo ← getConstInfo appName
  let arity ← forallTelescope appInfo.type fun ys _ => pure ys.size
  forallTelescope rawInfo.type fun xs body => do
    unless xs.size == 8 do
      throwError "degree eval: expected original eight binders"
    let body ← whnf body
    unless body.isAppOfArity ``Eq 3 do
      throwError "degree eval: expected original raw frame equality"
    let rawArgsEq := body.getAppArgs
    let rawLhs := rawArgsEq[1]!
    let some rawArrow := Lean.Expr.find? (fun e => e.isAppOfArity appName arity) rawLhs
      | throwError "degree eval: raw native Hom.app occurrence absent"
    let rawArgs := rawArrow.getAppArgs
    unless rawArgs.size ≥ 2 do
      throwError "degree eval: wrong native Hom.app arity"
    unless (← isDefEq rawArgs[rawArgs.size - 1]! xs[6]!) do
      throwError "degree eval: wrong original smaller open"
    let d ← mkAppOptM dataName
      #[some xs[0]!, some xs[1]!, some xs[2]!, some xs[3]!, some xs[4]!]
    let dh ← mkAppM ``CategoryTheory.Iso.hom #[d]
    let dataArrow ← instantiateMVars (mkAppN rawArrow.getAppFn (rawArgs.set! (rawArgs.size - 2) dh))
    let arrProof := mkAppN (mkConst arrName (rawInfo.levelParams.map Level.param)) xs
    let arrBody ← whnf (← inferType arrProof)
    unless arrBody.isAppOfArity ``Eq 3 do
      throwError "degree eval: expected strict actual occurrence-arrow equality"
    unless (← isDefEq arrBody.getAppArgs[1]! rawArrow) do
      throwError "degree eval: occurrence lhs not the original raw arrow"
    unless (← isDefEq arrBody.getAppArgs[2]! dataArrow) do
      throwError "degree eval: occurrence rhs not the chosen actual DATA arrow"
    let dataLhs := Lean.Expr.replace (fun e => if e == rawArrow then some dataArrow else none) rawLhs
    let evalProof ← withLocalDeclD `f (← inferType rawArrow) fun f => do
      let evaluationBody := Lean.Expr.replace (fun e => if e == rawArrow then some f else none) rawLhs
      let φ ← mkLambdaFVars #[f] evaluationBody
      unless (← isDefEq (φ.beta #[rawArrow]) rawLhs) do
        throwError "degree eval: source context is not the exact raw evaluation"
      unless (← isDefEq (φ.beta #[dataArrow]) dataLhs) do
        throwError "degree eval: target context is not the exact DATA evaluation"
      mkCongrArg φ arrProof
    let expectedBody := mkApp3 body.getAppFn rawArgsEq[0]! rawLhs dataLhs
    let expectedType ← mkForallFVars xs expectedBody
    let value ← mkLambdaFVars xs evalProof
    addDecl <| Declaration.thmDecl {
      name := outName
      levelParams := rawInfo.levelParams
      type := expectedType
      value
    }
