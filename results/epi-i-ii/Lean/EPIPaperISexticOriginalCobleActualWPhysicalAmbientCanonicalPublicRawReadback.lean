import EPIPaperISexticOriginalCobleActualWPhysicalAmbientCanonicalPublicReadbackData
import EPIPaperISexticOriginalCobleActualWCanonicalAmbientSignedGeneratorValueLiteral
import Lean.Elab.Command

/-! Specialize Canon to the public parameters, retaining its result type before conversion to
the section and generator formulation. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
set_option autoImplicit false

private def withCanonicalRawReadback
    (k : ConstantInfo → Expr → Expr → MetaM Unit) : MetaM Unit := do
  let schema ← getConstInfo ``canonicalPublicReadbackProp
  let held ← getConstInfo ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_actual_W_canonical_ambient_signed_generator_value
  let some body := schema.value? | throwError "missing original public schema"
  unless schema.levelParams == held.levelParams do throwError "different original universe"
  let us := schema.levelParams.map Level.param
  lambdaTelescope body fun xs _ => do
    unless xs.size == 11 do throwError "wrong original public 11-binder telescope"
    let names ← (xs.extract 4 11).mapM fun x => return (← getFVarLocalDecl x).userName.toString
    unless names == #["A","e","he","d","q","T","hT'"] do
      throwError "wrong original marked binary-open binders"
    let Kinst := xs.extract 0 4
    let U := mkAppN (mkConst ``EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.V' us)
      (Kinst ++ #[xs[4]!])
    let hU := mkAppN (mkConst ``EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.zLe us)
      (Kinst ++ xs.extract 4 7)
    let args := Kinst ++ #[xs[7]!,xs[8]!,U,hU,xs[9]!,xs[10]!]
    let proof := mkAppN (mkConst held.name us) args
    let mut rawGoal := held.type
    for a in args do
      let .forallE _ _ b _ := rawGoal | throwError "wrong actual original Canon raw telescope"
      rawGoal := b.instantiate1 a
    let mut v := rawGoal
    for name in #["E","L","hTZ","B"] do
      let .letE n _ _ b _ := v | throwError "wrong original local canonical expression"
      unless n.toString == name do throwError "wrong actual canonical local let {n}"
      v := b
    unless v.getAppFn.isConstOf ``Eq do throwError "original Canon conclusion is not equality"
    let ty ← mkForallFVars xs rawGoal
    let val ← mkLambdaFVars xs proof
    k schema ty val

-- Extract the operands before checking the comparison.
set_option maxRecDepth 4096 in
run_cmd
  liftTermElabM do
    withCanonicalRawReadback fun schema ty val => do
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback.actual_stage12_canonical_public_raw_readback,
        levelParams := schema.levelParams,
        type := ty,
        value := val
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
