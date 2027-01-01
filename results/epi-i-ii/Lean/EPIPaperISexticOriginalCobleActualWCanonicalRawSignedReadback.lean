import EPIPaperISexticOriginalCobleActualWPhysicalAmbientCanonicalPublicRawReadback
import EPIPaperISexticOriginalCobleActualWCanonicalRightNativeGeneratorCoherence
import Lean.Elab.Command

/-! Change only the already-proved original native Canon readback's
    right generator, using the separately checked physical Z equality.
    Preserve all original E/L/hTZ/B lets and the raw left exactly.
    No public canonicalSection, native frame HEq, or Rees chart join. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
set_option autoImplicit false

private def stage12ComposeRawRight :
    Nat → Expr → Expr → Expr → Expr → MetaM (Expr × Expr)
  | 0, raw, right, hp, hq => do
    let .const c ls := raw.getAppFn | throwError "not an exact original Eq"
    unless c == ``Eq && raw.getAppNumArgs == 3 &&
        right.getAppFn.isConstOf ``Eq && right.getAppNumArgs == 3 do
      throwError "not the exact two native readback equalities"
    let a := raw.getAppArgs
    let b := right.getAppArgs
    let result := mkAppN raw.getAppFn #[a[0]!,a[1]!,b[2]!]
    -- Explicit kernel Eq.trans. The original raw middle operand is
    -- retained; the right proof checks the only required conversion.
    let value := mkAppN (mkConst ``Eq.trans ls)
      #[a[0]!,a[1]!,a[2]!,b[2]!,hp,hq]
    pure (result,value)
  | fuel+1, .letE n t v body nd, right, hp, hq => do
    let (g,p) ← stage12ComposeRawRight fuel body
      (right.liftLooseBVars 0 1) (hp.liftLooseBVars 0 1) (hq.liftLooseBVars 0 1)
    pure (.letE n t v g nd, .letE n t v p false)
  | _, _, _, _, _ => throwError "missing original E/L/hTZ/B telescope"

private def stage12InstantiateTelescope (ty : Expr) (args : Array Expr) : MetaM Expr := do
  let mut out := ty
  for x in args do
    let .forallE _ _ body _ := out | throwError "wrong readback telescope"
    out := body.instantiate1 x
  pure out

/-- Expose the exact raw original left proposition and independent actual Z equality in the same
public marked binary scope. The two source declarations provide all terms and types; the
relation is checked separately. -/
def withStage12RawSignedReadback (rawName rightName : Name) (originalTen : Bool)
    (k : ConstantInfo → Expr → Expr → MetaM Unit) : MetaM Unit := do
  let schema ← getConstInfo ``canonicalPublicReadbackProp
  let raw ← getConstInfo rawName
  let right ← getConstInfo rightName
  let some schemaBody := schema.value? | throwError "missing independently typed scope"
  unless schema.levelParams == raw.levelParams && schema.levelParams == right.levelParams do
    throwError "different original universe telescope"
  let us := schema.levelParams.map Level.param
  lambdaTelescope schemaBody fun xs _ => do
    unless xs.size == 11 do throwError "not the original 11 public inputs"
    let names ← (xs.extract 4 11).mapM fun x => return (← getFVarLocalDecl x).userName.toString
    unless names == #["A","e","he","d","q","T","hT'"] do
      throwError "wrong original marked binary-open binders"
    let args :=
      if originalTen then
        let Kinst := xs.extract 0 4
        let U := mkAppN (mkConst ``EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.V' us)
          (Kinst ++ #[xs[4]!])
        let hU := mkAppN (mkConst ``EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.zLe us)
          (Kinst ++ xs.extract 4 7)
        Kinst ++ #[xs[7]!,xs[8]!,U,hU,xs[9]!,xs[10]!]
      else xs
    let rawGoal ← stage12InstantiateTelescope raw.type args
    let rightGoal ← stage12InstantiateTelescope right.type xs
    let mut cur := rawGoal
    for n in #["E","L","hTZ","B"] do
      let .letE nm _ _ b _ := cur | throwError "wrong original local canonical expression"
      unless nm.toString == n do throwError "wrong actual canonical local let {nm}"
      cur := b
    let rawProof := mkAppN (mkConst raw.name us) args
    let rightProof := mkAppN (mkConst right.name us) xs
    let (goal,proof) ← stage12ComposeRawRight 4 rawGoal rightGoal rawProof rightProof
    let ty ← mkForallFVars xs goal
    let val ← mkLambdaFVars xs proof
    k schema ty val

-- A complete extraction-only command, separate from the kernel check.
set_option maxRecDepth 4096 in
run_cmd
  liftTermElabM do
    withStage12RawSignedReadback ``actual_stage12_canonical_public_raw_readback
      ``actual_stage12_literal_Z_pull_eq_signedGen false fun schema ty val => do
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback.actual_stage12_canonical_raw_signed_readback,
        levelParams := schema.levelParams,
        type := ty,
        value := val
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
