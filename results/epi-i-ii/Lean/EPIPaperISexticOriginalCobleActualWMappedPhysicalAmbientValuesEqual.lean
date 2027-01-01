import EPIPaperISexticOriginalCobleActualWRawMappedSignedScalar
import EPIPaperISexticOriginalCobleActualWCanonicalRawScaledMappedReadback
import EPIPaperISexticOriginalCobleActualWStage12OpenContainment
import Lean.Elab.Command

/-! Compare only the two native mapped values. Scale the canonical
    readback by the precise actual coefficient extracted from the
    strict raw mapped statement. Both mapped equations end at the
    same c times the same original signedGen. The native raw and
    canonical section terms and their original lets are retained;
    no iso injectivity or whole native frame conversion here. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
set_option autoImplicit false

private def stage12MappedValuesInstantiate (ty : Expr) (args : Array Expr) : MetaM Expr := do
  let mut out := ty
  for x in args do
    let .forallE _ _ b _ := out | throwError "wrong native mapped-value telescope"
    out := b.instantiate1 x
  pure out

private def stage12MappedValuesEqArgs (e : Expr) : MetaM (Array Expr) := do
  unless e.getAppFn.isConstOf ``Eq && e.getAppNumArgs == 3 do
    throwError "not an exact actual native mapped Eq"
  pure e.getAppArgs

private def stage12MappedValuesSmulArgs (e : Expr) : MetaM (Array Expr) := do
  unless e.getAppFn.isConstOf ``HSMul.hSMul && e.getAppNumArgs == 6 do
    throwError "not the exact actual c times signed generator"
  pure e.getAppArgs

private def stage12MappedValuesCanonCore :
    Nat → Expr → Expr → Expr → Expr → MetaM (Expr × Expr)
  | 0, raw, rp, can, cp => do
    let a ← stage12MappedValuesEqArgs raw
    let b ← stage12MappedValuesEqArgs can
    let ar ← stage12MappedValuesSmulArgs a[2]!
    let br ← stage12MappedValuesSmulArgs b[2]!
    unless ar[4]! == br[4]! && ar[5]! == br[5]! do
      throwError "mapped raw and canonical values have different actual c/signedGen"
    let .const _ rl := raw.getAppFn | throwError "missing raw native Eq level"
    let .const _ cl := can.getAppFn | throwError "missing scaled native Eq level"
    let symm := mkAppN (mkConst ``Eq.symm cl) #[b[0]!,b[1]!,b[2]!,cp]
    let value := mkAppN (mkConst ``Eq.trans rl) #[a[0]!,a[1]!,a[2]!,b[1]!,rp,symm]
    let result := mkAppN raw.getAppFn #[a[0]!,a[1]!,b[1]!]
    pure (result,value)
  | fuel+1, raw, rp, .letE n t v body nd, cp => do
    let (g,p) ← stage12MappedValuesCanonCore fuel (raw.liftLooseBVars 0 1)
      (rp.liftLooseBVars 0 1) body (cp.liftLooseBVars 0 1)
    pure (.letE n t v g nd, .letE n t v p false)
  | _, _, _, _, _ => throwError "missing original canonical E/L/hTZ/B lets"

private def stage12MappedValuesRawCore (scaled : ConstantInfo) (us : List Level) (xs : Array Expr) :
    Nat → Expr → Expr → MetaM (Expr × Expr)
  | 0, raw, rp => do
    let a ← stage12MappedValuesEqArgs raw
    let ar ← stage12MappedValuesSmulArgs a[2]!
    -- The scalar is exactly the coefficient in RawMapped's checked
    -- RHS, not recomputed from any canonical frame alias.
    let args := xs.extract 0 5 ++ #[xs[6]!,xs[7]!,xs[9]!,xs[10]!,xs[11]!,xs[15]!,ar[4]!]
    let can ← stage12MappedValuesInstantiate scaled.type args
    let mut cur := can
    for n in #["E","L","hTZ","B"] do
      let .letE nm _ _ body _ := cur | throwError "wrong original scaled canonical expression"
      unless nm.toString == n do throwError "wrong original scaled canonical let {nm}"
      cur := body
    stage12MappedValuesCanonCore 4 raw rp can (mkAppN (mkConst scaled.name us) args)
  | fuel+1, .letE n t v body nd, rp => do
    let (g,p) ← stage12MappedValuesRawCore scaled us xs fuel body (rp.liftLooseBVars 0 1)
    pure (.letE n t v g nd, .letE n t v p false)
  | _, _, _ => throwError "missing original raw U₁/U₂/hu₁ lets"

def withStage12MappedValues (rawName scaledName openName : Name)
    (k : ConstantInfo → Expr → Expr → MetaM Unit) : MetaM Unit := do
  let schema ← getConstInfo ``stage12RawMappedResultSchema
  let raw ← getConstInfo rawName
  let scaled ← getConstInfo scaledName
  let op ← getConstInfo openName
  let some body := schema.value? | throwError "missing checked actual mapped scope"
  unless schema.levelParams == raw.levelParams && raw.levelParams == scaled.levelParams &&
      scaled.levelParams == op.levelParams do throwError "different original native universe"
  let us := schema.levelParams.map Level.param
  lambdaTelescope body fun xs _ => do
    unless xs.size == 16 do throwError "wrong native mapped input count"
    let names ← (xs.extract 4 16).mapM fun x => return (← getFVarLocalDecl x).userName.toString
    unless names == #["A","_hV","e","he","r","d","q","T","hT","_hu₃","_hT₀","hT'"] do
      throwError "wrong original marked physical mapped scope"
    -- Discharge hu₃ using the verified same original hT geometry.
    let hu := mkAppN (mkConst op.name us) (xs.extract 0 5 ++ #[xs[8]!,xs[11]!,xs[12]!])
    let args := xs.extract 0 13 ++ #[hu,xs[14]!,xs[15]!]
    let rawGoal ← stage12MappedValuesInstantiate raw.type args
    let mut cur := rawGoal
    for n in #["U₁","U₂","hu₁"] do
      let .letE nm _ _ body _ := cur | throwError "wrong original raw mapped expression"
      unless nm.toString == n do throwError "wrong original raw mapped let {nm}"
      cur := body
    let (g,p) ← stage12MappedValuesRawCore scaled us xs 3 rawGoal (mkAppN (mkConst raw.name us) args)
    let originalXs := xs.extract 0 13 ++ xs.extract 14 16
    unless originalXs.size == 15 do throwError "wrong original scope after actual hu₃ discharge"
    let ty ← mkForallFVars originalXs g
    let proof ← mkLambdaFVars originalXs p
    k schema ty proof

set_option maxRecDepth 4096 in
run_cmd
  liftTermElabM do
    withStage12MappedValues ``actual_stage12_raw_mapped_signed_scalar
      ``actual_stage12_canonical_raw_scaled_mapped_readback
      ``actual_stage12_original_raw_open_to_iterated fun schema ty proof => do
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback.actual_stage12_mapped_physical_ambient_values_equal,
        levelParams := schema.levelParams,
        type := ty,
        value := proof
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
