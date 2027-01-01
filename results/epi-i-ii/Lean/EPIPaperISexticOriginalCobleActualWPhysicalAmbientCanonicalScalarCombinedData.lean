import EPIPaperISexticOriginalCobleActualWStage12OpenContainment
import EPIActualNativeStage12TwoReadbacksInjective
import EPIPaperISexticOriginalCobleActualWRawMappedSignedScalar
import EPIPaperISexticOriginalCobleActualWCanonicalRawSignedReadback
import Lean.Elab.Command

/-! Use the sixteen inputs of the mapped scope and prove open containment to eliminate hu₃ from
the outer hypotheses. This defines the type used for injectivity. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
set_option autoImplicit false
private def stage12FinalInstantiate (ty : Expr) (args : Array Expr) : MetaM Expr := do
  let mut g := ty
  for x in args do
    let .forallE _ _ b _ := g | throwError "wrong original final native telescope"
    g := b.instantiate1 x
  pure g

private def stage12ExactEqArgs (e : Expr) : MetaM (Array Expr) := do
  unless e.getAppFn.isConstOf ``Eq && e.getAppNumArgs == 3 do
    throwError "not an exact actual native equality"
  pure e.getAppArgs

private def stage12ExactMapArgument (e : Expr) : MetaM Expr := do
  unless e.getAppFn.isConstOf ``DFunLike.coe && e.getAppNumArgs == 6 do
    throwError "not the exact native section hom application"
  pure e.getAppArgs[5]!

private def stage12FinalCanonCore (native : ConstantInfo) (us : List Level) (xs : Array Expr) :
    Nat → Expr → Expr → Expr → Expr → MetaM (Expr × Expr)
  | 0, raw, rp, can, cp => do
    let a ← stage12ExactEqArgs raw
    let b ← stage12ExactEqArgs can
    let x ← stage12ExactMapArgument a[1]!
    let y ← stage12ExactMapArgument b[1]!
    unless a[2]!.getAppFn.isConstOf ``HSMul.hSMul && a[2]!.getAppNumArgs == 6 do
      throwError "not the actual raw scalar times signed generator"
    let sm := a[2]!.getAppArgs
    let c := sm[4]!
    let s := sm[5]!
    unless s == b[2]! do
      throwError "raw and canonical readbacks do not have the same exact signed generator"
    let Kinst := xs.extract 0 4
    let dq := #[xs[9]!,xs[10]!]
    let W := mkAppN (mkConst ``EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.W us) Kinst
    let M := mkAppN (mkConst ``EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.S us) (Kinst ++ dq)
    let N := mkAppN (mkConst ``EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.Z' us) (Kinst ++ dq)
    let v := mkAppN (mkConst ``EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.v us) Kinst
    let E := mkAppN (mkConst ``EPIPaperISexticProj.E0AlgebraicSpecialization.originalCobleDVRSecondWNativeAmbientSignedIso us)
      (Kinst ++ #[v] ++ dq)
    -- No recomputation or conversion of x/y: these are the two
    -- actual raw section terms under their original native lets.
    let args := #[W,M,N,E,xs[11]!,c,x,y,s,rp,cp]
    let goal ← stage12FinalInstantiate native.type args
    pure (goal,mkAppN (mkConst native.name us) args)
  | fuel+1, raw, rp, .letE n t v body nd, cp => do
    let (g,p) ← stage12FinalCanonCore native us xs fuel
      (raw.liftLooseBVars 0 1) (rp.liftLooseBVars 0 1) body (cp.liftLooseBVars 0 1)
    pure (.letE n t v g nd, .letE n t v p false)
  | _, _, _, _, _ => throwError "missing original canonical E/L/hTZ/B lets"

private def stage12FinalRawCore (native : ConstantInfo) (us : List Level) (xs : Array Expr) :
    Nat → Expr → Expr → Expr → Expr → MetaM (Expr × Expr)
  | 0, raw, rp, can, cp => stage12FinalCanonCore native us xs 4 raw rp can cp
  | fuel+1, .letE n t v body nd, rp, can, cp => do
    let (g,p) ← stage12FinalRawCore native us xs fuel body (rp.liftLooseBVars 0 1)
      (can.liftLooseBVars 0 1) (cp.liftLooseBVars 0 1)
    pure (.letE n t v g nd, .letE n t v p false)
  | _, _, _, _, _ => throwError "missing original raw U₁/U₂/hu₁ lets"

def withStage12OriginalNativeCombined (rawName canName openName injName : Name)
    (k : ConstantInfo → Expr → Expr → MetaM Unit) : MetaM Unit := do
  let schema ← getConstInfo ``stage12RawMappedResultSchema
  let raw ← getConstInfo rawName
  let can ← getConstInfo canName
  let op ← getConstInfo openName
  let inj ← getConstInfo injName
  let some schemaBody := schema.value? | throwError "missing already checked actual mapped-value schema"
  unless schema.levelParams == raw.levelParams && raw.levelParams == can.levelParams &&
      can.levelParams == op.levelParams && op.levelParams == inj.levelParams do
    throwError "different actual original universe telescope"
  let us := schema.levelParams.map Level.param
  lambdaTelescope schemaBody fun xs _ => do
    unless xs.size == 16 do throwError "wrong actual mapped input count before discharging hu₃"
    let names ← (xs.extract 4 16).mapM fun x => return (← getFVarLocalDecl x).userName.toString
    unless names == #["A","_hV","e","he","r","d","q","T","hT","_hu₃","_hT₀","hT'"] do
      throwError "not the original physical scalar scope"
    -- The actual open witness is a checked theorem of the original
    -- hT, not an added final hypothesis.
    let hu := mkAppN (mkConst op.name us) (xs.extract 0 5 ++ #[xs[8]!,xs[11]!,xs[12]!])
    let rargs := xs.extract 0 13 ++ #[hu,xs[14]!,xs[15]!]
    let cargs := xs.extract 0 5 ++ #[xs[6]!,xs[7]!,xs[9]!,xs[10]!,xs[11]!,xs[15]!]
    let rg ← stage12FinalInstantiate raw.type rargs
    let cg ← stage12FinalInstantiate can.type cargs
    let mut rr := rg
    for n in #["U₁","U₂","hu₁"] do
      let .letE nm _ _ body _ := rr | throwError "wrong raw frame local expressions"
      unless nm.toString == n do throwError "wrong actual raw local let {nm}"
      rr := body
    let mut cc := cg
    for n in #["E","L","hTZ","B"] do
      let .letE nm _ _ body _ := cc | throwError "wrong canonical frame local expressions"
      unless nm.toString == n do throwError "wrong actual canonical local let {nm}"
      cc := body
    let (g,p) ← stage12FinalRawCore inj us xs 3
      rg (mkAppN (mkConst raw.name us) rargs) cg (mkAppN (mkConst can.name us) cargs)
    let originalXs := xs.extract 0 13 ++ xs.extract 14 16
    unless originalXs.size == 15 do throwError "wrong original input count after actual hu₃ discharge"
    let ty ← mkForallFVars originalXs g
    let proof ← mkLambdaFVars originalXs p
    k schema ty proof


set_option maxRecDepth 4096 in
run_cmd
  liftTermElabM do
    withStage12OriginalNativeCombined ``actual_stage12_raw_mapped_signed_scalar
      ``actual_stage12_canonical_raw_signed_readback
      ``actual_stage12_original_raw_open_to_iterated
      ``stage12_native_two_readbacks_injective fun schema ty _ => do
      Lean.addDecl (.defnDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback.stage12OriginalNativeCombinedType,
        levelParams := schema.levelParams,
        type := mkSort Level.zero,
        value := ty,
        hints := .abbrev,
        safety := .safe
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
