import EPIPaperISexticOriginalCobleActualWRawAmbientIteratedFirstGenerator
import EPIPaperISexticOriginalCobleActualWNativeThreefoldFirstGeneratorCoherence
import Lean.Elab.Command

/-! Retain the exact original raw physical frame (not an alias) and
    its actual original U₁/U₂/hu₁ lets. Replace only the right endpoint
    by the separately checked native firstGen coherence. No frame HEq,
    canonical ambient, signed scalar or Rees proof assembly. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
set_option autoImplicit false

private def stage12ExactNativePullArgs (e : Expr) : MetaM (Array Expr) := do
  unless e.getAppFn.isConstOf ``EPI.ActualNativePullbackSections.actualNativePullSectionLE &&
      e.getAppNumArgs == 8 do
    throwError "not the original native pull-section application"
  pure e.getAppArgs

private def stage12InstantiateRawFirstRight (ty : Expr) (args : Array Expr) : MetaM Expr := do
  let mut g := ty
  for x in args do
    let .forallE _ _ body _ := g | throwError "wrong native tower coherence telescope"
    g := body.instantiate1 x
  pure g

/-- Read only the native raw RHS's already checked open tower and
    exact three containment witnesses. Instantiate the strict theorem
    on precisely these operands, and construct one raw Eq.trans. -/
private def stage12RawFirstJoinCore (right : ConstantInfo) (us : List Level) (xs : Array Expr) :
    Nat → Expr → Expr → MetaM (Expr × Expr)
  | 0, raw, hp => do
    let .const c ls := raw.getAppFn | throwError "not original raw equality"
    unless c == ``Eq && raw.getAppNumArgs == 3 do
      throwError "wrong raw equality operands"
    let eq := raw.getAppArgs
    let outer ← stage12ExactNativePullArgs eq[2]!
    let middle ← stage12ExactNativePullArgs outer[7]!
    let inner ← stage12ExactNativePullArgs middle[7]!
    -- U₁, U₂, T and hu₁, hu₂, hu₃ are taken directly from
    -- those very applications, not recomputed as new open choices.
    unless middle[5]! == outer[4]! && inner[5]! == middle[4]! do
      throwError "not the same original iterated native opens"
    let a := xs.extract 0 5 ++ #[xs[6]!,xs[7]!,middle[4]!,outer[4]!,outer[5]!,
      inner[6]!,middle[6]!,outer[6]!]
    let rg ← stage12InstantiateRawFirstRight right.type a
    unless rg.getAppFn.isConstOf ``Eq && rg.getAppNumArgs == 3 do
      throwError "exact tower coherence does not end in Eq"
    let out := rg.getAppArgs
    let value := mkAppN (mkConst ``Eq.trans ls)
      #[eq[0]!,eq[1]!,eq[2]!,out[2]!,hp,mkAppN (mkConst right.name us) a]
    pure (mkAppN raw.getAppFn #[eq[0]!,eq[1]!,out[2]!],value)
  | fuel+1, .letE n t v body nd, hp => do
    -- xs are local fvars from forallTelescope; they do not shift under lets.
    let (g,p) ← stage12RawFirstJoinCore right us xs fuel body (hp.liftLooseBVars 0 1)
    pure (.letE n t v g nd, .letE n t v p false)
  | _, _, _ => throwError "missing original U₁/U₂/hu₁ raw telescope"

def withStage12RawFirstJoin (rawName rightName : Name)
    (k : ConstantInfo → Expr → Expr → MetaM Unit) : MetaM Unit := do
  let raw ← getConstInfo rawName
  let right ← getConstInfo rightName
  unless raw.levelParams == right.levelParams do throwError "different native universe"
  let us := raw.levelParams.map Level.param
  forallTelescope raw.type fun xs goal => do
    unless xs.size == 11 do throwError "wrong actual original raw input count"
    let names ← (xs.extract 4 11).mapM fun x => return (← getFVarLocalDecl x).userName.toString
    unless names == #["A","r","d","q","T","hT","hu₃"] do
      throwError "wrong original marked raw frame telescope"
    let mut cur := goal
    for n in #["U₁","U₂","hu₁"] do
      let .letE nm _ _ b _ := cur | throwError "wrong original raw frame local expression"
      unless nm.toString == n do throwError "wrong original raw frame let {nm}"
      cur := b
    let (g,p) ← stage12RawFirstJoinCore right us xs 3 goal (mkAppN (mkConst raw.name us) xs)
    let ty ← mkForallFVars xs g
    let val ← mkLambdaFVars xs p
    k raw ty val

set_option maxRecDepth 4096 in
run_cmd
  liftTermElabM do
    withStage12RawFirstJoin
      ``EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_actual_W_raw_ambient_frame_iterated_first_generator
      ``actual_stage12_native_threefold_first_pull_eq_firstGen fun raw ty val => do
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback.actual_stage12_raw_physical_firstGen_readback,
        levelParams := raw.levelParams,
        type := ty,
        value := val
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
