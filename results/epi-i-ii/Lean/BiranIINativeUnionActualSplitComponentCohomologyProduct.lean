import BiranIINativeUnionVerticalComponentCohomologyProduct
import Lean.Elab.Command

/-! Assemble the actual none and some-component groups directly from their
already kernel-checked native LinearEquiv types.  The product constructor
is elaborated only over abstract modules. No synthesis of changed-ground
instances or repeated elaboration of the actual product type occurs here. -/
namespace BiranII.NativeFiniteUnionComponentCohomology
open Lean Lean.Meta Lean.Elab Lean.Elab.Term Lean.Elab.Command
set_option autoImplicit false
noncomputable section
universe r a b c d

def nativeRawComponentProductCongr (R : Type r) [Semiring R]
    (P : Type a) (Q : Type b) (S : Type c) (T : Type d)
    [AddCommMonoid P] [AddCommMonoid Q] [AddCommMonoid S] [AddCommMonoid T]
    [Module R P] [Module R Q] [Module R S] [Module R T]
    (e : P ≃ₗ[R] Q) (f : S ≃ₗ[R] T) :
    (P × S) ≃ₗ[R] (Q × T) :=
  e.prodCongr f

private def rawComponentInstantiate (t : Expr) (args : Array Expr) : MetaM Expr := do
  let mut body := t
  for x in args do
    let .forallE _ _ tail _ := body.consumeMData
      | throwError "Unexpected native component telescope"
    body := tail.instantiate1 x
  pure body

private partial def rawComponentZeta (t : Expr) : Expr :=
  match t.consumeMData with
  | .letE _ _ value body _ => rawComponentZeta (body.instantiate1 value)
  | t => t

private def rawComponentLinearArgs (t : Expr) : MetaM (Array Expr × List Level) := do
  let t := rawComponentZeta t
  let .const n ls := t.getAppFn | throwError "Missing actual native LinearEquiv head"
  unless n == ``LinearEquiv && t.getAppNumArgs == 14 do
    throwError "Unexpected actual native LinearEquiv arguments"
  pure (t.getAppArgs, ls)

-- Read the sort of a type operand from the pinned constant's own telescope,
-- rather than asking the elaborator to infer a large native cohomology type.
private def rawComponentLinearLevel (ls : List Level) (args : Array Expr)
    (i : Nat) : MetaM Level := do
  let e ← getConstInfo ``LinearEquiv
  let t ← rawComponentInstantiate
    (e.type.instantiateLevelParams e.levelParams ls) (args.extract 0 i)
  let .forallE _ (.sort (.succ lev)) _ _ := t.consumeMData
    | throwError "Actual native LinearEquiv type operand is not a Type"
  pure lev

run_cmd do
  let someFamily ← getConstInfo ``nativeUnionVerticalComponentCohomologyProductEquiv
  let allFamily ← getConstInfo ``nativeUnionComponentCohomologyEquiv
  let ctor ← getConstInfo ``nativeRawComponentProductCongr
  let us := someFamily.levelParams.map Level.param
  unless allFamily.levelParams == someFamily.levelParams do
    throwError "Actual native component universes changed"
  let (ty, val) ← liftTermElabM <| forallTelescope someFamily.type fun xs someType => do
    let allCount ← forallTelescope allFamily.type fun ys _ => pure ys.size
    unless allCount == xs.size + 1 do
      throwError "Actual none/some input telescopes differ"
    let names ← xs.mapM fun x => return (← getFVarLocalDecl x).userName.eraseMacroScopes
    let some labelIdx := names.findIdx? (· == `ι)
      | throwError "Missing actual component label"
    let some _ := someFamily.levelParams.find? (· == `w)
      | throwError "Missing actual label universe"
    let noneValue := mkApp (mkConst ``Option.none [Level.param `w]) xs[labelIdx]!
    let noneArgs := xs.push noneValue
    let noneType ← rawComponentInstantiate allFamily.type noneArgs
    let (aa, al) ← rawComponentLinearArgs noneType
    let (bb, bl) ← rawComponentLinearArgs someType
    -- Both actual maps have exactly the original ambient k action. All
    -- four AddCommMonoid and Module instances are read from checked types.
    unless aa[0]! == aa[1]! && aa[0]! == bb[0]! && bb[0]! == bb[1]! do
      throwError "Actual native component ground fields differ"
    let rL ← rawComponentLinearLevel al aa 0
    let aL ← rawComponentLinearLevel al aa 8
    let bL ← rawComponentLinearLevel al aa 9
    let cL ← rawComponentLinearLevel bl bb 8
    let dL ← rawComponentLinearLevel bl bb 9
    let ls ← ctor.levelParams.mapM fun n =>
      match n with
      | `r => pure rL
      | `a => pure aL
      | `b => pure bL
      | `c => pure cL
      | `d => pure dL
      | _ => throwError "Unexpected abstract product universe"
    let e := mkAppN (mkConst allFamily.name us) noneArgs
    let f := mkAppN (mkConst someFamily.name us) xs
    let args := #[aa[0]!,aa[2]!,aa[8]!,aa[9]!,bb[8]!,bb[9]!,
      aa[10]!,aa[11]!,bb[10]!,bb[11]!,aa[12]!,aa[13]!,bb[12]!,bb[13]!,e,f]
    let target ← rawComponentInstantiate
      (ctor.type.instantiateLevelParams ctor.levelParams ls) args
    let term := mkAppN (mkConst ctor.name ls) args
    let ty ← mkForallFVars xs target
    let val ← mkLambdaFVars xs term
    pure (ty,val)
  liftCoreM <| addDecl (.defnDecl {
    name := `BiranII.NativeFiniteUnionComponentCohomology.nativeUnionActualSplitComponentCohomologyProductEquiv
    levelParams := someFamily.levelParams
    type := ty
    value := val
    hints := .regular 1
    safety := .safe })
end
end BiranII.NativeFiniteUnionComponentCohomology
