import BiranIINativeUnionComponentOptionCohomologySplit
import BiranIINativeUnionActualSplitComponentCohomologyProduct
import Lean.Elab.Command

/-! The original native Option-to-old-times-vertical equivalence.
Only abstract linear transitivity is elaborated. Its exact native endpoints,
ground actions and middle product are taken from the checked actual A prime
and C prime types. The kernel checks the full native composition. -/
namespace BiranII.NativeFiniteUnionComponentCohomology
open Lean Lean.Meta Lean.Elab Lean.Elab.Term Lean.Elab.Command
set_option autoImplicit false
noncomputable section
universe r a b c

def nativeRawComponentTransCongr (R : Type r) [Semiring R]
    (P : Type a) (Q : Type b) (T : Type c)
    [AddCommMonoid P] [AddCommMonoid Q] [AddCommMonoid T]
    [Module R P] [Module R Q] [Module R T]
    (e : P ≃ₗ[R] Q) (f : Q ≃ₗ[R] T) : P ≃ₗ[R] T :=
  e.trans f

private def rawComponentTransInstantiate (t : Expr) (args : Array Expr) : MetaM Expr := do
  let mut body := t
  for x in args do
    let .forallE _ _ tail _ := body.consumeMData
      | throwError "Unexpected native component trans telescope"
    body := tail.instantiate1 x
  pure body

private partial def rawComponentTransZeta (t : Expr) : Expr :=
  match t.consumeMData with
  | .letE _ _ value body _ => rawComponentTransZeta (body.instantiate1 value)
  | t => t

private def rawComponentTransLinearArgs (t : Expr) : MetaM (Array Expr × List Level) := do
  let t := rawComponentTransZeta t
  let .const n ls := t.getAppFn | throwError "Missing actual native LinearEquiv head"
  unless n == ``LinearEquiv && t.getAppNumArgs == 14 do
    throwError "Unexpected actual native LinearEquiv arguments"
  pure (t.getAppArgs, ls)

private def rawComponentTransLinearLevel (ls : List Level) (args : Array Expr)
    (i : Nat) : MetaM Level := do
  let e ← getConstInfo ``LinearEquiv
  let t ← rawComponentTransInstantiate
    (e.type.instantiateLevelParams e.levelParams ls) (args.extract 0 i)
  let .forallE _ (.sort (.succ lev)) _ _ := t.consumeMData
    | throwError "Actual native LinearEquiv type operand is not a Type"
  pure lev

run_cmd do
  let inputSplit ← getConstInfo ``nativeUnionComponentCohomologyOptionSplitEquiv
  let actualProduct ← getConstInfo ``nativeUnionActualSplitComponentCohomologyProductEquiv
  let ctor ← getConstInfo ``nativeRawComponentTransCongr
  let us := inputSplit.levelParams.map Level.param
  unless actualProduct.levelParams == inputSplit.levelParams do
    throwError "Actual native component universes changed"
  let (ty,val) ← liftTermElabM <| forallTelescope inputSplit.type fun xs firstType => do
    let otherCount ← forallTelescope actualProduct.type fun ys _ => pure ys.size
    unless otherCount == xs.size do
      throwError "Actual source split and branch product input telescopes differ"
    let secondType ← rawComponentTransInstantiate actualProduct.type xs
    let (aa,al) ← rawComponentTransLinearArgs firstType
    let (bb,bl) ← rawComponentTransLinearArgs secondType
    unless aa[0]! == aa[1]! && aa[0]! == bb[0]! && bb[0]! == bb[1]! do
      throwError "Actual native component ground fields differ"
    -- The operand comparison alone does not establish conversion. The kernel checks
    -- the actual C-prime map at the exact A-prime intermediate type below.
    let rL ← rawComponentTransLinearLevel al aa 0
    let aL ← rawComponentTransLinearLevel al aa 8
    let bL ← rawComponentTransLinearLevel al aa 9
    let cL ← rawComponentTransLinearLevel bl bb 9
    let ls ← ctor.levelParams.mapM fun n =>
      match n with
      | `r => pure rL
      | `a => pure aL
      | `b => pure bL
      | `c => pure cL
      | _ => throwError "Unexpected abstract trans universe"
    let e := mkAppN (mkConst inputSplit.name us) xs
    let f := mkAppN (mkConst actualProduct.name us) xs
    let args := #[aa[0]!,aa[2]!,aa[8]!,aa[9]!,bb[9]!,
      aa[10]!,aa[11]!,bb[11]!,aa[12]!,aa[13]!,bb[13]!,e,f]
    let target ← rawComponentTransInstantiate
      (ctor.type.instantiateLevelParams ctor.levelParams ls) args
    let term := mkAppN (mkConst ctor.name ls) args
    let ty ← mkForallFVars xs target
    let val ← mkLambdaFVars xs term
    pure (ty,val)
  liftCoreM <| addDecl (.defnDecl {
    name := `BiranII.NativeFiniteUnionComponentCohomology.nativeUnionActualComponentCohomologyProductEquiv
    levelParams := inputSplit.levelParams
    type := ty
    value := val
    hints := .regular 1
    safety := .safe })
end
end BiranII.NativeFiniteUnionComponentCohomology
