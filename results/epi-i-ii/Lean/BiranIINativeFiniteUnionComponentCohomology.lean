import BiranIINativeUnionMiddleToOptionCohomology
import BiranIINativeUnionActualComponentCohomologyProduct
import Lean.Elab.Command

/-! Exact original middle cohomology via the actual finite product specialization and the strict
original native closed-component D-prime comparison. Compose their checked operands with the
abstract transitivity constructor. No new mathematical input. -/
namespace BiranII.NativeFiniteUnionComponentCohomology
open Lean Lean.Meta Lean.Elab Lean.Elab.Term Lean.Elab.Command
set_option autoImplicit false
noncomputable section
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
  let inputSplit ← getConstInfo ``nativeUnionMiddleToOptionCohomologyEquiv
  let actualProduct ← getConstInfo ``nativeUnionActualComponentCohomologyProductEquiv
  let ctor ← getConstInfo ``nativeRawComponentTransCongr
  let us := inputSplit.levelParams.map Level.param
  unless actualProduct.levelParams == inputSplit.levelParams do
    throwError "Actual native component universes changed"
  let (ty,val) ← liftTermElabM <| forallTelescope inputSplit.type fun xs firstType => do
    let otherCount ← forallTelescope actualProduct.type fun ys _ => pure ys.size
    -- The actual product sheaf requires Finite ι. The already-checked
    -- componentwise comparison may omit that unused instance from its
    -- declaration telescope; keep it in the original middle telescope.
    let mut otherArgs := xs
    if otherCount != xs.size then
      otherArgs := #[]
      for x in xs do
        let decl ← getFVarLocalDecl x
        if !decl.type.consumeMData.getAppFn.isConstOf ``Finite then
          otherArgs := otherArgs.push x
    unless otherArgs.size == otherCount do
      throwError "Actual native middle and component input telescopes differ"
    let secondType ← rawComponentTransInstantiate actualProduct.type otherArgs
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
    let f := mkAppN (mkConst actualProduct.name us) otherArgs
    let args := #[aa[0]!,aa[2]!,aa[8]!,aa[9]!,bb[9]!,
      aa[10]!,aa[11]!,bb[11]!,aa[12]!,aa[13]!,bb[13]!,e,f]
    let target ← rawComponentTransInstantiate
      (ctor.type.instantiateLevelParams ctor.levelParams ls) args
    let term := mkAppN (mkConst ctor.name ls) args
    let ty ← mkForallFVars xs target
    let val ← mkLambdaFVars xs term
    pure (ty,val)
  liftCoreM <| addDecl (.defnDecl {
    name := `BiranII.NativeFiniteUnionComponentCohomology.nativeUnionMiddleCohomologyActualEquiv
    levelParams := inputSplit.levelParams
    type := ty
    value := val
    hints := .regular 1
    safety := .safe })
end
end BiranII.NativeFiniteUnionComponentCohomology
