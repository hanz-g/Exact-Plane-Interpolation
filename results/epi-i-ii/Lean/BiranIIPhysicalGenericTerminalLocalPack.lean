import BiranIIPhysicalGenericTerminalLocalPackGenericIso

/-! Use the source scheme of the stored isomorphism eT as the final local witness. All marked
data remain fixed. -/
namespace BiranII.PhysicalGenericTerminalLocalPack
open Lean Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private def rawBoundType (ctx : Array (Name × Bool × Expr)) (n : Name) :
    CoreM Expr := do
  for i in [:ctx.size] do
    let e := ctx[ctx.size-1-i]!
    if e.1.eraseMacroScopes == n.eraseMacroScopes then
      return e.2.2.liftLooseBVars 0 (i+1)
  throwError "Missing actual stored original isomorphism"

private partial def rawIsoSourceWitness (t : Expr) (ctx : Array (Name × Bool × Expr))
    (next : Name) (lv : List Level) : CoreM Expr := do
  match t.consumeMData with
  | .forallE n ty b bi =>
    let out ← rawIsoSourceWitness b (ctx.push (n,true,ty)) next lv
    pure (.lam n ty out bi)
  | .letE n ty v b nd =>
    let out ← rawIsoSourceWitness b (ctx.push (n,false,ty)) next lv
    pure (.letE n ty v out nd)
  | t =>
    let .const n us := t.getAppFn
      | throwError "Expected the original generic source existential"
    unless n == ``Exists do
      throwError "Expected the original generic source existential"
    let hTy := (← rawBoundType ctx `eT).consumeMData
    unless hTy.getAppFn.isConstOf ``CategoryTheory.Iso do
      throwError "Actual stored original eT isomorphism changed"
    let a := hTy.getAppArgs
    unless a.size ≥ 2 do
      throwError "Missing actual original isomorphism objects"
    let witness := a[a.size-2]!
    let aa := t.getAppArgs
    let mut args : Array Expr := #[]
    for j in [:ctx.size] do
      if ctx[j]!.2.1 then
        args := args.push (.bvar (ctx.size-1-j))
    let hNext := mkAppN (mkConst next lv) args
    pure (mkAppN (mkConst ``Exists.intro us) #[aa[0]!,aa[1]!,witness,hNext])

run_cmd do
  let raw := ``BiranII.PhysicalGenericTerminalLocalPackFullType.actual_terminal_raw_full_pack_type
  let next := ``BiranII.PhysicalGenericTerminalLocalPackGenericIso.actual_terminal_pack_generic_iso
  let .defnInfo d ← getConstInfo raw
    | throwError "Expected independently checked original full local-pack proposition"
  let q ← getConstInfo next
  unless d.levelParams == q.levelParams do
    throwError "Original generic source universe mismatch"
  let lv := d.levelParams.map Level.param
  let proof ← liftCoreM <| rawIsoSourceWitness d.value #[] next lv
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalGenericTerminalLocalPack.actual_physical_generic_terminal_local_pack
    levelParams := d.levelParams
    type := mkConst raw lv
    value := proof })
end BiranII.PhysicalGenericTerminalLocalPack
