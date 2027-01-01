import BiranIIPhysicalGenericTerminalLocalPackFullType

/-! Exact original suffix at position 1, directly from the independently checked full
proposition. Substitute only the source scheme of the actual original eT isomorphism, using its
stored bound type and the same Iso argument selector as the normalizedWitnessAt. Preserve every
forall and let binder, with no new Meta telescope. -/
namespace BiranII.PhysicalGenericTerminalLocalPackGenericIsoType
open Lean Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private def rawBoundType (ctx : Array (Name × Expr)) (n : Name) : CoreM Expr := do
  for i in [:ctx.size] do
    let e := ctx[ctx.size-1-i]!
    if e.1.eraseMacroScopes == n.eraseMacroScopes then
      return e.2.liftLooseBVars 0 (i+1)
  throwError "Missing original stored isomorphism"

private partial def rawIsoType (t : Expr) (ctx : Array (Name × Expr)) : CoreM Expr := do
  match t.consumeMData with
  | .forallE n ty b bi =>
    let out ← rawIsoType b (ctx.push (n,ty))
    pure (.forallE n ty out bi)
  | .letE n ty v b nd =>
    let out ← rawIsoType b (ctx.push (n,ty))
    pure (.letE n ty v out nd)
  | t =>
    unless t.getAppFn.isConstOf ``Exists do
      throwError "Expected the original generic source existential"
    let hTy := (← rawBoundType ctx `eT).consumeMData
    unless hTy.getAppFn.isConstOf ``CategoryTheory.Iso do
      throwError "Actual stored original eT isomorphism changed"
    let a := hTy.getAppArgs
    unless a.size ≥ 2 do
      throwError "Missing actual original isomorphism objects"
    let aa := t.getAppArgs
    let .lam _ _ b _ := aa[1]!.consumeMData
      | throwError "Expected actual original source binder"
    pure (b.instantiate1 a[a.size-2]!)

run_cmd do
  let .defnInfo d ← getConstInfo
    ``BiranII.PhysicalGenericTerminalLocalPackFullType.actual_terminal_raw_full_pack_type
    | throwError "Missing actual original full local-pack proposition"
  let p ← liftCoreM <| rawIsoType d.value #[]
  liftCoreM <| addDecl (.defnDecl {
    name := `BiranII.PhysicalGenericTerminalLocalPackGenericIsoType.actual_terminal_raw_generic_iso_type
    levelParams := d.levelParams
    type := mkSort Level.zero
    value := p
    hints := .abbrev
    safety := .safe })
end BiranII.PhysicalGenericTerminalLocalPackGenericIsoType
