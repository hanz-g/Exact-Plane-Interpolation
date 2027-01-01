import BiranIIPhysicalGenericTerminalLocalPackMarkedCharts

/-! The original mark ground-section and closed-immersion field, using precisely the stored hmη
projections and the already actual chart, disjointness and outer-centre continuation. The kernel
checks the original independent proposition. No original geometry or global Meta context is
reconstructed. -/
namespace BiranII.PhysicalGenericTerminalLocalPackMarked
open Lean Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private partial def rawZetaHead (t : Expr) : Expr :=
  match t.consumeMData with
  | .letE _ _ v b _ => rawZetaHead (b.instantiate1 v)
  | t => t

private def rawAndArgs (t : Expr) : CoreM (Expr × Expr) := do
  let t := rawZetaHead t
  unless t.getAppFn.isConstOf ``And do
    throwError "Expected an original stored marked conjunction"
  let aa := t.getAppArgs
  pure (aa[0]!,aa[1]!)

/-- A binder type is stored under the original preceding binders.
Lift it by the number of binders between it and the current scope. -/
private def rawBoundType (ctx : Array (Name × Bool × Expr)) (n : Name) :
    CoreM (Nat × Expr) := do
  for i in [:ctx.size] do
    let e := ctx[ctx.size-1-i]!
    if e.1.eraseMacroScopes == n.eraseMacroScopes then
      return (i,e.2.2.liftLooseBVars 0 (i+1))
  throwError "Missing original stored bound proof {n}"

private def rawMarkedPair (fieldTy : Expr) (ctx : Array (Name × Bool × Expr)) :
    CoreM Expr := do
  let (i,hTy) ← rawBoundType ctx `hmη
  let .forallE _ _ body _ := rawZetaHead hTy
    | throwError "Missing original marked roster binder"
  let .forallE n ty _ bi := rawZetaHead fieldTy
    | throwError "Missing literal marked ground/closed binder"
  -- Under the new actual mark binder, hmη moves one de Bruijn index.
  let hp := mkApp (.bvar (i+1)) (.bvar 0)
  let (p,q) ← rawAndArgs body
  let qproof := mkAppN (mkConst ``And.right) #[p,q,hp]
  let (g,r) ← rawAndArgs q
  let hg := mkAppN (mkConst ``And.left) #[g,r,qproof]
  let rproof := mkAppN (mkConst ``And.right) #[g,r,qproof]
  let (c,v) ← rawAndArgs r
  let hc := mkAppN (mkConst ``And.left) #[c,v,rproof]
  pure (.lam n ty (mkAppN (mkConst ``And.intro) #[g,c,hg,hc]) bi)

private partial def rawMarkedConjunction (t : Expr)
    (ctx : Array (Name × Bool × Expr)) (next : Name) (lv : List Level) : CoreM Expr := do
  match t.consumeMData with
  | .forallE n ty b bi =>
    let out ← rawMarkedConjunction b (ctx.push (n,true,ty)) next lv
    pure (.lam n ty out bi)
  | .letE n ty v b nd =>
    let out ← rawMarkedConjunction b (ctx.push (n,false,ty)) next lv
    pure (.letE n ty v out nd)
  | t =>
    let (p,q) ← rawAndArgs t
    let hField ← rawMarkedPair p ctx
    let mut args : Array Expr := #[]
    for j in [:ctx.size] do
      if ctx[j]!.2.1 then
        args := args.push (.bvar (ctx.size-1-j))
    let hNext := mkAppN (mkConst next lv) args
    pure (mkAppN (mkConst ``And.intro) #[p,q,hField,hNext])

run_cmd do
  let raw := ``BiranII.PhysicalGenericTerminalLocalPackMarkedType.actual_terminal_raw_marked_type
  let next := ``BiranII.PhysicalGenericTerminalLocalPackMarkedCharts.actual_terminal_pack_marked_charts
  let .defnInfo d ← getConstInfo raw
    | throwError "Expected independently checked raw original marked proposition"
  let q ← getConstInfo next
  unless d.levelParams == q.levelParams do
    throwError "Original marked universes mismatch"
  let lv := d.levelParams.map Level.param
  let proof ← liftCoreM <| rawMarkedConjunction d.value #[] next lv
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalGenericTerminalLocalPackMarked.actual_terminal_pack_marked
    levelParams := d.levelParams
    type := mkConst raw lv
    value := proof })
end BiranII.PhysicalGenericTerminalLocalPackMarked
