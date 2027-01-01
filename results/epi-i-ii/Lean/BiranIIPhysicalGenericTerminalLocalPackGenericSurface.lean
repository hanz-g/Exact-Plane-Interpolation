import BiranIIPhysicalGenericTerminalLocalPackGenericSurfaceType
import BiranIIPhysicalGenericTerminalLocalPackGenericMarks

/-! Use the right side of the stored equality as the witness for toYη. -/
namespace BiranII.PhysicalGenericTerminalNamedRawEqRhsWitness
open Lean Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private def rawBoundType (ctx : Array (Name × Bool × Expr)) (n : Name) :
    CoreM Expr := do
  for i in [:ctx.size] do
    let e := ctx[ctx.size-1-i]!
    if e.1.eraseMacroScopes == n.eraseMacroScopes then
      return e.2.2.liftLooseBVars 0 (i+1)
  throwError "Missing original stored bound equality {n}"

private partial def rawEqRhsWitness (t : Expr) (ctx : Array (Name × Bool × Expr))
    (eqName next : Name) (lv : List Level) : CoreM Expr := do
  match t.consumeMData with
  | .forallE n ty b bi =>
    let out ← rawEqRhsWitness b (ctx.push (n,true,ty)) eqName next lv
    pure (.lam n ty out bi)
  | .letE n ty v b nd =>
    let out ← rawEqRhsWitness b (ctx.push (n,false,ty)) eqName next lv
    pure (.letE n ty v out nd)
  | t =>
    let .const n us := t.getAppFn
      | throwError "Expected original stored existential"
    unless n == ``Exists do
      throwError "Expected original stored existential"
    let hTy := (← rawBoundType ctx eqName).consumeMData
    unless hTy.getAppFn.isConstOf ``Eq do
      throwError "Expected actual stored original equality"
    let witness := hTy.getAppArgs[2]!
    let aa := t.getAppArgs
    let mut args : Array Expr := #[]
    for j in [:ctx.size] do
      if ctx[j]!.2.1 then
        args := args.push (.bvar (ctx.size-1-j))
    let hNext := mkAppN (mkConst next lv) args
    pure (mkAppN (mkConst ``Exists.intro us) #[aa[0]!,aa[1]!,witness,hNext])

def emitRawEqRhsWitness (name raw eqName next : Name) : CommandElabM Unit := do
  let .defnInfo d ← getConstInfo raw
    | throwError "Expected independently checked raw original proposition"
  let q ← getConstInfo next
  unless d.levelParams == q.levelParams do
    throwError "Original equality witness universes mismatch"
  let lv := d.levelParams.map Level.param
  let proof ← liftCoreM <| rawEqRhsWitness d.value #[] eqName next lv
  liftCoreM <| addDecl (.thmDecl {
    name := name
    levelParams := d.levelParams
    type := mkConst raw lv
    value := proof })

end BiranII.PhysicalGenericTerminalNamedRawEqRhsWitness

namespace BiranII.PhysicalGenericTerminalLocalPackGenericSurface
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNamedRawEqRhsWitness
run_cmd do
  emitRawEqRhsWitness
    `BiranII.PhysicalGenericTerminalLocalPackGenericSurface.actual_terminal_pack_generic_surface
    ``BiranII.PhysicalGenericTerminalLocalPackGenericSurfaceType.actual_terminal_raw_generic_surface_type
    `hTY
    ``BiranII.PhysicalGenericTerminalLocalPackGenericMarks.actual_terminal_pack_generic_marks
end BiranII.PhysicalGenericTerminalLocalPackGenericSurface
