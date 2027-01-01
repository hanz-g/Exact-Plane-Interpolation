import BiranIIPhysicalGenericTerminalLocalPackMarkedDisjointType
import BiranIIPhysicalGenericTerminalLocalPackOuterCenter

/-! One exact original marked disjointness conjunction. Use the stored actual hDisj and the
actual full outer-centre continuation. The kernel checks the proof against the proposition,
without rechecking the expanded raw theorem type. -/
namespace BiranII.PhysicalGenericTerminalNamedRawOneConjunction
open Lean Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private def rawBound (ctx : Array (Name × Bool)) (n : Name) : CoreM Expr := do
  for i in [:ctx.size] do
    if ctx[ctx.size-1-i]!.1.eraseMacroScopes == n.eraseMacroScopes then
      return .bvar i
  throwError "Missing original stored bound proof {n}"

private partial def rawOneConjunction (t : Expr) (ctx : Array (Name × Bool))
    (fieldName next : Name) (lv : List Level) : CoreM Expr := do
  match t.consumeMData with
  | .forallE n ty b bi =>
    let out ← rawOneConjunction b (ctx.push (n,true)) fieldName next lv
    pure (.lam n ty out bi)
  | .letE n ty v b nd =>
    let out ← rawOneConjunction b (ctx.push (n,false)) fieldName next lv
    pure (.letE n ty v out nd)
  | t =>
    unless t.getAppFn.isConstOf ``And do
      throwError "Expected exactly one stored original conjunction"
    let aa := t.getAppArgs
    let hField ← rawBound ctx fieldName
    let mut args : Array Expr := #[]
    for j in [:ctx.size] do
      if ctx[j]!.2 then
        args := args.push (.bvar (ctx.size-1-j))
    let hNext := mkAppN (mkConst next lv) args
    pure (mkAppN (mkConst ``And.intro) #[aa[0]!,aa[1]!,hField,hNext])

def emitRawOneConjunction (name raw fieldName next : Name) : CommandElabM Unit := do
  let .defnInfo d ← getConstInfo raw
    | throwError "Expected independently checked raw original proposition"
  let q ← getConstInfo next
  unless d.levelParams == q.levelParams do
    throwError "Original conjunction universes mismatch"
  let proof ← liftCoreM <| rawOneConjunction d.value #[] fieldName next
    (q.levelParams.map Level.param)
  liftCoreM <| addDecl (.thmDecl {
    name := name
    levelParams := d.levelParams
    type := mkConst raw (d.levelParams.map Level.param)
    value := proof })

end BiranII.PhysicalGenericTerminalNamedRawOneConjunction

namespace BiranII.PhysicalGenericTerminalLocalPackMarkedDisjoint
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNamedRawOneConjunction
run_cmd do
  emitRawOneConjunction
    `BiranII.PhysicalGenericTerminalLocalPackMarkedDisjoint.actual_terminal_pack_marked_disjoint
    ``BiranII.PhysicalGenericTerminalLocalPackMarkedDisjointType.actual_terminal_raw_marked_disjoint_type
    `hDisj
    ``BiranII.PhysicalGenericTerminalLocalPackOuterCenter.actual_terminal_pack_outercenter
end BiranII.PhysicalGenericTerminalLocalPackMarkedDisjoint
