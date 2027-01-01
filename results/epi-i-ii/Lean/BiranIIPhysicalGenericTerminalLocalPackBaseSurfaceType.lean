import BiranIIPhysicalGenericTerminalLocalPackBaseType

/-! The exact original surface map equation and the already actual marked and outer-centre
continuation. Drop only the preceding literal ground-map conjunct of the base suffix. Keep all
original universal and let binders; no proof or geometric computation. -/
namespace BiranII.PhysicalGenericTerminalLocalPackBaseSurfaceType
open Lean Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private partial def skipRawConjunctions (t : Expr) (i : Nat) : CoreM Expr := do
  if i == 0 then return t
  match t.consumeMData with
  | .letE n ty v b nd =>
    let out ← skipRawConjunctions b i
    pure (.letE n ty v out nd)
  | t =>
    unless t.getAppFn.isConstOf ``And do
      throwError "Expected original stored conjunction"
    let aa := t.getAppArgs
    skipRawConjunctions aa[1]! (i-1)

private partial def rawBaseSurfaceType (t : Expr) : CoreM Expr := do
  match t.consumeMData with
  | .forallE n ty b bi =>
    let out ← rawBaseSurfaceType b
    pure (.forallE n ty out bi)
  | .letE n ty v b nd =>
    let out ← rawBaseSurfaceType b
    pure (.letE n ty v out nd)
  | t => skipRawConjunctions t 1

run_cmd do
  let .defnInfo d ← getConstInfo
    ``BiranII.PhysicalGenericTerminalLocalPackBaseType.actual_terminal_raw_base_type
    | throwError "Missing independently checked raw base proposition"
  let p ← liftCoreM <| rawBaseSurfaceType d.value
  liftCoreM <| addDecl (.defnDecl {
    name := `BiranII.PhysicalGenericTerminalLocalPackBaseSurfaceType.actual_terminal_raw_base_surface_type
    levelParams := d.levelParams
    type := mkSort Level.zero
    value := p
    hints := .abbrev
    safety := .safe })
end BiranII.PhysicalGenericTerminalLocalPackBaseSurfaceType
