import BiranIIPhysicalGenericTerminalLocalPackMarkedType

/-! The exact original marked disjointness conjunction and the already actual outer-centre
continuation. Drop only the preceding two literal conjuncts of the marked suffix. Keep all
original universal and let binders; no proof or geometric computation. -/
namespace BiranII.PhysicalGenericTerminalLocalPackMarkedDisjointType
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

private partial def rawMarkedDisjointType (t : Expr) : CoreM Expr := do
  match t.consumeMData with
  | .forallE n ty b bi =>
    let out ← rawMarkedDisjointType b
    pure (.forallE n ty out bi)
  | .letE n ty v b nd =>
    let out ← rawMarkedDisjointType b
    pure (.letE n ty v out nd)
  | t => skipRawConjunctions t 2

run_cmd do
  let .defnInfo d ← getConstInfo
    ``BiranII.PhysicalGenericTerminalLocalPackMarkedType.actual_terminal_raw_marked_type
    | throwError "Missing independently checked raw marked proposition"
  let p ← liftCoreM <| rawMarkedDisjointType d.value
  liftCoreM <| addDecl (.defnDecl {
    name := `BiranII.PhysicalGenericTerminalLocalPackMarkedDisjointType.actual_terminal_raw_marked_disjoint_type
    levelParams := d.levelParams
    type := mkSort Level.zero
    value := p
    hints := .abbrev
    safety := .safe })
end BiranII.PhysicalGenericTerminalLocalPackMarkedDisjointType
