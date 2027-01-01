import BiranIIPhysicalGenericTerminalLocalPackMarkedChartsType
import BiranIIPhysicalGenericTerminalLocalPackMarkedDisjoint

/-! The exact original marked chart-factor conjunction, using the
already checked Chart2 theorem on the same stored Numeric arguments
and the actual marked-disjoint continuation. A single named-schema
And.intro; no chart geometry is re-elaborated. -/
namespace BiranII.PhysicalGenericTerminalNamedRawTheoremConjunction
open Lean Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private partial def rawTheoremConjunction (t : Expr) (ctx : Array Bool)
    (fieldName next : Name) (lv : List Level) : CoreM Expr := do
  match t.consumeMData with
  | .forallE n ty b bi =>
    let out ← rawTheoremConjunction b (ctx.push true) fieldName next lv
    pure (.lam n ty out bi)
  | .letE n ty v b nd =>
    let out ← rawTheoremConjunction b (ctx.push false) fieldName next lv
    pure (.letE n ty v out nd)
  | t =>
    unless t.getAppFn.isConstOf ``And do
      throwError "Expected exactly one stored original conjunction"
    let aa := t.getAppArgs
    let mut args : Array Expr := #[]
    for j in [:ctx.size] do
      if ctx[j]! then
        args := args.push (.bvar (ctx.size-1-j))
    let hField := mkAppN (mkConst fieldName lv) args
    let hNext := mkAppN (mkConst next lv) args
    pure (mkAppN (mkConst ``And.intro) #[aa[0]!,aa[1]!,hField,hNext])

def emitRawTheoremConjunction (name raw fieldName next : Name) : CommandElabM Unit := do
  let .defnInfo d ← getConstInfo raw
    | throwError "Expected independently checked raw original proposition"
  let h ← getConstInfo fieldName
  let q ← getConstInfo next
  unless d.levelParams == h.levelParams && d.levelParams == q.levelParams do
    throwError "Original conjunction universes mismatch"
  let proof ← liftCoreM <| rawTheoremConjunction d.value #[] fieldName next
    (d.levelParams.map Level.param)
  liftCoreM <| addDecl (.thmDecl {
    name := name
    levelParams := d.levelParams
    type := mkConst raw (d.levelParams.map Level.param)
    value := proof })

end BiranII.PhysicalGenericTerminalNamedRawTheoremConjunction

namespace BiranII.PhysicalGenericTerminalLocalPackMarkedCharts
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNamedRawTheoremConjunction
run_cmd do
  emitRawTheoremConjunction
    `BiranII.PhysicalGenericTerminalLocalPackMarkedCharts.actual_terminal_pack_marked_charts
    ``BiranII.PhysicalGenericTerminalLocalPackMarkedChartsType.actual_terminal_raw_marked_charts_type
    ``BiranII.PhysicalGenericTerminalGenericChart.actual_physical_generic_terminal_chart_factors
    ``BiranII.PhysicalGenericTerminalLocalPackMarkedDisjoint.actual_terminal_pack_marked_disjoint
end BiranII.PhysicalGenericTerminalLocalPackMarkedCharts
