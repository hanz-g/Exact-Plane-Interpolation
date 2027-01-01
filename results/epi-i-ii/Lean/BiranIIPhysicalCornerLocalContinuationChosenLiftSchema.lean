import BiranIIPhysicalCornerLocalContinuationSchema
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Type-only extraction of the exact original local continuation with its
vertical label witnesses already fixed by the native selected residue packet.
Replace only the previous per-label existential integrality premise by the
actual chosen lift, its equation, and its own native integral/off row.
The original D result on this same lift is the target. No physical theorem
or numerical bound is proved in this declaration. -/
namespace BiranII.PhysicalCornerLocalContinuationChosenLiftSchema
open Lean Lean.Meta Lean.Elab Command
open BiranII.PhysicalCornerLocalContinuationSchema
set_option autoImplicit false

private def chosenPairAnd (p : Expr) : MetaM (Expr × Expr) := do
  let p ← whnf p
  unless p.getAppFn.isConstOf ``And do
    throwError "Expected the literal original conjunction"
  let a := p.getAppArgs
  unless a.size == 2 do throwError "Unexpected original conjunction arity"
  pure (a[0]!,a[1]!)

private def selectedRowType (hAll vE : Expr) : MetaM Expr := do
  forallTelescopeReducing (← inferType hAll) fun is result => do
    let result := (← whnf result).consumeMData
    unless is.size == 1 && result.getAppFn.isConstOf ``Exists do
      throwError "Expected one original per-label existential selected row: {is.size} binders, head {result.getAppFn.constName?}"
    let args := result.getAppArgs
    let .lam _ _ body _ := args[1]!.consumeMData
      | throwError "Expected original selected vertical witness binder"
    let paired := body.instantiate1 (mkApp vE is[0]!)
    let (_,actualSelected) ← chosenPairAnd paired
    mkForallFVars is actualSelected

/-- Keep every exact original local operand, but replace the last hAll by
the chosen native lift and its actual own selected row. This is the public
rigid context shared by the independent schema and the checked proof. -/
def withExactChosenPhysicalContinuation
    (k : Array Expr → Expr → Expr → Expr → Expr → Expr → MetaM Expr) : MetaM Expr := do
  withExactPhysicalContinuation fun xs result => do
    let hAll := xs.back!
    let d ← hAll.fvarId!.getDecl
    unless d.userName.eraseMacroScopes == `hAll && result.getAppFn.isConstOf ``Exists do
      throwError "Expected exact local continuation and last original hAll"
    let fixed := xs.pop
    let args := result.getAppArgs
    let .lam n ty body _ := args[1]!.consumeMData
      | throwError "Expected actual D output vertical-family binder"
    unless n.eraseMacroScopes == `vE do
      throwError "Unexpected D output vertical-family binder {n}"
    withLocalDeclD `vEGiven ty fun vE => do
      let (liftType,rawResult) ← chosenPairAnd (body.instantiate1 vE)
      withLocalDeclD `hvEGiven liftType fun hvE => do
        let actualSelected ← selectedRowType hAll vE
        unless !actualSelected.containsFVar hAll.fvarId! &&
            !rawResult.containsFVar hAll.fvarId! do
          throwError "Original selected row unexpectedly depends on old hAll proof"
        withLocalDeclD `hSelectedGiven actualSelected fun hSelected =>
          k fixed hAll vE hvE hSelected rawResult

run_cmd do
  let old := ``BiranII.PhysicalCornerLocalContinuationSchema.actual_physical_corner_local_continuation_statement
  let .defnInfo d ← getConstInfo old | throwError "Expected checked original local continuation statement"
  let actualProp ← liftTermElabM <| withExactChosenPhysicalContinuation fun xs _ vE hvE hSelected raw =>
    mkForallFVars (xs ++ #[vE,hvE,hSelected]) raw (generalizeNondepLet := false)
  liftCoreM <| addDecl (.defnDecl {
    name := `BiranII.PhysicalCornerLocalContinuationChosenLiftSchema.actual_physical_corner_local_continuation_chosen_lift_statement
    levelParams := d.levelParams
    type := mkSort Level.zero
    value := actualProp
    hints := .abbrev
    safety := .safe })

end BiranII.PhysicalCornerLocalContinuationChosenLiftSchema
