import BiranIIPhysicalCornerLocalContinuationSchema
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Replace the per-label existence hypothesis hAll by the chosen lift, its cut equation and the
corresponding integrality and complement conditions. All subsequent fields refer to that lift. -/
namespace BiranII.PhysicalCornerLocalContinuationChosenLift.Literal
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

private partial def stripOriginalLets (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ val body _ => stripOriginalLets (body.instantiate1 val)
  | t => t

private def readOriginalAnd (e : Expr) : MetaM (Expr × Expr) := do
  let t := stripOriginalLets e
  unless t.getAppFn.isConstOf ``And do
    throwError "Expected literal original conjunction"
  let a := t.getAppArgs
  unless a.size == 2 do throwError "Unexpected original conjunction arity"
  pure (a[0]!,a[1]!)

private def selectedIntegralRow (oldType givenLift : Expr) : MetaM Expr := do
  let .forallE n dom body bi := oldType.consumeMData
    | throwError "Expected original per-label forall"
  withLocalDecl n bi dom fun i => do
    let row := stripOriginalLets (body.instantiate1 i)
    unless row.getAppFn.isConstOf ``Exists do
      throwError "Expected original selected vertical witness after local lets"
    let es := row.getAppArgs
    let .lam _ _ tail _ := es[1]!.consumeMData
      | throwError "Expected original per-label witness binder"
    let (_,ownSelected) ← readOriginalAnd (tail.instantiate1 (mkApp givenLift i))
    mkForallFVars #[i] ownSelected

private def replaceOriginalHAll (xs : Array Expr) (oldType rawResult : Expr) : MetaM Expr := do
  let out := stripOriginalLets rawResult
  unless out.getAppFn.isConstOf ``Exists do
    throwError "Expected exact original D output existential"
  let args := out.getAppArgs
  let .lam n ty tail _ := args[1]!.consumeMData
    | throwError "Expected the actual original D lift binder"
  unless n.eraseMacroScopes == `vE do
    throwError "Unexpected original D selected lift name {n}"
  withLocalDeclD `vEGiven ty fun vE => do
    let (liftEquation,ownPayload) ← readOriginalAnd (tail.instantiate1 vE)
    withLocalDeclD `hvEGiven liftEquation fun hvE => do
      let chosenRow ← selectedIntegralRow oldType vE
      withLocalDeclD `hSelectedGiven chosenRow fun hSelected =>
        mkForallFVars (xs ++ #[vE,hvE,hSelected]) ownPayload (generalizeNondepLet := false)

private partial def traverseOriginalLocal (raw : Expr) (xs : Array Expr) : MetaM Expr := do
  match raw.consumeMData with
  | .letE n ty val body nondep =>
    withLetDecl n ty val
      (fun x => traverseOriginalLocal (body.instantiate1 x) (xs.push x)) (nondep := nondep)
  | .forallE n ty body bi =>
    if n.eraseMacroScopes == `hAll then
      withLocalDecl n bi ty fun hAll => do
        let target := body.instantiate1 hAll
        if target.containsFVar hAll.fvarId! then
          throwError "Unexpected dependence of original D proposition on hAll proof"
        replaceOriginalHAll xs ty target
    else
      withLocalDecl n bi ty fun x =>
        traverseOriginalLocal (body.instantiate1 x) (xs.push x)
  | _ => throwError "Missing final hAll in original local continuation proposition"

run_cmd do
  let original := ``BiranII.PhysicalCornerLocalContinuationSchema.actual_physical_corner_local_continuation_statement
  let .defnInfo d ← getConstInfo original | throwError "Expected original checked local continuation proposition"
  let literal ← liftTermElabM <| traverseOriginalLocal d.value #[]
  liftCoreM <| addDecl (.defnDecl {
    name := `BiranII.PhysicalCornerLocalContinuationChosenLift.Literal.literal_physical_corner_local_continuation_chosen_lift_statement
    levelParams := d.levelParams
    type := mkSort Level.zero
    value := literal
    hints := .abbrev
    safety := .safe })

end BiranII.PhysicalCornerLocalContinuationChosenLift.Literal
