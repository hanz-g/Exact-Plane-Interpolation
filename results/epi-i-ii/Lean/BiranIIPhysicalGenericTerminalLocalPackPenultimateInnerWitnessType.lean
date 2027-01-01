import BiranIIPhysicalGenericTerminalLocalPackInnerCenterType

/-! The literal penultimate existential and its already checked innermost continuation from the already checked original
inner-centre proposition. The preceding two actual witnesses are
substituted in the raw Expr using bound variables; no local geometry
or original telescope is elaborated again. -/
namespace BiranII.PhysicalGenericTerminalLocalPackPenultimateInnerWitnessType
open Lean Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private def rawBound (ctx : Array Name) (n : Name) : CoreM Expr := do
  for i in [:ctx.size] do
    if ctx[ctx.size-1-i]!.eraseMacroScopes == n.eraseMacroScopes then
      return .bvar i
  throwError "Missing original stored bound witness {n}"

private partial def skipRawWitnesses (t : Expr) (ctx : Array Name)
    (ns : Array Name) (i : Nat) : CoreM Expr := do
  if i == ns.size then return t
  match t.consumeMData with
  | .letE n ty v b nd =>
    let out ← skipRawWitnesses b (ctx.push n) ns i
    pure (.letE n ty v out nd)
  | t =>
    unless t.getAppFn.isConstOf ``Exists do
      throwError "Expected original stored inner existential {i}"
    let aa := t.getAppArgs
    let .lam _ _ b _ := aa[1]!.consumeMData
      | throwError "Expected original stored existential binder"
    let x ← rawBound ctx ns[i]!
    skipRawWitnesses (b.instantiate1 x) ctx ns (i+1)

private partial def rawLastInnerType (t : Expr) (ctx : Array Name) : CoreM Expr := do
  match t.consumeMData with
  | .forallE n ty b bi =>
    let out ← rawLastInnerType b (ctx.push n)
    pure (.forallE n ty out bi)
  | .letE n ty v b nd =>
    let out ← rawLastInnerType b (ctx.push n)
    pure (.letE n ty v out nd)
  | t =>
    skipRawWitnesses t ctx #[`Jsel,`Bsel] 0

run_cmd do
  let .defnInfo d ← getConstInfo
    ``BiranII.PhysicalGenericTerminalLocalPackInnerCenterType.actual_terminal_raw_innercenter_type
    | throwError "Missing independently checked raw inner-centre proposition"
  let p ← liftCoreM <| rawLastInnerType d.value #[]
  liftCoreM <| addDecl (.defnDecl {
    name := `BiranII.PhysicalGenericTerminalLocalPackPenultimateInnerWitnessType.actual_terminal_raw_penultimate_inner_witness_type
    levelParams := d.levelParams
    type := mkSort Level.zero
    value := p
    hints := .abbrev
    safety := .safe })
end BiranII.PhysicalGenericTerminalLocalPackPenultimateInnerWitnessType
