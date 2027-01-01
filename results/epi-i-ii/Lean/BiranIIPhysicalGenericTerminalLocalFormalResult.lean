import BiranIIPhysicalGenericTerminalLocalFormalResultType

/-! Apply FormalUpper to obtain the formal branch result over the local parameters. -/
namespace BiranII.PhysicalGenericTerminalLocalFormalResult
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalLocalFormalResultType
set_option autoImplicit false

private partial def rawFormalProof (t : Expr) (ctx : Array Bool)
    (formal : Name) (lv : List Level) (n : Nat) : CoreM Expr := do
  match t.consumeMData with
  | .forallE k ty b bi =>
    let out ← rawFormalProof b (ctx.push true) formal lv n
    pure (.lam k ty out bi)
  | .letE k ty v b nd =>
    let out ← rawFormalProof b (ctx.push false) formal lv n
    pure (.letE k ty v out nd)
  | _ =>
    let args ← rawFormalArgs ctx n
    pure (mkAppN (mkConst formal lv) args)

run_cmd do
  let raw := ``BiranII.PhysicalGenericTerminalLocalFormalResultType.actual_terminal_raw_local_formal_result_type
  let formal := ``BiranII.PhysicalGenericTerminalFormal.actual_physical_generic_terminal_same_branch_upper
  let .defnInfo d ← getConstInfo
    ``BiranII.PhysicalGenericTerminalLocalAssemblyType.actual_terminal_raw_local_assembly_type
    | throwError "Expected independently checked original local type"
  let .defnInfo q ← getConstInfo raw
    | throwError "Expected independently checked actual formal result type"
  let h ← getConstInfo formal
  unless d.levelParams == q.levelParams && d.levelParams == h.levelParams do
    throwError "Original formal universes changed"
  let lv := d.levelParams.map Level.param
  let proof ← liftCoreM <| rawFormalProof d.value #[] formal lv (rawForallCount h.type)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalGenericTerminalLocalFormalResult.actual_terminal_local_formal_result
    levelParams := d.levelParams
    type := mkConst raw lv
    value := proof })
end BiranII.PhysicalGenericTerminalLocalFormalResult
