import BiranIIPhysicalGenericTerminalCuts

/-! Specify the local continuation after 25 witnesses and 39 conjuncts, retaining hCorner and
the terminal proposition. -/
namespace BiranII.PhysicalGenericTerminalLocalAssemblyType
open Lean Lean.Meta Lean.Elab Lean.Elab.Term Lean.Elab.Command
open BiranII.PhysicalGenericTerminalCuts
set_option autoImplicit false

run_cmd do
  let .defnInfo d ← getConstInfo terminalSchema
    | throwError "Expected original terminal statement"
  let (p,_) ← liftTermElabM <| withExactTerminalCut 39 25 fun xs _ a target =>
    withLocalDeclD `hCorner a fun hCorner => do
      let p ← mkForallFVars (xs.push hCorner) target (generalizeNondepLet := false)
      pure (p,mkSort Level.zero)
  liftCoreM <| addDecl (.defnDecl {
    name := `BiranII.PhysicalGenericTerminalLocalAssemblyType.actual_terminal_raw_local_assembly_type
    levelParams := d.levelParams
    type := mkSort Level.zero
    value := p
    hints := .abbrev
    safety := .safe })
end BiranII.PhysicalGenericTerminalLocalAssemblyType
