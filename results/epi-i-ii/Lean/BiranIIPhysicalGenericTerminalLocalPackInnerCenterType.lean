import BiranIIPhysicalGenericTerminalNormalizedPack

/-! Independent literal inner-centre suffix of the original terminal.
Compute its raw proposition from the checked stored Numeric telescope,
without constructing any witness or proof. -/
namespace BiranII.PhysicalGenericTerminalLocalPackInnerCenterType
open Lean Lean.Meta Lean.Elab Lean.Elab.Term Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNormalizedPack
set_option autoImplicit false

def emitOriginalRawSuffixType (name : Name) (start : Nat) : CommandElabM Unit := do
  let d ← getConstInfo
    ``BiranII.PhysicalGenericTerminalLocalNumeric.actual_physical_generic_terminal_local_numeric
  let (p,_) ← liftTermElabM <| withNormalizedOriginalSuffix start fun xs _ tail => do
    let p ← mkForallFVars xs tail (generalizeNondepLet := false)
    pure (p,mkSort Level.zero)
  liftCoreM <| addDecl (.defnDecl {
    name := name
    levelParams := d.levelParams
    type := mkSort Level.zero
    value := p
    hints := .abbrev
    safety := .safe })

run_cmd do
  emitOriginalRawSuffixType
    `BiranII.PhysicalGenericTerminalLocalPackInnerCenterType.actual_terminal_raw_innercenter_type 14
end BiranII.PhysicalGenericTerminalLocalPackInnerCenterType
