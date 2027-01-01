import BiranIIPhysicalGenericTerminalLocalPackInnerSchemeWitness

/-! Recover Jsel with the fixed Bsel, rB and Mlocal data. -/
namespace BiranII.PhysicalGenericTerminalLocalPackInnerCenter
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNamedRawOneWitness
set_option autoImplicit false
run_cmd do
  emitRawOneWitness
    `BiranII.PhysicalGenericTerminalLocalPackInnerCenter.actual_terminal_pack_innercenter
    ``BiranII.PhysicalGenericTerminalLocalPackInnerCenterType.actual_terminal_raw_innercenter_type
    `Jsel
    ``BiranII.PhysicalGenericTerminalLocalPackInnerSchemeWitness.actual_terminal_pack_inner_scheme_witness
end BiranII.PhysicalGenericTerminalLocalPackInnerCenter
