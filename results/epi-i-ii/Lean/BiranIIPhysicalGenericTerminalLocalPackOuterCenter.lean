import BiranIIPhysicalGenericTerminalLocalPackOuterGroundWitness

/-! Recover Zk while preserving rZ, Mcentral, Isel and the inner centre. -/
namespace BiranII.PhysicalGenericTerminalLocalPackOuterCenter
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNamedRawOneWitness
set_option autoImplicit false
run_cmd do
  emitRawOneWitness
    `BiranII.PhysicalGenericTerminalLocalPackOuterCenter.actual_terminal_pack_outercenter
    ``BiranII.PhysicalGenericTerminalLocalPackOuterCenterType.actual_terminal_raw_outercenter_type
    `Zk
    ``BiranII.PhysicalGenericTerminalLocalPackOuterGroundWitness.actual_terminal_pack_outer_ground_witness
end BiranII.PhysicalGenericTerminalLocalPackOuterCenter
