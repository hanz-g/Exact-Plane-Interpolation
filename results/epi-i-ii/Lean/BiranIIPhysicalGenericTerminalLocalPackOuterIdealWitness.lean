import BiranIIPhysicalGenericTerminalLocalPackOuterIdealWitnessType
import BiranIIPhysicalGenericTerminalLocalPackInnerCenter

/-! Recover Isel with the same scheme, line and inner centre. -/
namespace BiranII.PhysicalGenericTerminalLocalPackOuterIdealWitness
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNamedRawOneWitness
set_option autoImplicit false
run_cmd do
  emitRawOneWitness
    `BiranII.PhysicalGenericTerminalLocalPackOuterIdealWitness.actual_terminal_pack_outer_ideal_witness
    ``BiranII.PhysicalGenericTerminalLocalPackOuterIdealWitnessType.actual_terminal_raw_outer_ideal_witness_type
    `Isel
    ``BiranII.PhysicalGenericTerminalLocalPackInnerCenter.actual_terminal_pack_innercenter
end BiranII.PhysicalGenericTerminalLocalPackOuterIdealWitness
