import BiranIIPhysicalGenericTerminalLocalPackGenericIsoType
import BiranIIPhysicalGenericTerminalLocalPackGenericGround

/-! Recover the isomorphism eT while keeping the ground map and all the marked data. -/
namespace BiranII.PhysicalGenericTerminalLocalPackGenericIso
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNamedRawOneWitness
set_option autoImplicit false
run_cmd do
  emitRawOneWitness
    `BiranII.PhysicalGenericTerminalLocalPackGenericIso.actual_terminal_pack_generic_iso
    ``BiranII.PhysicalGenericTerminalLocalPackGenericIsoType.actual_terminal_raw_generic_iso_type
    `eT
    ``BiranII.PhysicalGenericTerminalLocalPackGenericGround.actual_terminal_pack_generic_ground
end BiranII.PhysicalGenericTerminalLocalPackGenericIso
