import BiranIIPhysicalGenericTerminalLocalPackGenericGroundType
import BiranIIPhysicalGenericTerminalLocalPackGenericSurface

/-! The exact original generic ground map rη, selected from the stored hTground equation's right
side. -/
namespace BiranII.PhysicalGenericTerminalLocalPackGenericGround
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNamedRawEqRhsWitness
set_option autoImplicit false
run_cmd do
  emitRawEqRhsWitness
    `BiranII.PhysicalGenericTerminalLocalPackGenericGround.actual_terminal_pack_generic_ground
    ``BiranII.PhysicalGenericTerminalLocalPackGenericGroundType.actual_terminal_raw_generic_ground_type
    `hTground
    ``BiranII.PhysicalGenericTerminalLocalPackGenericSurface.actual_terminal_pack_generic_surface
end BiranII.PhysicalGenericTerminalLocalPackGenericGround
