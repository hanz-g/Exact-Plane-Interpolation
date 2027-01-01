import BiranIIPhysicalGenericTerminalLocalPackBaseSurface

/-! The exact original ground map equation hTground with actual surface, marked and outer-centre
continuation. -/
namespace BiranII.PhysicalGenericTerminalLocalPackBase
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNamedRawOneConjunction
set_option autoImplicit false
run_cmd do
  emitRawOneConjunction
    `BiranII.PhysicalGenericTerminalLocalPackBase.actual_terminal_pack_base
    ``BiranII.PhysicalGenericTerminalLocalPackBaseType.actual_terminal_raw_base_type
    `hTground
    ``BiranII.PhysicalGenericTerminalLocalPackBaseSurface.actual_terminal_pack_base_surface
end BiranII.PhysicalGenericTerminalLocalPackBase
