import BiranIIPhysicalGenericTerminalLocalPackBaseSurfaceType
import BiranIIPhysicalGenericTerminalLocalPackMarked

/-! The exact original surface map equation hTY and actual marked and outer-centre continuation. -/
namespace BiranII.PhysicalGenericTerminalLocalPackBaseSurface
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNamedRawOneConjunction
set_option autoImplicit false
run_cmd do
  emitRawOneConjunction
    `BiranII.PhysicalGenericTerminalLocalPackBaseSurface.actual_terminal_pack_base_surface
    ``BiranII.PhysicalGenericTerminalLocalPackBaseSurfaceType.actual_terminal_raw_base_surface_type
    `hTY
    ``BiranII.PhysicalGenericTerminalLocalPackMarked.actual_terminal_pack_marked
end BiranII.PhysicalGenericTerminalLocalPackBaseSurface
