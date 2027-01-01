import BiranIIPhysicalGenericTerminalLocalPackInnerCenterType

/-! Exact original raw terminal suffix at position 2, immediately before the actual generic
ground map rη. The raw-suffix emitter selects the original eT source and eT for the preceding
two witnesses. Retain the actual map, marked roster and full continuation. -/
namespace BiranII.PhysicalGenericTerminalLocalPackGenericGroundType
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalLocalPackInnerCenterType
set_option autoImplicit false
run_cmd do
  emitOriginalRawSuffixType
    `BiranII.PhysicalGenericTerminalLocalPackGenericGroundType.actual_terminal_raw_generic_ground_type 2
end BiranII.PhysicalGenericTerminalLocalPackGenericGroundType
