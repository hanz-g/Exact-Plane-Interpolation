import BiranIIPhysicalGenericTerminalLocalPackInnerCenterType

/-! The entire exact original terminal proposition on its checked
stored Numeric telescope, before any of the five original generic
witnesses are packaged. This preserves actual field, all original
marks and the complete base/marked/outer/inner continuation.
Reuse the already actual original raw-suffix emitter at position 0.
No theorem proof or geometry is claimed here. -/
namespace BiranII.PhysicalGenericTerminalLocalPackFullType
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalLocalPackInnerCenterType
set_option autoImplicit false
run_cmd do
  emitOriginalRawSuffixType
    `BiranII.PhysicalGenericTerminalLocalPackFullType.actual_terminal_raw_full_pack_type 0
end BiranII.PhysicalGenericTerminalLocalPackFullType
