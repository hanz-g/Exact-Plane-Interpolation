import BiranIIPhysicalGenericTerminalLocalPackInnerCenterType

/-! Independent literal original ground and surface map equations,
starting at position 5, followed by the actually proved marked,
outer-centre and inner-centre continuation. Use the checked stored
Numeric telescope and original raw terminal schema without elaborating
the geometry again. This is a proposition, not its proof. -/
namespace BiranII.PhysicalGenericTerminalLocalPackBaseType
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalLocalPackInnerCenterType
set_option autoImplicit false
run_cmd do
  emitOriginalRawSuffixType
    `BiranII.PhysicalGenericTerminalLocalPackBaseType.actual_terminal_raw_base_type 5
end BiranII.PhysicalGenericTerminalLocalPackBaseType
