import BiranIIPhysicalGenericTerminalLocalPackInnerCenterType

/-! Independent literal original marked suffix, starting at the original
marked-section field (position 7), then chart readback and disjointness,
followed by the already actual outer and inner-centre groups. Reuse the
checked raw-suffix emitter without re-elaborating the original geometry.
This is a proposition, not its proof. -/
namespace BiranII.PhysicalGenericTerminalLocalPackMarkedType
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalLocalPackInnerCenterType
set_option autoImplicit false
run_cmd do
  emitOriginalRawSuffixType
    `BiranII.PhysicalGenericTerminalLocalPackMarkedType.actual_terminal_raw_marked_type 7
end BiranII.PhysicalGenericTerminalLocalPackMarkedType
