import BiranIIPhysicalGenericTerminalLocalPackGenericMarksType
import BiranIIPhysicalGenericTerminalLocalPackBase

/-! Recover the generic marked sections mη with the fixed base and centre data. -/
namespace BiranII.PhysicalGenericTerminalLocalPackGenericMarks
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNamedRawOneWitness
set_option autoImplicit false
run_cmd do
  emitRawOneWitness
    `BiranII.PhysicalGenericTerminalLocalPackGenericMarks.actual_terminal_pack_generic_marks
    ``BiranII.PhysicalGenericTerminalLocalPackGenericMarksType.actual_terminal_raw_generic_marks_type
    `mη
    ``BiranII.PhysicalGenericTerminalLocalPackBase.actual_terminal_pack_base
end BiranII.PhysicalGenericTerminalLocalPackGenericMarks
