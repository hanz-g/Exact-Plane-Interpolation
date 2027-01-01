import BiranIIOriginalSameLPrintedCoordinateProvenance
import BiranIIOriginalSameLExplicitCentralBranchMarkedDirectionLiteral

namespace BiranII.OriginalSameLPrintedCoordinateProvenance.Literal
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open BiranII.OriginalSameLPrintedCoordinateProvenance
set_option autoImplicit false

set_option maxRecDepth 4096 in
run_cmd do
  let (ls,t,p) ← liftTermElabM <| explicitPrintedCoordinateType
    ``BiranII.OriginalSameLExplicitCentralBranch.Literal.literal_actual_original_same_l_explicit_central_branch_with_direction
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSameLPrintedCoordinateProvenance.Literal.literal_actual_original_same_l_printed_coordinate_provenance
    levelParams := ls, type := t, value := p })

end BiranII.OriginalSameLPrintedCoordinateProvenance.Literal
