import BiranIIOriginalSameLExplicitCentralBranch
import BiranIIOriginalQuadraticActualNumericFamilyLiteral

namespace BiranII.OriginalSameLExplicitCentralBranch.Literal
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open BiranII.OriginalSameLExplicitCentralBranch
set_option autoImplicit false

set_option maxRecDepth 4096 in
run_cmd do
  let (ls,t,p) ← liftTermElabM <| exposedBranchType
    ``BiranII.OriginalQuadraticActualNumericFamily.Literal.literal_actual_original_quadratic_numeric_family
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSameLExplicitCentralBranch.Literal.literal_actual_original_same_l_explicit_central_branch
    levelParams := ls, type := t, value := p })

end BiranII.OriginalSameLExplicitCentralBranch.Literal
