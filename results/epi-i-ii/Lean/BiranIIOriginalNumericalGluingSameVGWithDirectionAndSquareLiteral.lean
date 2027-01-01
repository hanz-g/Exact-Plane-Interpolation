import BiranIIOriginalNumericalGluingSameVGWithDirectionAndSquare
import BiranIIOriginalNumericalGluingSameVGActualSquareLiteral
import BiranIIOriginalNumericalGluingVeryGeneralWithDirectionLiteral

namespace BiranII.OriginalNumericalGluingSameVGWithDirectionAndSquare.Literal
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open BiranII.OriginalNumericalGluingSameVGWithDirectionAndSquare
set_option autoImplicit false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
run_cmd do
  let (ls,t,p) ← liftTermElabM <| buildSameVGWithDirectionAndSquare
    ``BiranII.OriginalNumericalGluingVeryGeneralWithDirection.Literal.literal_actual_original_numerical_gluing_very_general_with_direction
    ``BiranII.OriginalNumericalGluingSameVGActualSquare.Literal.literal_square_for_fixed_cartiers
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalNumericalGluingSameVGWithDirectionAndSquare.Literal.literal_actual_original_numerical_gluing_very_general_with_direction_and_square
    levelParams := ls,type := t,value := p })

end BiranII.OriginalNumericalGluingSameVGWithDirectionAndSquare.Literal
