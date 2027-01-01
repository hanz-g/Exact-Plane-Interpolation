import BiranIIOriginalPhysicalSelectedFamilyFixedGeometricCorner
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Independent literal comparison. The full proposition is the separate
actual statement declaration obtained from the original literal source,
not the held theorem's type. Here the kernel checks the held proof
against that independently elaborated, fully unfolded proposition. -/
namespace AuditBiranIIOriginalPhysicalSelectedFamilyFixedGeometricCornerLiteral
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

run_cmd do
  let independent := ``AuditBiranIIOriginalPhysicalSelectedFamilyFixedGeometricCornerLiteral.literal_original_physical_selected_family_fixed_geometric_corner_statement
  let held := ``BiranII.OriginalPhysicalSelectedFamilyFixedGeometricCorner.actual_original_physical_selected_family_fixed_geometric_corner
  let .defnInfo d ← getConstInfo independent | throwError "Expected the independently elaborated full literal proposition"
  let c ← getConstInfo held
  unless c.levelParams.length == d.levelParams.length &&
      c.levelParams.all (fun n => d.levelParams.contains n) do
    throwError "Independent literal universe parameters differ from held original"
  let literalType ← liftTermElabM do
    forallTelescope d.type fun xs _ =>
      mkForallFVars xs (d.value.beta xs)
  let proof := mkConst held (c.levelParams.map Level.param)
  liftCoreM <| addDecl (.thmDecl {
    name := `AuditBiranIIOriginalPhysicalSelectedFamilyFixedGeometricCornerLiteral.literal_actual_original_physical_selected_family_fixed_geometric_corner
    levelParams := d.levelParams
    type := literalType
    value := proof })

end AuditBiranIIOriginalPhysicalSelectedFamilyFixedGeometricCornerLiteral
