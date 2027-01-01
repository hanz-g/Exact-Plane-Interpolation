import BiranIIOriginalSecondSelectedCentralFixedCornerTransportStatement
import BiranIIOriginalSecondSelectedCentralFixedCornerTransportGivenC5b
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Combine the vertical-cut comparison with the local equality on the same family. -/
namespace BiranII.OriginalSecondSelectedCentralFixedCornerTransport
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

run_cmd do
  let schema := ``BiranII.OriginalSecondSelectedCentralFixedCornerTransport.actual_original_second_selected_central_fixed_corner_transport_statement
  let c5bName := ``BiranII.OriginalSecondSelectedCentralFixedOuterDerivedCorner.actual_original_second_selected_central_fixed_outer_derived_corner
  let localName := ``BiranII.OriginalSecondSelectedCentralFixedCornerTransportGivenC5b.actual_original_second_selected_central_fixed_corner_transport_from_c5b
  let .defnInfo d ← getConstInfo schema | throwError "Expected checked actual central transport proposition"
  let c ← getConstInfo c5bName
  let h ← getConstInfo localName
  unless c.levelParams.length == d.levelParams.length &&
      c.levelParams.all (fun n => d.levelParams.contains n) &&
      h.levelParams.length == d.levelParams.length &&
      h.levelParams.all (fun n => d.levelParams.contains n) do
    throwError "Actual theorem universe parameters differ from exact central schema"
  let (actualType, proof) ← liftTermElabM do
    let cOuter ← forallTelescope c.type fun xs _ => pure xs.size
    let hOuter ← forallTelescope h.type fun xs _ => pure xs.size
    forallTelescope d.type fun xs _ => do
      unless xs.size == cOuter + 2 && hOuter == xs.size do
        throwError "Actual central outer parameter telescope does not match C5b plus P0 and HOld"
      let raw := d.value.beta xs
      let actualType ← mkForallFVars xs raw
      let proof ← forallTelescopeReducing raw fun ys _ => do
        unless ys.size == 24 do
          throwError "Actual central selected input telescope expected 24 universal binders"
        let c5b := mkAppN (mkConst c5bName (c.levelParams.map Level.param))
          (xs.extract 0 cOuter ++ ys.extract 0 20)
        let pLocal := mkAppN (mkConst localName (h.levelParams.map Level.param))
          (xs ++ ys ++ #[c5b])
        mkLambdaFVars ys pLocal
      let proof ← mkLambdaFVars xs proof
      pure (actualType, proof)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedCornerTransport.actual_original_second_selected_central_fixed_corner_transport
    levelParams := d.levelParams
    type := actualType
    value := proof })

end BiranII.OriginalSecondSelectedCentralFixedCornerTransport
