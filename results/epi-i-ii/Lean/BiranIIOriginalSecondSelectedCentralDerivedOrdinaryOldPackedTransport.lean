import BiranIIOriginalSecondSelectedCentralDerivedOldPackedTransport
import BiranIIOriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps
import Lean.Elab.Command
import Lean.Util.ReplaceExpr
import Lean.Util.FindExpr

namespace BiranII.OriginalSecondSelectedCentralDerivedOrdinaryOldPackedTransport
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
set_option autoImplicit false

/-! Reuse the actual original all-label proof expression verbatim, replacing only
its exact old fixed-marked result predicate and its verified per-label proof.
The original given lift roster vE/hvE, all old hyperplane/twisting maps, strict
surface weighted-line comparison and α are unchanged. No second choice of
physical lift or claim of uniqueness of arbitrary seam coefficient maps. -/
private def remapOriginalMarkedTransport (e : Expr) : Expr :=
  e.replace fun x =>
    match x with
    | .const n us =>
      if n == ``BiranII.OriginalSecondSelectedFixedMarkedLayerMaps.NativeFixedMarkedLayerConclusion then
        some (mkConst ``BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps.NativeFixedMarkedOrdinaryLayerConclusion us)
      else if n == ``BiranII.OriginalSecondSelectedFixedMarkedLayerMaps.actual_original_selected_fixed_marked_layer_maps then
        some (mkConst ``BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps.actual_original_selected_fixed_marked_ordinary_inner_layer_maps us)
      else none
    | _ => none

set_option maxRecDepth 4096 in
run_cmd do
  let .thmInfo old ← getConstInfo ``BiranII.OriginalSecondSelectedCentralDerivedOldPackedTransport.actual_original_second_selected_central_derived_old_packed_transport
    | throwError "Expected exact original verified all-label marked transport theorem"
  unless (old.type.find? fun x => x.isConstOf ``BiranII.OriginalSecondSelectedFixedMarkedLayerMaps.NativeFixedMarkedLayerConclusion).isSome do
    throwError "Expected exact native fixed-marked old result in original all-label raw theorem"
  unless (old.value.find? fun x => x.isConstOf ``BiranII.OriginalSecondSelectedFixedMarkedLayerMaps.actual_original_selected_fixed_marked_layer_maps).isSome do
    throwError "Expected exact original per-label marked native proof application"
  let ty := remapOriginalMarkedTransport old.type
  let p := remapOriginalMarkedTransport old.value
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
    !p.hasFVar && !p.hasLooseBVars && !p.hasMVar do
    throwError "Original marked all-label theorem not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralDerivedOrdinaryOldPackedTransport.actual_original_second_selected_central_derived_ordinary_old_packed_transport
    levelParams := old.levelParams, type := ty, value := p })

end BiranII.OriginalSecondSelectedCentralDerivedOrdinaryOldPackedTransport
