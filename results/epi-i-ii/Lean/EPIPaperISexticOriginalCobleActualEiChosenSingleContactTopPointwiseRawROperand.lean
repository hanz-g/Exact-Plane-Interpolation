import EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopPointwiseReadback
import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopWithDenominatorRawLiftMemOperand
import Lean.Elab.Command

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command Stage18ChosenRawNative Stage18NativeTopPointwise

/-! Optional actual input r alone. This is exactly the existing raw
    local-factor r, at the actual pointwise native r binder domain,
    with no G, frame, lifting, coefficient or top proof. -/
run_cmd
  liftTermElabM do
    let native ← getConstInfo ``original_coble_actual_Ei_canonical_prescribed_top_pointwise_readback
    let loc ← getConstInfo ``original_coble_actual_Ei_chosen_single_contact_top_raw_local_factor_operand
    unless native.levelParams == loc.levelParams && checkFields (← getEnv) do
      throwError "actual raw pointwise/local scope differs"
    forallTelescope loc.type fun xs _ => do
      unless xs.size == 12 do throwError "actual original local operand telescope changed"
      let names : Array Name := #[`G,`i,`d,`t,`b,`r,`hr,`hw]
      for j in [:names.size] do
        let d ← xs[j+4]!.fvarId!.getDecl
        unless d.userName == names[j]! do throwError "actual local operand {j+4} changed"
      let some (.forallE n dom _ _) := peelRawPi 13 native.type
        | throwError "actual native r domain absent"
      unless n == `r do throwError "actual pointwise r binder changed"
      let pre := suppliedPrefix xs
      let expected := dom.instantiateRev (pre.extract 0 13)
      let outer := xs.extract 0 4 ++ xs.extract 5 10
      let type ← closeNative false outer expected
      let value ← closeNative true outer xs[9]!
      unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
        throwError "actual r unexpectedly depends on nonlocal G/frame proof input"
      Lean.addDecl (.defnDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.stage20_chosen_actual_native_r_operand,
        levelParams := native.levelParams, type := type, value := value,
        hints := .abbrev, safety := .safe
      })

end EPIPaperISexticProj.E0AlgebraicSpecialization
