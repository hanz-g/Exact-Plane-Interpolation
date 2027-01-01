import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopPointwiseRawROperand
import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopPointwiseRawCoeffOperand
import Lean.Elab.Command

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command Stage18ChosenRawNative Stage18NativeTopPointwise

/-! Exact actual Dg.lift_mem proof on the SAME previously checked
    typed native r and coefficient c. No G, source/target frame,
    local factors, or entire chosen top; only the native lift premise. -/
run_cmd
  liftTermElabM do
    let native ← getConstInfo ``original_coble_actual_Ei_canonical_prescribed_top_pointwise_readback
    let rInfo ← getConstInfo ``stage20_chosen_actual_native_r_operand
    let cInfo ← getConstInfo ``stage20_chosen_actual_native_coeff_operand
    let hcInfo ← getConstInfo ``stage18_chosen_native_supplier_lift_mem_operand
    unless #[rInfo,cInfo,hcInfo].all (fun d => d.levelParams == native.levelParams) do
      throwError "actual typed native r/c/lift universe differs"
    let levels := native.levelParams.map Level.param
    forallBoundedTelescope cInfo.type (some 11) fun xs _ => do
      let names : Array Name := #[`i,`d,`t,`b,`r,`m,`Dg]
      unless xs.size == 11 do throwError "actual typed c minimum scope differs"
      for j in [:names.size] do
        let d ← xs[j+4]!.fvarId!.getDecl
        unless d.userName == names[j]! do throwError "actual typed coefficient operand {j+4} differs"
      let typedR := mkAppN (mkConst ``stage20_chosen_actual_native_r_operand levels)
        (xs.extract 0 9)
      let typedC := mkAppN (mkConst ``stage20_chosen_actual_native_coeff_operand levels) xs
      let some (.forallE nC domC _ _) := peelRawPi 18 native.type
        | throwError "actual native lift premise domain absent"
      unless nC == `hc do throwError "actual native lift_mem binder changed"
      let omitted := (List.range 7).toArray.map unusedOperand
      let args := xs.extract 0 8 ++
        #[omitted[0]!,omitted[1]!,omitted[2]!,omitted[3]!,omitted[4]!,
          typedR,omitted[5]!,omitted[6]!,xs[9]!,typedC]
      let target := domC.instantiateRev args
      unless omitted.all (fun x => !target.containsFVar x.fvarId!) do
        throwError "actual pointwise lift proof unexpectedly depends on omitted frame/etale inputs"
      let proof := mkAppN (mkConst ``stage18_chosen_native_supplier_lift_mem_operand levels) xs
      let type ← closeNative false xs target
      let value ← closeNative true xs proof
      unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
        throwError "typed r/c lift proof leaked unrelated input"
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.stage20_chosen_actual_native_typed_lift_mem_operand,
        levelParams := native.levelParams, type := type, value := value
      })

end EPIPaperISexticProj.E0AlgebraicSpecialization
