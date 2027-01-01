import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopPointwiseRawROperand
import Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command Stage18ChosenRawNative Stage18NativeTopPointwise

/-! Actual native source-frame proof only, on the very
    same previously checked typed r operand. No G, coefficient,
    local factors or top equation. The exact other proof inputs
    are excluded by checking their placeholder variables are absent. -/
run_cmd
  liftTermElabM do
    let native ← getConstInfo ``original_coble_actual_Ei_canonical_prescribed_top_pointwise_readback
    let rInfo ← getConstInfo ``stage20_chosen_actual_native_r_operand
    unless native.levelParams == rInfo.levelParams do throwError "actual native pointwise/r universe differs"
    let levels := native.levelParams.map Level.param
    forallTelescope rInfo.type fun xs _ => do
      let names : Array Name := #[`i,`d,`t,`b,`r]
      unless xs.size == 9 do throwError "actual typed r minimal scope differs"
      for j in [:names.size] do
        let d ← xs[j+4]!.fvarId!.getDecl
        unless d.userName == names[j]! do throwError "actual typed r domain {j+4} differs"
      let pre := xs.extract 0 8
      let rawR := xs[8]!
      let typedR := mkAppN (mkConst ``stage20_chosen_actual_native_r_operand levels) xs
      let o0 := unusedOperand 0
      let o1 := unusedOperand 1
      let o2 := unusedOperand 2
      let o3 := unusedOperand 3
      let omitted := #[o0,o1,o2,o3]
      let some (.forallE nHU domHU _ biHU) := peelRawPi 10 native.type
        | throwError "actual native source regularity domain absent"
      unless nHU == `hu do throwError "actual native hu binder changed"
      let huTy := domHU.instantiateRev (pre ++ #[o0,o1])
      unless omitted.all (fun x => !huTy.containsFVar x.fvarId!) do
        throwError "actual source regularity unexpectedly depends on other geometry"
      withLocalDecl `hu biHU huTy fun hu => do
        let some (.forallE nA domA _ biA) := peelRawPi 14 native.type
          | throwError "actual source frame domain absent"
        unless nA == `ha do throwError "actual native source frame binder changed"
        let orig := domA.instantiateRev (pre ++ #[o0,o1,hu,o2,o3,rawR])
        let target := domA.instantiateRev (pre ++ #[o0,o1,hu,o2,o3,typedR])
        unless omitted.all (fun x => !orig.containsFVar x.fvarId! && !target.containsFVar x.fvarId!) do
          throwError "actual source frame depends on an omitted target/etale operand"
        withLocalDecl `ha biA orig fun ha => do
          let type ← closeNative false (xs ++ #[hu,ha]) target
          let value ← closeNative true (xs ++ #[hu,ha]) ha
          unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
            throwError "typed r source frame proof leaked unrelated input"
          Lean.addDecl (.thmDecl {
            name := `EPIPaperISexticProj.E0AlgebraicSpecialization.stage20_chosen_actual_native_source_frame_operand,
            levelParams := native.levelParams, type := type, value := value
          })

end EPIPaperISexticProj.E0AlgebraicSpecialization
