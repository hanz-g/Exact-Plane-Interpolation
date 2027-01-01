import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopPointwiseRawROperand
import Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command Stage18ChosenRawNative Stage18NativeTopPointwise

/-! Actual native target-frame proof only, on the very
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
      let some (.forallE nX domX _ biX) := peelRawPi 8 native.type
        | throwError "actual native target point domain absent"
      let some (.forallE nHX domHX _ biHX) := peelRawPi 9 native.type
        | throwError "actual native target membership domain absent"
      unless nX == `x && nHX == `hx do throwError "actual native x/hx binders changed"
      withLocalDecl `x biX (domX.instantiateRev pre) fun x => do
        withLocalDecl `hx biHX (domHX.instantiateRev (pre.push x)) fun hx => do
          let some (.forallE nB domB _ biB) := peelRawPi 15 native.type
            | throwError "actual target frame domain absent"
          unless nB == `hb do throwError "actual native target frame binder changed"
          let orig := domB.instantiateRev (pre ++ #[x,hx,o0,o1,o2,rawR,o3])
          let target := domB.instantiateRev (pre ++ #[x,hx,o0,o1,o2,typedR,o3])
          unless omitted.all (fun x => !orig.containsFVar x.fvarId! && !target.containsFVar x.fvarId!) do
            throwError "actual target frame depends on an omitted source/etale operand"
          withLocalDecl `hb biB orig fun hb => do
            let type ← closeNative false (xs ++ #[x,hx,hb]) target
            let value ← closeNative true (xs ++ #[x,hx,hb]) hb
            unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
              throwError "typed r target frame proof leaked unrelated input"
            Lean.addDecl (.thmDecl {
              name := `EPIPaperISexticProj.E0AlgebraicSpecialization.stage20_chosen_actual_native_target_frame_operand,
              levelParams := native.levelParams, type := type, value := value
            })

end EPIPaperISexticProj.E0AlgebraicSpecialization
