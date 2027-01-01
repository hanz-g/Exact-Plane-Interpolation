import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopPointwiseRawROperand
import Lean.Elab.Command

/-! Exact original actual local factor proposition on
    the SAME previously kernel-checked typed native r. This isolates
    just the dependent Prop transport; no G/frames/coefficients or
    full pointwise theorem application. Final geometric witness still
    supplied by the already strict actual native local-factor proof. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command Stage18ChosenRawNative Stage18NativeTopPointwise

run_cmd
  liftTermElabM do
    let native ← getConstInfo ``original_coble_actual_Ei_canonical_prescribed_top_pointwise_readback
    let rInfo ← getConstInfo ``stage20_chosen_actual_native_r_operand
    unless native.levelParams == rInfo.levelParams do throwError "actual native pointwise/r universe differs"
    let levels := native.levelParams.map Level.param
    forallBoundedTelescope rInfo.type (some 9) fun xs _ => do
      let names : Array Name := #[`i,`d,`t,`b,`r]
      unless xs.size == 9 do throwError "actual typed original r scope differs"
      for j in [:names.size] do
        let d ← xs[j+4]!.fvarId!.getDecl
        unless d.userName == names[j]! do throwError "actual original r domain {j+4} differs"
      let rawR := xs[8]!
      let typedR := mkAppN (mkConst ``stage20_chosen_actual_native_r_operand levels) xs
      let some (.forallE nm dom _ bi) := peelRawPi 19 native.type
        | throwError "actual native hLoc domain absent"
      unless nm == `hLoc do throwError "actual native hLoc binder changed"
      let omitted := (List.range 10).toArray.map unusedOperand
      let pre := xs.extract 0 8 ++ omitted.extract 0 5
      let tail := #[omitted[5]!,omitted[6]!,omitted[7]!,omitted[8]!,omitted[9]!]
      let orig := dom.instantiateRev (pre ++ #[rawR] ++ tail)
      let target := dom.instantiateRev (pre ++ #[typedR] ++ tail)
      unless omitted.all (fun x => !orig.containsFVar x.fvarId! && !target.containsFVar x.fvarId!) do
        throwError "actual hLoc depends on omitted unrelated native operands"
      withLocalDecl `hLoc bi orig fun h => do
        let type ← closeNative false (xs.push h) target
        let value ← closeNative true (xs.push h) h
        unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
          throwError "actual typed hLoc proof leaked unrelated input"
        Lean.addDecl (.thmDecl {
          name := `EPIPaperISexticProj.E0AlgebraicSpecialization.stage20_chosen_actual_native_local_factor_typed_operand,
          levelParams := native.levelParams, type := type, value := value
        })

end EPIPaperISexticProj.E0AlgebraicSpecialization
