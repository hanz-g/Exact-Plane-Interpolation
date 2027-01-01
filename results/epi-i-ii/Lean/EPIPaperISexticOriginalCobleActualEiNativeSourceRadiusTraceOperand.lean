import EPIPaperISexticOriginalCobleActualEiIntrinsicSingleContactFromSourceTrace
import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopPointwiseRawROperand
import Lean.Elab.Command

/-! Align the actual previously strict lower native radius trace with
    the original intrinsic single-contact source-trace premise.
    Direct variable A,Q and native read of the same radius on the
    actual chart; supplied actual first-open hR, not a constructed G.
    No normal, target, coefficient, source frame or pair proof. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command
open EPIPaperISexticProj.E0AlgebraicSpecialization
open Stage18ChosenRawNative Stage18NativeTopPointwise

run_cmd
  liftTermElabM do
    let native ← getConstInfo ``actual_original_Ei_intrinsic_single_contact_field_calibration_from_native_source_trace
    let lowName := ``original_coble_actual_GammaA_cofinal_radius_is_first_pullback
    let lower ← getConstInfo lowName
    let rInfo ← getConstInfo ``stage20_chosen_actual_native_r_operand
    let env ← getEnv
    let fcFields := Lean.getStructureFields env ``OriginalCobleActualEiWeightedFramedChart
    unless native.levelParams == lower.levelParams && native.levelParams == rInfo.levelParams &&
        checkFields env && fcFields[0]? == some `chart do
      throwError "actual native weighted framed chart/radius operand identity differs"
    let levels := native.levelParams.map Level.param
    forallBoundedTelescope rInfo.type (some 9) fun xs _ => do
      let names : Array Name := #[`i,`d,`t,`b,`r]
      unless xs.size == 9 do throwError "actual original prescribed chart scope differs"
      for j in [:names.size] do
        let q ← xs[j+4]!.fvarId!.getDecl
        unless q.userName == names[j]! do throwError "actual original r input {j+4} differs"
      let r := Expr.proj ``OriginalCobleActualEiCofinalBranchRefinement 0 xs[8]!
      let chart := Expr.proj ``OriginalCobleActualEiWeightedFramedChart 0 r
      let some lowerFields := peelRawPi 4 lower.type
        | throwError "actual lower native radius trace field inputs missing"
      forallBoundedTelescope (lowerFields.instantiateRev (xs.extract 0 4)) (some 4) fun ys _ => do
        let names : Array Name := #[`A,`Q,`u₂,`hRead]
        unless ys.size == 4 do throwError "actual native variable A/Q/read scope differs"
        for j in [:names.size] do
          let q ← ys[j]!.fvarId!.getDecl
          unless q.userName == names[j]! do throwError "actual lower native field operand {j} changed"
        let some (.forallE nT domT _ biT) := peelRawPi 10 lower.type
          | throwError "actual native old corrected open inclusion missing"
        let some (.forallE nR domR _ biR) := peelRawPi 11 lower.type
          | throwError "actual native original restricted radius proposition missing"
        unless nT == `hT && nR == `hr do
          throwError "actual lower radius theorem scope changed"
        let lowPre := xs.extract 0 4 ++ ys ++ #[xs[4]!,chart]
        let omitted := (List.range 9).toArray.map unusedOperand
        -- Native single source trace first-open and exact radius
        -- equality do not depend on m/Dg/F/k/beyond actual r/A,
        -- normal data, hu/q/source frame/principal inclusion.
        let nativePre := xs.extract 0 7 ++
          #[omitted[0]!,omitted[1]!,omitted[2]!,omitted[3]!,xs[7]!,r,
            omitted[4]!,omitted[5]!,ys[0]!,omitted[6]!,omitted[7]!,omitted[8]!]
        unless nativePre.size == 19 do throwError "actual native source trace prefix differs"
        let some (.forallE nH domH _ biH) := peelRawPi 19 native.type
          | throwError "actual native first-open premise domain missing"
        let some (.forallE nhr domHr _ _) := peelRawPi 20 native.type
          | throwError "actual native source radius trace premise missing"
        unless nH == `hR && nhr == `hr do throwError "actual native hR/hr input changed"
        let hRTy := domH.instantiateRev nativePre
        unless omitted.all (fun x => !hRTy.containsFVar x.fvarId!) do
          throwError "actual native hR depends on unrelated geometric operand"
        withLocalDecl `hT biT (domT.instantiateRev lowPre) fun hT => do
          withLocalDecl `hrOrig biR (domR.instantiateRev (lowPre.push hT)) fun hrOrig => do
            withLocalDecl `hR biH hRTy fun hR => do
              let target := domHr.instantiateRev (nativePre.push hR)
              unless omitted.all (fun x => !target.containsFVar x.fvarId!) do
                throwError "actual source radius trace depends on omitted unrelated operand"
              let lowArgs := lowPre ++ #[hT,hrOrig]
              let some _ := peelRawPi 12 lower.type
                | throwError "actual lower source radius equality result missing"
              let p := mkAppN (mkConst lowName levels) lowArgs
              let outer := xs ++ ys ++ #[hT,hrOrig,hR]
              let type ← closeNative false outer target
              let value ← closeNative true outer p
              unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
                throwError "actual native radius trace proof leaked unrelated operand"
              Lean.addDecl (.thmDecl {
                name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar.actual_original_Ei_native_source_radius_trace_of_independent_read,
                levelParams := native.levelParams, type := type, value := value
              })

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
