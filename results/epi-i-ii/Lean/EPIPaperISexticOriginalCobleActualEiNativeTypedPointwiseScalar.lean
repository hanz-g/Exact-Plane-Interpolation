import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopPointwiseRawSourceFrameOperand
import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopPointwiseRawTargetFrameOperand
import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopPointwiseRawTypedLiftOperand
import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopPointwiseRawLocalFactorOperand
import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopPointwiseRawContactInclusionOperand
import Lean.Elab.Command

/-! Original physical native individual field coefficient, using
    seven previously independently checked actual operand types.
    Only direct variable native fields, original chosen chart and
    actual Dg, original true native frame/local/contact conditions,
    and one index. No fixed G record (or entire existential all-k).
    The displayed native scalar uses the typed same r, same
    coefficient and same inclusion proof; their relation to the
    original readback is definitional, not a changed marking. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command Stage18ChosenRawNative Stage18NativeTopPointwise

run_cmd
  liftTermElabM do
    let parent := ``original_coble_actual_Ei_canonical_prescribed_top_pointwise_readback
    let native ← getConstInfo parent
    let rInfo ← getConstInfo ``stage20_chosen_actual_native_r_operand
    let cInfo ← getConstInfo ``stage20_chosen_actual_native_coeff_operand
    let haInfo ← getConstInfo ``stage20_chosen_actual_native_source_frame_operand
    let hbInfo ← getConstInfo ``stage20_chosen_actual_native_target_frame_operand
    let hcInfo ← getConstInfo ``stage20_chosen_actual_native_typed_lift_mem_operand
    let locInfo ← getConstInfo ``stage20_chosen_actual_native_local_factor_typed_operand
    let hvInfo ← getConstInfo ``stage20_chosen_actual_native_contact_inclusion_typed_operand
    unless #[rInfo,cInfo,haInfo,hbInfo,hcInfo,locInfo,hvInfo].all
        (fun d => d.levelParams == native.levelParams) do
      throwError "actual independently checked typed native operands' universe changed"
    let levels := native.levelParams.map Level.param
    -- The actual c operand already has the minimal original
    -- K/i/d/t/b/r/m/Dg telescope. Do not open its function-valued
    -- result or use the previous complete fixed-G schema.
    forallBoundedTelescope cInfo.type (some 11) fun xs _ => do
      let names : Array Name := #[`i,`d,`t,`b,`r,`m,`Dg]
      unless xs.size == 11 do throwError "actual original c operand scope differs"
      for j in [:names.size] do
        let d ← xs[j+4]!.fvarId!.getDecl
        unless d.userName == names[j]! do throwError "actual original c input {j+4} differs"
      let pre := xs.extract 0 8
      let rs := xs.extract 0 9
      let rawR := xs[8]!
      let m := xs[9]!
      let typedR := mkAppN (mkConst rInfo.name levels) rs
      let typedC := mkAppN (mkConst cInfo.name levels) xs
      let typedHc := mkAppN (mkConst hcInfo.name levels) xs
      -- Direct independent variable x,hx,hu,e,he from the exact
      -- actual native pointwise type, never opaque G projections.
      let some nativeFields := peelRawPi 8 native.type
        | throwError "actual native variable fields missing"
      forallBoundedTelescope (nativeFields.instantiateRev pre) (some 5) fun ys _ => do
        let fnames : Array Name := #[`x,`hx,`hu,`e,`he]
        unless ys.size == 5 do throwError "actual native five field inputs changed"
        for j in [:fnames.size] do
          let d ← ys[j]!.fvarId!.getDecl
          unless d.userName == fnames[j]! do throwError "actual native field {j} differs"
        let np := pre ++ ys
        let some (.forallE nA domA _ biA) := peelRawPi 14 native.type
          | throwError "actual original source frame proposition missing"
        let some (.forallE nB domB _ biB) := peelRawPi 15 native.type
          | throwError "actual original target frame proposition missing"
        unless nA == `ha && nB == `hb do throwError "actual native frame binder changed"
        withLocalDecl `ha biA (domA.instantiateRev (np.push rawR)) fun ha => do
          withLocalDecl `hb biB (domB.instantiateRev (np ++ #[rawR,ha])) fun hb => do
            let typedHa := mkAppN (mkConst haInfo.name levels) (rs ++ #[ys[2]!,ha])
            let typedHb := mkAppN (mkConst hbInfo.name levels) (rs ++ #[ys[0]!,ys[1]!,hb])
            let oc := unusedOperand 0
            let ohc := unusedOperand 1
            let rawPre := np ++ #[rawR,ha,hb,m,oc,ohc]
            let some (.forallE nL domL _ biL) := peelRawPi 19 native.type
              | throwError "actual native local-factor proposition missing"
            let some (.forallE nV domV _ biV) := peelRawPi 20 native.type
              | throwError "actual native contact-inclusion proposition missing"
            let some (.forallE nK domK _ biK) := peelRawPi 21 native.type
              | throwError "actual individual coefficient index missing"
            unless nL == `hLoc && nV == `hV && nK == `k do
              throwError "actual native local-factor/contact/k binders changed"
            let locTy := domL.instantiateRev rawPre
            unless !locTy.containsFVar oc.fvarId! && !locTy.containsFVar ohc.fvarId! do
              throwError "actual original local factor unexpectedly depends on coefficient or lift proof"
            withLocalDecl `hLoc biL locTy fun hLoc => do
              let vTy := domV.instantiateRev (rawPre.push hLoc)
              unless !vTy.containsFVar oc.fvarId! && !vTy.containsFVar ohc.fvarId! do
                throwError "actual original contact inclusion unexpectedly depends on coefficient/lift"
              withLocalDecl `hV biV vTy fun hV => do
                let kTy := domK.instantiateRev (rawPre ++ #[hLoc,hV])
                unless !kTy.containsFVar oc.fvarId! && !kTy.containsFVar ohc.fvarId! &&
                    kTy.getAppFn.isConstOf ``Fin && kTy.getAppArgs.size == 1 do
                  throwError "actual original individual coefficient index changed"
                withLocalDecl `k biK kTy fun k => do
                  let typedLoc := mkAppN (mkConst locInfo.name levels) (rs.push hLoc)
                  let typedHV := mkAppN (mkConst hvInfo.name levels) (rs.push hV)
                  -- Every dependent proof now comes from its separately
                  -- Exact typed-r/c domain. All data operands
                  -- are the SAME actual r and Dg.coeff r.r.
                  let args := np ++ #[typedR,typedHa,typedHb,m,typedC,typedHc,typedLoc,typedHV,k]
                  unless args.size == 22 do throwError "actual complete single coefficient input scope changed"
                  let some eq := peelRawPi 22 native.type
                    | throwError "actual individual field scalar result absent"
                  let target := eq.instantiateRev args
                  unless target.getAppFn.isConstOf ``Eq && target.getAppArgs.size == 3 do
                    throwError "actual single coefficient result not scalar equality"
                  let outer := xs ++ ys ++ #[ha,hb,hLoc,hV,k]
                  let ty ← closeNative false outer target
                  let pf ← closeNative true outer (mkAppN (mkConst parent levels) args)
                  unless !ty.hasFVar && !pf.hasFVar && !ty.hasLooseBVars && !pf.hasLooseBVars do
                    throwError "actual variable typed scalar proof has leaked one input"
                  Lean.addDecl (.thmDecl {
                    name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_coble_actual_Ei_native_typed_pointwise_scalar_of_chosen_chart,
                    levelParams := native.levelParams, type := ty, value := pf
                  })

end EPIPaperISexticProj.E0AlgebraicSpecialization
