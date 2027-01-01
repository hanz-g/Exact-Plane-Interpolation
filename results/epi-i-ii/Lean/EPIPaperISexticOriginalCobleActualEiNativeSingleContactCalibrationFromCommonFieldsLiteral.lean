import EPIPaperISexticOriginalCobleActualEiNativeSingleContactCalibrationFromCommonFields
import EPIPaperISexticOriginalCobleActualEiNativeSingleContactCalibrationFromPackLiteral
import EPIPaperISexticOriginalCobleActualEiNativeSourceRadiusTraceOperandLiteral
import EPIPaperISexticOriginalCobleActualEiNativeOriginalPointwiseScalarLiteral
import EPIPaperISexticOriginalCobleActualEiNativeLocalFactorFromCommonFieldsLiteral
import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalOperandsLiteral
import Lean.Elab.Command

/-! One true prescribed contact calibration using the same eleven
    original common native fields. Actual target-normal pack and
    native source radius trace supplied by their strict providers,
    after raw application of the exact source-frame input. No
    abstract pack, source radius equality or normal frame assumption.
    This is the other single branch equation, not a pair theorem. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command
open EPIPaperISexticProj.E0AlgebraicSpecialization
open Stage18ChosenRawNative Stage18NativeTopPointwise

run_cmd
  liftTermElabM do
    let top ← getConstInfo ``literal_original_coble_actual_Ei_native_original_pointwise_scalar_of_chosen_chart
    let loc ← getConstInfo ``literal_original_coble_actual_Ei_native_local_factors_from_common_fields
    let cal ← getConstInfo ``literal_actual_original_Ei_native_single_contact_hCal_from_normal_pack_and_source_trace
    let pack ← getConstInfo ``actual_original_Ei_intrinsic_contact_target_normal_pack
    let radius ← getConstInfo ``literal_actual_original_Ei_native_source_radius_trace_of_independent_read
    let first ← getConstInfo ``original_coble_actual_Ei_physical_normal_first_open
    let env ← getEnv
    unless #[loc,cal,pack,radius,first].all (fun d => d.levelParams == top.levelParams) &&
        checkFields env && Lean.getStructureFields env ``OriginalCobleActualEulerPhysicalCommonData ==
          Stage20NativeLocalCommonFields.fields &&
        (Lean.getStructureFields env ``OriginalCobleDVRActualGammaAFiniteEulerOrderedData)[1]? == some `s do
      throwError "actual native common geometry scope differs"
    let levels := top.levelParams.map Level.param
    forallBoundedTelescope loc.type (some 22) fun xs _ => do
      let names : Array Name := #[`i,`d,`t,`b,`r,`hr,`hw]
      unless xs.size == 22 do throwError "actual common-field/local contact input count differs"
      for j in [:11] do
        let q ← xs[j+4]!.fvarId!.getDecl
        unless q.userName == Stage20NativeLocalCommonFields.fields[j]! do
          throwError "actual common field {j} differs"
      for j in [:names.size] do
        let q ← xs[j+15]!.fvarId!.getDecl
        unless q.userName == names[j]! do throwError "actual contact field {j} differs"
      let params := xs.extract 0 4
      let g := mkAppN (mkConst ``OriginalCobleActualEulerPhysicalCommonData.mk levels) (xs.extract 0 15)
      let i := xs[15]!
      let d := xs[16]!
      let t := xs[17]!
      let b := xs[18]!
      let r := xs[19]!
      let rc := Expr.proj ``OriginalCobleActualEiCofinalBranchRefinement 0 r
      let hT := Expr.proj ``OriginalCobleActualEiCofinalBranchRefinement 1 r
      let chart := Expr.proj ``OriginalCobleActualEiWeightedFramedChart 0 rc
      let pre := params ++ xs.extract 15 20
      let some mTail := peelRawPi 9 cal.type
        | throwError "actual original calibration m/Dg/F inputs absent"
      forallBoundedTelescope (mTail.instantiateRev pre) (some 3) fun mdF _ => do
        let ns : Array Name := #[`m,`Dg,`F]
        unless mdF.size == 3 do throwError "actual m/Dg/F count differs"
        for j in [:3] do
          let q ← mdF[j]!.fvarId!.getDecl
          unless q.userName == ns[j]! do throwError "actual m/Dg/F label {j} differs"
        let Dg := mdF[1]!
        let F := mdF[2]!
        let e := Expr.proj ``OriginalCobleEiPhysicalPairGlobalData 0 Dg
        let packPre := params ++ #[g,i,F,d,t,e,b,r]
        let topPre := pre ++ mdF.extract 0 2 ++ #[xs[6]!,xs[7]!,xs[8]!,xs[4]!,xs[5]!]
        let some (.forallE nOld domOld _ biOld) := peelRawPi 12 pack.type
          | throwError "actual normal pack old containment input missing"
        let some (.forallE nA domA _ biA) := peelRawPi 16 top.type
          | throwError "actual source frame premise missing"
        let some (.forallE nB domB _ biB) := peelRawPi 17 top.type
          | throwError "actual target frame premise missing"
        let some (.forallE nV domV _ biV) := peelRawPi 12 cal.type
          | throwError "actual source/normal field inclusion missing"
        let some (.forallE nK domK _ biK) := peelRawPi 14 cal.type
          | throwError "actual individual coefficient k missing"
        let some result := peelRawPi 22 cal.type
          | throwError "actual native common scalar Eq result missing"
        unless nOld == `hOld && nA == `ha && nB == `hb && nV == `hV && nK == `k do
          throwError "actual prescribed old/native frame/field/index labels changed"
        withLocalDecl `hOld biOld
          (Stage20NativeLocalCommonFields.reduceProjections env g (xs.extract 4 15) (domOld.instantiateRev packPre)) fun hOld => do
          let haTy := domA.instantiateRev topPre
          withLocalDecl `ha biA haTy fun ha => do
            withLocalDecl `hb biB (domB.instantiateRev (topPre.push ha)) fun hb => do
              let calPre := pre ++ mdF
              withLocalDecl `hV biV (domV.instantiateRev calPre) fun hV => do
                let packArgs := packPre ++ #[hOld,xs[20]!,xs[21]!,hb,hV]
                unless packArgs.size == 17 do throwError "actual normal pack original geometry arguments differ"
                let normalPack := mkAppN (mkConst pack.name levels) packArgs
                let kPre := calPre ++ #[hV,normalPack]
                withLocalDecl `k biK (domK.instantiateRev kPre) fun k => do
                  -- Recover the actual source restriction from its
                  -- native ha equality, rather than reconstructing the
                  -- huge chart and cast. This is literally the same
                  -- principal-open inclusion used in the source frame.
                  let haBody := zetaOnlyTop 12 haTy
                  unless haBody.getAppFn.isConstOf ``Eq && haBody.getAppArgs.size == 3 do
                    throwError "actual source frame is not original Eq"
                  let nativeFrame := haBody.getAppArgs[2]!
                  unless nativeFrame.getAppFn.isConstOf ``EPI.ActualNativeLaurentChartReadback.nativeDirectSubopenFrame &&
                      nativeFrame.getAppArgs.size == 6 do
                    throwError "actual native direct source-frame expression differs"
                  let hS := nativeFrame.getAppArgs[3]!
                  let rawFrame := nativeFrame.getAppArgs[5]!
                  unless rawFrame.getAppFn.isConstOf ``originalCobleActualSecondRawPhysicalSourceFrame &&
                      rawFrame.getAppArgs.size == 8 do
                    throwError "actual original raw source frame arguments differ"
                  let A := rawFrame.getAppArgs[4]!
                  let q := rawFrame.getAppArgs[6]!
                  unless rawFrame.getAppArgs[5]! == xs[8]! && rawFrame.getAppArgs[7]! == t do
                    throwError "actual raw source radius regularity / exponent differs"
                  let Q := mkAppN (mkConst ``originalCobleDVRActualEulerChosenFiniteOrdered levels) params
                  let gReadDecl ← xs[14]!.fvarId!.getDecl
                  forallBoundedTelescope gReadDecl.type (some 1) fun rs rr => do
                    unless rs.size == 1 && rr.getAppFn.isConstOf ``And do
                      throwError "actual common native radius/old read condition differs"
                    let readValue := mkAppN xs[14]! rs
                    let rp := rr.getAppArgs
                    unless rp.size == 2 do throwError "actual native read pair is not And"
                    let hRead ← closeNative true rs (mkApp3 (mkConst ``And.left) rp[0]! rp[1]! readValue)
                    let hR := mkAppN (mkConst first.name levels) (params ++ #[i,chart,hT])
                    let hr := mkAppN (mkConst radius.name levels)
                      (pre ++ #[A,Q,xs[9]!,hRead,hT,xs[20]!,hR])
                    let args := kPre ++ #[k,A,xs[8]!,q,hS,hR,hr,ha]
                    unless args.size == 22 do throwError "actual single-contact calibrated source arguments differ"
                    let target := result.instantiateRev args
                    unless target.getAppFn.isConstOf ``Eq && target.getAppArgs.size == 3 do
                      throwError "actual common c0 endpoint is not an Eq"
                    -- The two calibration theorems use the same ring carrier.
                    -- The carrier need not be syntactically K.
                    -- Check that the field and its instance agree,
                    -- and preserve the original expression.
                    let calField := target.getAppArgs[0]!
                    let cf := calField.getAppArgs
                    unless calField.getAppFn.isConstOf ``CommRingCat.carrier && cf.size == 1 do
                      throwError "actual common c0 field is not the native CommRingCat carrier"
                    let ringObj := cf[0]!
                    let ca := ringObj.getAppArgs
                    unless ringObj.getAppFn.isConstOf ``CommRingCat.of &&
                        ca.size == 2 && ca[0]! == xs[0]! do
                      throwError "actual common c0 carrier is not CommRingCat.of the SAME K"
                    let ri := ca[1]!.getAppArgs
                    unless ca[1]!.getAppFn.isConstOf ``Field.toCommRing && ri.size == 2 &&
                        ri[0]! == xs[0]! && ri[1]! == xs[1]! do
                      throwError "actual common c0 carrier does not use the SAME Field K"
                    let outer := xs ++ mdF ++ #[hOld,ha,hb,hV,k]
                    let type ← closeNative false outer target
                    let value ← closeNative true outer (mkAppN (mkConst cal.name levels) args)
                    unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
                      throwError "actual native one-contact calibrated proof leaked one unrelated input"
                    Lean.addDecl (.thmDecl {
                      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar.literal_actual_original_Ei_native_single_contact_hCal_from_common_fields,
                      levelParams := top.levelParams, type := type, value := value
                    })

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
