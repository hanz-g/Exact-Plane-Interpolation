import EPIPaperISexticOriginalCobleActualEiNativePointwisePhysicalConjunctionFromCommonFields
import EPIPaperISexticOriginalCobleActualEiIntrinsicPairCalibrationFromNativeTracesLiteral
import Lean.Elab.Command

/-! Actual paired coefficient calibration of Paper I §13.3. The true
    one-contact conjunction supplies the original top and calibrated
    scalar on each of the TWO native contacts. Reorder only the old
    branch-independent m,Dg,F,k. Each varying chart and its actual
    proof is a Bool-indexed family of the original exact domains.
    The conclusion is the exact already checked old pair conclusion,
    with the canonical polynomial cell read from the original top
    expression. No extra hTop, hCal, local-factor or normal-frame
    assumptions, no rebuilding G or old global geometry here. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open Lean Lean.Meta Lean.Elab.Command
open EPIPaperISexticProj.E0AlgebraicSpecialization
open Stage18ChosenRawNative Stage18NativeTopPointwise
set_option autoImplicit false
set_option maxRecDepth 4096

run_cmd
  liftTermElabM do
    let held ← getConstInfo ``actual_original_Ei_native_pointwise_physical_conjunction_from_common_fields
    let oldPair ← getConstInfo ``literal_actual_original_Ei_intrinsic_pair_calibration_from_native_traces_and_top
    unless held.levelParams == oldPair.levelParams && checkFields (← getEnv) do
      throwError "actual one-contact and old paired geometrical scopes differ"
    let levels := held.levelParams.map Level.param
    let omitted := (List.range 30).toArray.map unusedOperand
    forallBoundedTelescope held.type (some 18) fun common _ => do
      unless common.size == 18 do throwError "actual common eleven-field prefix differs"
      let commonNames := Stage20NativeLocalCommonFields.fields ++ #[`i,`d,`t]
      for j in [:commonNames.size] do
        let q ← common[j+4]!.fvarId!.getDecl
        unless q.userName == commonNames[j]! do
          throwError "actual common input {j+4} differs"
      -- The only shared values after the branch binders are m,Dg,F,k.
      -- Every omitted native branch variable is checked absent from
      -- these four exact raw domains before reordering.
      let some (.forallE nM domM _ biM) := peelRawPi 22 held.type
        | throwError "actual common m input absent"
      let some (.forallE nD domD _ biD) := peelRawPi 23 held.type
        | throwError "actual common Dg input absent"
      let some (.forallE nF domF _ biF) := peelRawPi 24 held.type
        | throwError "actual common F input absent"
      let some (.forallE nK domK _ biK) := peelRawPi 29 held.type
        | throwError "actual common k input absent"
      unless nM == `m && nD == `Dg && nF == `F && nK == `k do
        throwError "actual original shared value names differ"
      let pre := common ++ omitted.extract 18 22
      let mTy := domM.instantiateRev pre
      unless omitted.all (fun x => !mTy.containsFVar x.fvarId!) do
        throwError "actual m depends on a branch argument"
      withLocalDecl `m biM mTy fun m => do
        let dTy := domD.instantiateRev (pre.push m)
        unless omitted.all (fun x => !dTy.containsFVar x.fvarId!) do
          throwError "actual Dg depends on a branch argument"
        withLocalDecl `Dg biD dTy fun Dg => do
          let fTy := domF.instantiateRev (pre ++ #[m,Dg])
          unless omitted.all (fun x => !fTy.containsFVar x.fvarId!) do
            throwError "actual F depends on a branch argument"
          withLocalDecl `F biF fTy fun F => do
            let kTy := domK.instantiateRev (pre ++ #[m,Dg,F] ++ omitted.extract 25 29)
            unless omitted.all (fun x => !kTy.containsFVar x.fvarId!) do
              throwError "actual k depends on a branch argument"
            withLocalDecl `k biK kTy fun k => do
              let some (.forallE nB domB _ biB) := peelRawPi 18 held.type
                | throwError "actual Bool branch absent"
              let some (.forallE nR domR _ biR) := peelRawPi 19 held.type
                | throwError "actual r domain absent"
              let some (.forallE nHr domHr _ biHr) := peelRawPi 20 held.type
                | throwError "actual radius equality absent"
              let some (.forallE nHw domHw _ biHw) := peelRawPi 21 held.type
                | throwError "actual old equation equality absent"
              let some (.forallE nOld domOld _ biOld) := peelRawPi 25 held.type
                | throwError "actual old containment input absent"
              let some (.forallE nHa domHa _ biHa) := peelRawPi 26 held.type
                | throwError "actual source frame equality absent"
              let some (.forallE nHb domHb _ biHb) := peelRawPi 27 held.type
                | throwError "actual target frame equality absent"
              let some (.forallE nV domV _ biV) := peelRawPi 28 held.type
                | throwError "actual contact field inclusion absent"
              let some branchResult := peelRawPi 30 held.type
                | throwError "actual one-contact physical conjunction result absent"
              unless #[nB,nR,nHr,nHw,nOld,nHa,nHb,nV] ==
                  #[`b,`r,`hr,`hw,`hOld,`ha,`hb,`hV] do
                throwError "actual branch operand names differ"
              let bTy := domB.instantiateRev common
              unless bTy.isConstOf ``Bool do throwError "actual branch parameter is not Bool"
              withLocalDecl `b biB bTy fun b => do
                let bPre := common.push b
                let rTy ← closeNative false #[b] (domR.instantiateRev bPre)
                withLocalDecl `r biR rTy fun r => do
                  let rPre := bPre.push (mkApp r b)
                  let hrTy ← closeNative false #[b] (domHr.instantiateRev rPre)
                  withLocalDecl `hr biHr hrTy fun hr => do
                    let hrPre := rPre.push (mkApp hr b)
                    let hwTy ← closeNative false #[b] (domHw.instantiateRev hrPre)
                    withLocalDecl `hw biHw hwTy fun hw => do
                      let cPre := hrPre ++ #[mkApp hw b,m,Dg,F]
                      let oldTy ← closeNative false #[b] (domOld.instantiateRev cPre)
                      withLocalDecl `hOld biOld oldTy fun hOld => do
                        let oldPre := cPre.push (mkApp hOld b)
                        let haTy ← closeNative false #[b] (domHa.instantiateRev oldPre)
                        withLocalDecl `ha biHa haTy fun ha => do
                          let aPre := oldPre.push (mkApp ha b)
                          let hbTy ← closeNative false #[b] (domHb.instantiateRev aPre)
                          withLocalDecl `hb biHb hbTy fun hb => do
                            let hbPre := aPre.push (mkApp hb b)
                            let vTy ← closeNative false #[b] (domV.instantiateRev hbPre)
                            withLocalDecl `hV biV vTy fun hV => do
                              let args := hbPre ++ #[mkApp hV b,k]
                              unless args.size == 30 do throwError "actual one-contact input count changed"
                              let branch := branchResult.instantiateRev args
                              unless branch.getAppFn.isConstOf ``And && branch.getAppArgs.size == 2 do
                                throwError "actual one-contact output not the two original equations"
                              let eqTop := branch.getAppArgs[0]!
                              let eqCal := branch.getAppArgs[1]!
                              let ta := eqTop.getAppArgs
                              let ca := eqCal.getAppArgs
                              unless eqTop.getAppFn.isConstOf ``Eq && eqCal.getAppFn.isConstOf ``Eq &&
                                  ta.size == 3 && ca.size == 3 && ta[0]! == common[0]! do
                                throwError "actual original paired field equation shape differs"
                              let c₀ := ca[1]!
                              unless !c₀.containsFVar b.fvarId! do
                                throwError "actual common old scalar unexpectedly depends on the branch"
                              let cr := ca[2]!.getAppArgs
                              let tr := ta[2]!.getAppArgs
                              unless ca[2]!.getAppFn.isConstOf ``HMul.hMul && cr.size == 6 &&
                                  ta[2]!.getAppFn.isConstOf ``HMul.hMul && tr.size == 6 do
                                throwError "actual top/cal scalar multiplication shape differs"
                              let ti := tr[4]!.getAppArgs
                              unless tr[4]!.getAppFn.isConstOf ``HMul.hMul && ti.size == 6 && ti[5]! == cr[5]! do
                                throwError "actual physical pair uses different raw local coefficients"
                              let raw ← closeNative true #[b] cr[5]!
                              let some read := ta[1]!.find? (fun z =>
                                  z.getAppFn.isConstOf ``originalCobleActualWPolynomialReadback && z.getAppNumArgs == 8)
                                | throwError "actual canonical polynomial readback absent in top equation"
                              let P₀ := read.getAppArgs[7]!
                              unless !P₀.containsFVar b.fvarId! do
                                throwError "canonical polynomial cell depends on a contact"
                              -- Use the old pair theorem's exact independent
                              -- literal result. Its old local witnesses
                              -- are not present in the conclusion.
                              let some oldResult := peelRawPi 23 oldPair.type
                                | throwError "actual old paired literal result absent"
                              let oldArgs := common.extract 0 4 ++ common.extract 15 18 ++
                                #[m,Dg,F,P₀,k] ++ omitted.extract 12 23
                              unless oldArgs.size == 23 do throwError "actual old pair input count differs"
                              let target := oldResult.instantiateRev oldArgs
                              unless omitted.all (fun z => !target.containsFVar z.fvarId!) &&
                                  !target.containsFVar b.fvarId! do
                                throwError "actual old pair result depends on omitted local witnesses"
                              let .const exName exLevels := target.getAppFn
                                | throwError "actual paired conclusion not existential"
                              let ex := target.getAppArgs
                              unless exName == ``Exists && ex.size == 2 do
                                throwError "actual paired common scalar existential shape differs"
                              let .lam _ _ pBody _ := ex[1]!
                                | throwError "actual paired scalar predicate not a lambda"
                              let rawTarget := pBody.instantiate1 c₀
                              let .const exRawName exRawLevels := rawTarget.getAppFn
                                | throwError "actual paired raw coefficient not existential"
                              let exR := rawTarget.getAppArgs
                              unless exRawName == ``Exists && exR.size == 2 do
                                throwError "actual paired raw family existential shape differs"
                              let .lam _ _ rBody _ := exR[1]!
                                | throwError "actual paired raw family predicate not a lambda"
                              let pairAnd := rBody.instantiate1 raw
                              let pa := pairAnd.getAppArgs
                              unless pairAnd.getAppFn.isConstOf ``And && pa.size == 2 do
                                throwError "actual old pair result conjunction absent"
                              let pf := mkAppN (mkConst held.name levels) args
                              let ht ← closeNative true #[b] (mkAppN (mkConst ``And.left) #[eqTop,eqCal,pf])
                              let hc ← closeNative true #[b] (mkAppN (mkConst ``And.right) #[eqTop,eqCal,pf])
                              let pAnd := mkAppN (mkConst ``And.intro) #[pa[0]!,pa[1]!,ht,hc]
                              let pRaw := mkAppN (mkConst ``Exists.intro exRawLevels) #[exR[0]!,exR[1]!,raw,pAnd]
                              let proof := mkAppN (mkConst ``Exists.intro exLevels) #[ex[0]!,ex[1]!,c₀,pRaw]
                              let outer := common ++ #[m,Dg,F,k,r,hr,hw,hOld,ha,hb,hV]
                              let type ← closeNative false outer target
                              let value ← closeNative true outer proof
                              unless !type.hasFVar && !value.hasFVar &&
                                  !type.hasLooseBVars && !value.hasLooseBVars do
                                throwError "actual two-contact calibration leaked a local witness"
                              Lean.addDecl (.thmDecl {
                                name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar.actual_original_Ei_native_physical_pair_from_common_fields,
                                levelParams := held.levelParams, type := type, value := value
                              })

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
