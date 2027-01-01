import EPIPaperISexticOriginalCobleActualEiIntrinsicPhysicalContactTargetNormalPack
import EPIPaperISexticOriginalCobleActualEiIntrinsicSingleContactFromSourceTrace
import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopPointwiseRawCoeffOperand
import Lean.Elab.Command

/-! Actual minimal target/normal scalar geometry projection only.
    The previously actual native TargetNormalPack is a subtype whose
    value/property determine the existing native pair hValues witness.
    Extract exact subtype result under same Dg.extending and actual
    r/F/hV; prove only native hN/hs/hn existential, no G or geometry
    proof itself, no source-radius or hTop proof, no paired assembly. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command
open EPIPaperISexticProj.E0AlgebraicSpecialization
open Stage18ChosenRawNative Stage18NativeTopPointwise

run_cmd
  liftTermElabM do
    let native ← getConstInfo ``actual_original_Ei_intrinsic_single_contact_field_calibration_from_native_source_trace
    let packInfo ← getConstInfo ``actual_original_Ei_intrinsic_contact_target_normal_pack
    let cInfo ← getConstInfo ``stage20_chosen_actual_native_coeff_operand
    unless native.levelParams == packInfo.levelParams &&
      native.levelParams == cInfo.levelParams && checkFields (← getEnv) do
      throwError "actual native single/normal-pack/source chart data identity changed"
    forallBoundedTelescope cInfo.type (some 11) fun xs _ => do
      let names : Array Name := #[`i,`d,`t,`b,`r,`m,`Dg]
      unless xs.size == 11 do throwError "actual original chart/coefficient input scope changed"
      for j in [:names.size] do
        let q ← xs[j+4]!.fvarId!.getDecl
        unless q.userName == names[j]! do throwError "actual native input {j+4} differs"
      let i := xs[4]!
      let d := xs[5]!
      let t := xs[6]!
      let b := xs[7]!
      let r := xs[8]!
      let m := xs[9]!
      let Dg := xs[10]!
      let rc := Expr.proj ``OriginalCobleActualEiCofinalBranchRefinement 0 r
      let e := Expr.proj ``OriginalCobleEiPhysicalPairGlobalData 0 Dg
      let pre := xs.extract 0 4 ++ #[i,d,t,m,Dg]
      let omitted := (List.range 15).toArray.map unusedOperand
      let some (.forallE nf domF _ biF) := peelRawPi 9 native.type
        | throwError "actual native cubic F input absent"
      unless nf == `F do throwError "actual native cubic F input changed"
      withLocalDecl `F biF (domF.instantiateRev pre) fun F => do
        -- Native hV/n are independent of the individual k; use only
        -- the same actual marked contact and chart.
        let npre := pre ++ #[F,omitted[0]!,b,rc]
        let some (.forallE nV domV _ biV) := peelRawPi 13 native.type
          | throwError "actual native contact inclusion domain absent"
        let some (.forallE nn domN _ biN) := peelRawPi 14 native.type
          | throwError "actual native normal section domain absent"
        unless nV == `hV && nn == `n do throwError "actual native contact/normal binders changed"
        let hVTy := domV.instantiateRev npre
        unless omitted.all (fun x => !hVTy.containsFVar x.fvarId!) do
          throwError "actual native hV unexpectedly depends on unused k"
        withLocalDecl `hV biV hVTy fun hV => do
          let nTy := domN.instantiateRev (npre.push hV)
          unless omitted.all (fun x => !nTy.containsFVar x.fvarId!) do
            throwError "actual native normal section depends on unused input"
          -- Exact actual native target-normal pack result, instantiated
          -- with e = this very Dg.extending. None of its geometric proof
          -- hypotheses may occur in the exported package type.
          let packArgs := xs.extract 0 4 ++
            #[omitted[10]!,i,F,d,t,e,b,r,
              omitted[11]!,omitted[12]!,omitted[13]!,omitted[14]!,hV]
          let some packResult := peelRawPi 17 packInfo.type
            | throwError "actual normal pack 17 input telescope changed"
          let packTy := zetaOnlyTop 30 (packResult.instantiateRev packArgs)
          unless omitted.all (fun x => !packTy.containsFVar x.fvarId!) do
            throwError "actual target-normal pack type depends on omitted geometric proof"
          let .const packHead packLevels := packTy.getAppFn
            | throwError "actual target-normal pack not Subtype"
          let packParts := packTy.getAppArgs
          unless packHead == ``Subtype && packParts.size == 2 && packLevels.length == 1 do
            throwError "actual native target-normal pack subtype shape changed"
          let some (.forallE n1 domHn _ _) := peelRawPi 22 native.type
            | throwError "actual native normal-frame condition domain missing"
          let some (.forallE n2 domHs _ _) := peelRawPi 23 native.type
            | throwError "actual native target field scalar domain missing"
          let some (.forallE n3 domHeta _ _) := peelRawPi 24 native.type
            | throwError "actual native normal field scalar domain missing"
          unless n1 == `hN && n2 == `hs && n3 == `hn do
            throwError "actual single-contact native normal/target scalar inputs changed"
          withLocalDecl `n biN nTy fun n => do
            -- A,hu,q,hS,hR,hr,ha are relevant to source-radius
            -- calibration but not to this actual normal-value predicate.
            let framePre := npre ++ #[hV,n] ++ omitted.extract 1 8
            let hN := domHn.instantiateRev framePre
            let hs := domHs.instantiateRev (framePre.push omitted[8]!)
            let hn := domHeta.instantiateRev (framePre ++ #[omitted[8]!,omitted[9]!])
            unless omitted.all (fun x => !hN.containsFVar x.fvarId! &&
                 !hs.containsFVar x.fvarId! && !hn.containsFVar x.fvarId!) do
              throwError "actual native target/normal value unexpectedly depends on source trace/frame proof"
            let Pn := mkApp2 (mkConst ``And) hN (mkApp2 (mkConst ``And) hs hn)
            let pred ← closeNative true #[n] Pn
            withLocalDecl `normalPack .default packTy fun pack => do
              let v := Expr.proj ``Subtype 0 pack
              let prop := Expr.proj ``Subtype 1 pack
              let target := mkAppN (mkConst ``Exists packLevels) #[nTy,pred]
              let proof := mkAppN (mkConst ``Exists.intro packLevels) #[nTy,pred,v,prop]
              let outer := xs ++ #[F,hV,pack]
              let ty ← closeNative false outer target
              let pf ← closeNative true outer proof
              unless !ty.hasFVar && !pf.hasFVar && !ty.hasLooseBVars && !pf.hasLooseBVars do
                throwError "native target-normal pack projection leaked unrelated input"
              Lean.addDecl (.thmDecl {
                name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar.actual_original_Ei_native_contact_normal_pack_to_pair_values,
                levelParams := native.levelParams, type := ty, value := pf
              })

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
