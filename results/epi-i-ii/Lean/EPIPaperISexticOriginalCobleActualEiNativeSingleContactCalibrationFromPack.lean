import EPIPaperISexticOriginalCobleActualEiNativeNormalPackProjection
import Lean.Elab.Command

/-! Exact individual-contact physical hCal on the original common
    global scalar from the same Dg,F,k. The actual prescribed chart
    normal pack is already strict and its exact native hN/hs/hn
    projection is kernel checked. Use the already strict variable
    native source-trace proof for one branch, by simple dependent
    witness elimination. No G, no pair-family conversion, no hTop
    reconstruction and no inverse rows. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command
open EPIPaperISexticProj.E0AlgebraicSpecialization
open Stage18ChosenRawNative Stage18NativeTopPointwise

universe u
theorem stage20_native_normal_values_elim {N : Sort u}
    (P Q R : N → Prop) (Z : Prop)
    (h : ∃ n, P n ∧ Q n ∧ R n)
    (step : ∀ n, P n → Q n → R n → Z) : Z := by
  obtain ⟨n,hP,hQ,hR⟩ := h
  exact step n hP hQ hR


run_cmd
  liftTermElabM do
    let nativeName := ``actual_original_Ei_intrinsic_single_contact_field_calibration_from_native_source_trace
    let projName := ``actual_original_Ei_native_contact_normal_pack_to_pair_values
    let native ← getConstInfo nativeName
    let proj ← getConstInfo projName
    unless native.levelParams == proj.levelParams && checkFields (← getEnv) do
      throwError "actual native single-contact and actual normal-pack projection scope differs"
    let levels := native.levelParams.map Level.param
    -- Existing exact native pack projection has only field/mark,
    -- original r,m,Dg,F,hV and the genuine target-normal pack.
    forallBoundedTelescope proj.type (some 14) fun xs projResult => do
      let names : Array Name := #[`i,`d,`t,`b,`r,`m,`Dg,`F,`hV,`normalPack]
      unless xs.size == 14 do throwError "actual original normal-pack projection scope changed"
      for j in [:names.size] do
        let q ← xs[j+4]!.fvarId!.getDecl
        unless q.userName == names[j]! do throwError "actual original local input {j+4} differs"
      let i := xs[4]!
      let b := xs[7]!
      let r := Expr.proj ``OriginalCobleActualEiCofinalBranchRefinement 0 xs[8]!
      let m := xs[9]!
      let Dg := xs[10]!
      let F := xs[11]!
      let hV := xs[12]!
      let pre := xs.extract 0 4 ++ #[i,xs[5]!,xs[6]!,m,Dg,F]
      let some (.forallE nk domK _ biK) := peelRawPi 10 native.type
        | throwError "actual original common scalar k input absent"
      unless nk == `k do throwError "actual individual coefficient k binder changed"
      let .const exName exLevels := projResult.getAppFn
        | throwError "actual normal projection result not existential"
      unless exName == ``Exists && exLevels.length == 1 do
        throwError "actual normal projection existential shape changed"
      let some (normalTy,_nn,normalBody,biNormal) := getExists projResult
        | throwError "actual normal-pack native witness predicate missing"
      withLocalDecl `k biK (domK.instantiateRev pre) fun k => do
        let npre := pre ++ #[k,b,r,hV]
        let some (.forallE nn domN _ _) := peelRawPi 14 native.type
          | throwError "actual single native normal section argument missing"
        unless nn == `n do throwError "actual single native n binder changed"
        unless domN.instantiateRev npre == normalTy do
          throwError "actual normal pack/native section type requires separate alignment"
        let unusedN := unusedOperand 0
        let some traceTail := peelRawPi 15 native.type
          | throwError "actual source-trace argument tail missing"
        -- Seven actual native trace/frame inputs do not depend on n.
        -- Open that exact raw tail only, not the native theorem's
        -- normal proof or large scalar result.
        forallBoundedTelescope (traceTail.instantiateRev (npre.push unusedN)) (some 7) fun ys _ => do
          let traceNames : Array Name := #[`A,`hu,`q,`hS,`hR,`hr,`ha]
          unless ys.size == 7 do throwError "actual source-trace seven-input telescope changed"
          for j in [:traceNames.size] do
            let q ← ys[j]!.fvarId!.getDecl
            unless q.userName == traceNames[j]! && !q.type.containsFVar unusedN.fvarId! do
              throwError "actual source-trace domain {j} changed or depends on normal witness"
          let some (.forallE n1 domHn _ biHn) := peelRawPi 22 native.type
            | throwError "actual native normal-frame condition absent"
          let some (.forallE n2 domHs _ biHs) := peelRawPi 23 native.type
            | throwError "actual native target-field scalar absent"
          let some (.forallE n3 domHeta _ biHeta) := peelRawPi 24 native.type
            | throwError "actual native normal-field scalar absent"
          let some nativeResult := peelRawPi 25 native.type
            | throwError "actual native single common c0 result absent"
          unless n1 == `hN && n2 == `hs && n3 == `hn do
            throwError "actual native hN/hs/hn input labels changed"
          withLocalDecl `n biNormal normalTy fun n => do
            let framePre := npre ++ #[n] ++ ys
            let pTy := domHn.instantiateRev framePre
            withLocalDecl `hN biHn pTy fun hN => do
              let qTy := domHs.instantiateRev (framePre.push hN)
              unless !qTy.containsFVar hN.fvarId! do
                throwError "actual normal target equality unexpectedly depends on normal-frame proof"
              withLocalDecl `hs biHs qTy fun hs => do
                let rTy := domHeta.instantiateRev (framePre ++ #[hN,hs])
                unless !rTy.containsFVar hN.fvarId! && !rTy.containsFVar hs.fvarId! do
                  throwError "actual normal scalar unexpectedly depends on other proof terms"
                withLocalDecl `hn biHeta rTy fun hn => do
                  let normalActual := zetaOnlyTop 12 (normalBody.instantiate1 n)
                  let normalExpected := mkApp2 (mkConst ``And) pTy (mkApp2 (mkConst ``And) qTy rTy)
                  unless normalActual == normalExpected do
                    throwError "actual projected normal predicate and native source-trace hN/hs/hn not syntactically identical"
                  let args := framePre ++ #[hN,hs,hn]
                  unless args.size == 25 do throwError "actual full single scalar native input count changed"
                  let Z := nativeResult.instantiateRev args
                  unless Z.getAppFn.isConstOf ``Eq &&
                      #[n,hN,hs,hn].all (fun q => !Z.containsFVar q.fvarId!) &&
                      !Z.containsFVar unusedN.fvarId! do
                    throwError "actual common c0 scalar Eq depends on local normal witness"
                  let P ← closeNative true #[n] pTy
                  let Q ← closeNative true #[n] qTy
                  let N ← closeNative true #[n] rTy
                  let h := mkAppN (mkConst projName levels) xs
                  let step ← closeNative true #[n,hN,hs,hn] (mkAppN (mkConst nativeName levels) args)
                  let proof := mkAppN (mkConst ``stage20_native_normal_values_elim exLevels)
                    #[normalTy,P,Q,N,Z,h,step]
                  let outer := xs ++ #[k] ++ ys
                  let type ← closeNative false outer Z
                  let value ← closeNative true outer proof
                  unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
                    throwError "actual single-contact common c0 proof has leaked one unrelated input"
                  Lean.addDecl (.thmDecl {
                    name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar.actual_original_Ei_native_single_contact_hCal_from_normal_pack_and_source_trace,
                    levelParams := native.levelParams, type := type, value := value
                  })

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
