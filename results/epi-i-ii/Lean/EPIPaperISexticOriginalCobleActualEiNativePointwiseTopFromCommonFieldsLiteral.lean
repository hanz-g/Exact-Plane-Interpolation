import EPIPaperISexticOriginalCobleActualEiNativePointwiseTopFromCommonFields
import EPIPaperISexticOriginalCobleActualEiNativeLocalFactorFromCommonFieldsLiteral
import EPIPaperISexticOriginalCobleActualEiNativeOriginalPointwiseScalarLiteral
import Lean.Elab.Command

/-! Actual original top coefficient on one prescribed contact using
    the eleven common native fields directly. The exact lower local
    factor proof is now supplied by its actual strict provider on
    these SAME fields, r, hr, hw, removing hLoc as an input. This is
    not a paired-family theorem or fixed-G elaboration. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Lean Lean.Meta Lean.Elab.Command Stage18ChosenRawNative Stage18NativeTopPointwise
set_option autoImplicit false
set_option maxRecDepth 4096

run_cmd
  liftTermElabM do
    let top ← getConstInfo ``literal_original_coble_actual_Ei_native_original_pointwise_scalar_of_chosen_chart
    let loc ← getConstInfo ``literal_original_coble_actual_Ei_native_local_factors_from_common_fields
    unless top.levelParams == loc.levelParams && checkFields (← getEnv) do
      throwError "actual original top/local common field scope differs"
    let levels := top.levelParams.map Level.param
    forallBoundedTelescope loc.type (some 22) fun xs _ => do
      let fnames := Stage20NativeLocalCommonFields.fields
      let names : Array Name := #[`i,`d,`t,`b,`r,`hr,`hw]
      unless xs.size == 22 && fnames.size == 11 do
        throwError "actual original eleven fields and seven contact input count differs"
      for j in [:fnames.size] do
        let q ← xs[j+4]!.fvarId!.getDecl
        unless q.userName == fnames[j]! do
          throwError "actual original common field {j} changed"
      for j in [:names.size] do
        let q ← xs[j+15]!.fvarId!.getDecl
        unless q.userName == names[j]! do
          throwError "actual original contact local factor input {j} changed"
      let pre := xs.extract 0 4 ++ xs.extract 15 20
      let some mTail := peelRawPi 9 top.type
        | throwError "actual original top m/Dg inputs missing"
      forallBoundedTelescope (mTail.instantiateRev pre) (some 2) fun ys _ => do
        unless ys.size == 2 do throwError "expected exactly actual m and Dg"
        let md ← ys[0]!.fvarId!.getDecl
        let dd ← ys[1]!.fvarId!.getDecl
        unless md.userName == `m && dd.userName == `Dg do
          throwError "actual same m/Dg labels changed"
        let topPre := pre ++ ys ++ #[xs[6]!,xs[7]!,xs[8]!,xs[4]!,xs[5]!]
        unless topPre.size == 16 do throwError "actual native top common field prefix differs"
        let some (.forallE nA domA _ biA) := peelRawPi 16 top.type
          | throwError "actual native source-frame premise absent"
        let some (.forallE nB domB _ biB) := peelRawPi 17 top.type
          | throwError "actual native target-frame premise absent"
        let some (.forallE nL _ _ _) := peelRawPi 18 top.type
          | throwError "actual exact top local-factor premise absent"
        let some (.forallE nV domV _ biV) := peelRawPi 19 top.type
          | throwError "actual exact top contact inclusion absent"
        let some (.forallE nK domK _ biK) := peelRawPi 20 top.type
          | throwError "actual coefficient index absent"
        let some result := peelRawPi 21 top.type
          | throwError "actual original individual top equality absent"
        unless nA == `ha && nB == `hb && nL == `hLoc && nV == `hV && nK == `k do
          throwError "actual original contact frame/local/field/index labels differ"
        withLocalDecl `ha biA (domA.instantiateRev topPre) fun ha => do
          withLocalDecl `hb biB (domB.instantiateRev (topPre.push ha)) fun hb => do
            let locPre := topPre ++ #[ha,hb]
            let hLoc := mkAppN (mkConst loc.name levels) xs
            let vPre := locPre.push hLoc
            withLocalDecl `hV biV (domV.instantiateRev vPre) fun hV => do
              let kPre := vPre.push hV
              withLocalDecl `k biK (domK.instantiateRev kPre) fun k => do
                let args := kPre.push k
                unless args.size == 21 do throwError "actual native top full input scope changed"
                let target := result.instantiateRev args
                unless target.getAppFn.isConstOf ``Eq && target.getAppArgs.size == 3 &&
                    target.getAppArgs[0]! == xs[0]! do
                  throwError "actual original top endpoint is not field equality"
                let outer := xs ++ ys ++ #[ha,hb,hV,k]
                let type ← closeNative false outer target
                let value ← closeNative true outer (mkAppN (mkConst top.name levels) args)
                unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
                  throwError "actual one-contact top proof leaked an original input"
                Lean.addDecl (.thmDecl {
                  name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_original_coble_actual_Ei_native_pointwise_top_from_common_fields,
                  levelParams := top.levelParams, type := type, value := value
                })

end EPIPaperISexticProj.E0AlgebraicSpecialization
