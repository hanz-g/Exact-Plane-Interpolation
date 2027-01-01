import EPIPaperISexticOriginalCobleActualEiNativeBothContactSelectorFromCommonFields
import EPIPaperISexticOriginalCobleActualEiNativeContactFieldInclusionFromArrow
import Lean.Elab.Command

/-! The actual original physical paired coefficient existential on
    the common 22 native inputs ONLY. The same true native selector
    chooses one r family, then its five actual prescribed geometry
    fields on both branches. The exact native hV is supplied for that
    SAME r by the actual e/he field arrow. Keep these choices shared
    in checked raw let bindings before applying the already verified
    paired connector. No new r, hFields, hV or top/calibration
    assumption; m/Dg/F/k and the original paired value are unchanged. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open Lean Lean.Meta Lean.Elab.Command
open EPIPaperISexticProj.E0AlgebraicSpecialization
open Stage18ChosenRawNative Stage18NativeTopPointwise
set_option autoImplicit false
set_option maxRecDepth 4096

run_cmd
  liftTermElabM do
    let held ← getConstInfo ``actual_original_Ei_native_physical_pair_from_refinement_fields
    let select ← getConstInfo ``exists_original_Ei_native_both_contact_selector_from_common_fields
    let incl ← getConstInfo ``Stage16NativeContactReadback.original_coble_actual_Ei_native_contact_field_inclusion_from_arrow
    unless select.levelParams == held.levelParams && incl.levelParams == held.levelParams &&
        checkFields (← getEnv) do
      throwError "actual native chosen pair scopes differ"
    let levels := held.levelParams.map Level.param
    let omitted := (List.range 3).toArray.map unusedOperand
    forallBoundedTelescope held.type (some 22) fun xs tail => do
      let names := Stage20NativeLocalCommonFields.fields ++ #[`i,`d,`t,`m,`Dg,`F,`k]
      unless xs.size == 22 do throwError "actual native common selected pair prefix differs"
      for j in [:names.size] do
        let decl ← xs[j+4]!.fvarId!.getDecl
        unless decl.userName == names[j]! do
          throwError "actual common chosen pair input {j+4} differs"
      let some (.forallE nR _ _ biR) := peelRawPi 0 tail
        | throwError "actual selected contact family absent"
      let some (.forallE nFields _ _ biFields) := peelRawPi 1 tail
        | throwError "actual selected prescribed fields absent"
      let some (.forallE nV domV _ biV) := peelRawPi 2 tail
        | throwError "actual exact selected native hV family absent"
      let some result := peelRawPi 3 tail
        | throwError "actual original paired existential absent"
      unless #[nR,nFields,nV] == #[`r,`hFields,`hV] do
        throwError "actual native selected pair witness names differ"
      let target := result.instantiateRev omitted
      unless target.getAppFn.isConstOf ``Exists &&
          omitted.all (fun z => !target.containsFVar z.fvarId!) do
        throwError "actual old paired existential depends on a choice or proof witness"
      let selectArgs := xs.extract 0 18 ++ #[xs[20]!]
      unless selectArgs.size == 19 do throwError "actual original geometry selector prefix differs"
      let some selectResult := peelRawPi 19 select.type
        | throwError "actual native BOTH geometry selector result absent"
      let chosenTy := selectResult.instantiateRev selectArgs
      let .const exName exLevels := chosenTy.getAppFn
        | throwError "actual BOTH geometry selector does not return existential"
      let ex := chosenTy.getAppArgs
      unless exName == ``Exists && ex.size == 2 do
        throwError "actual BOTH geometry existential shape differs"
      let .lam _ _ fieldBody _ := ex[1]!
        | throwError "actual native prescribed fields predicate not a lambda"
      let chosenValue := mkAppN (mkConst select.name levels) selectArgs
      withLocalDecl `hSelection BinderInfo.default chosenTy fun hSelection => do
        let rTy := ex[0]!
        let rValue := mkApp3 (mkConst ``Classical.choose exLevels) rTy ex[1]! hSelection
        withLocalDecl `r biR rTy fun r => do
          let fieldsTy := fieldBody.instantiate1 r
          let fieldsValue := mkApp3 (mkConst ``Classical.choose_spec exLevels) rTy ex[1]! hSelection
          withLocalDecl `hFields biFields fieldsTy fun hFields => do
            let vTy := domV.instantiateRev #[r,hFields]
            let .forallE _ bTy _ biB := vTy
              | throwError "actual chosen native hV not a Bool family"
            unless bTy.isConstOf ``Bool do throwError "actual chosen native branch index differs"
            withLocalDecl `b biB bTy fun b => do
              let args := xs.extract 0 4 ++ #[xs[4]!,xs[5]!,xs[15]!,xs[16]!,xs[17]!,b,mkApp r b]
              unless args.size == 11 do throwError "actual variable e/he contact arrow input count differs"
              let hVValue ← closeNative true #[b] (mkAppN (mkConst incl.name levels) args)
              withLocalDecl `hV biV vTy fun hV => do
                let app := mkAppN (mkConst held.name levels) (xs ++ #[r,hFields,hV])
                let proofV := Expr.letE `hV vTy hVValue (app.abstract #[hV]) false
                let proofFields := Expr.letE `hFields fieldsTy fieldsValue (proofV.abstract #[hFields]) false
                let proofR := Expr.letE `r rTy rValue (proofFields.abstract #[r]) false
                let proof := Expr.letE `hSelection chosenTy chosenValue (proofR.abstract #[hSelection]) false
                let type ← closeNative false xs target
                let value ← closeNative true xs proof
                unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
                  throwError "actual common selected pair leaked a native contact or proof witness"
                Lean.addDecl (.thmDecl {
                  name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar.actual_original_Ei_native_chosen_physical_pair_from_common_fields,
                  levelParams := held.levelParams, type := type, value := value
                })

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
