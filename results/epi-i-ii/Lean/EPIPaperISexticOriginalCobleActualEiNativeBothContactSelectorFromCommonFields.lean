import EPIPaperISexticOriginalCobleActualEiNativePhysicalPairFromRefinementFields
import EPIPaperISexticOriginalCobleActualEiBothOrderedCubicContactMembership
import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueAliasesChart
import EPIPaperISexticOriginalCobleWCanonicalActualFramedPolynomialCells
import EPIPaperISexticOriginalCobleActualEulerBothPrincipalPrescribedContacts
import Lean.Elab.Command

/-! Select the two actual native contacts with their SAME original
    five prescribed geometric fields. The exact r and fields domains
    are taken from the already checked common-fields pair connector;
    m,Dg,k do NOT occur in them, checked before removal. Actual BOTH
    geometry and the same original F cubic membership supply the
    existential on those domains. No extending-Hom scalar, local
    receipt, extra geometry premise, or fixed-G specialization. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open Lean Lean.Meta Lean.Elab.Command
open EPIPaperISexticProj.E0AlgebraicSpecialization
open Stage18ChosenRawNative Stage18NativeTopPointwise
set_option autoImplicit false
set_option maxRecDepth 4096

run_cmd
  liftTermElabM do
    let held ← getConstInfo ``actual_original_Ei_native_physical_pair_from_refinement_fields
    let geo ← getConstInfo ``exists_original_coble_actual_Euler_both_principal_prescribed_contacts_in_old_neighbourhood
    let mem ← getConstInfo ``original_coble_actual_Ei_both_ordered_cubic_contacts_mem
    let arr ← getConstInfo ``original_Coble_W_canonical_actual_framed_polynomial_cell_arrow
    let cell ← getConstInfo ``Stage16NativeContactReadback.p₀
    unless #[geo,mem,arr].all (fun z => z.levelParams == held.levelParams) &&
        cell.levelParams.length == held.levelParams.length &&
        !cell.type.isForall && checkFields (← getEnv) do
      throwError "actual common selector geometry scopes differ"
    let levels := held.levelParams.map Level.param
    let omitted := (List.range 3).toArray.map unusedOperand
    forallBoundedTelescope held.type (some 18) fun common _ => do
      let names := Stage20NativeLocalCommonFields.fields ++ #[`i,`d,`t]
      unless common.size == 18 do throwError "actual common selector prefix differs"
      for j in [:names.size] do
        let decl ← common[j+4]!.fvarId!.getDecl
        unless decl.userName == names[j]! do
          throwError "actual native common field/mark {j+4} differs"
      let some (.forallE nF domF _ biF) := peelRawPi 20 held.type
        | throwError "actual original F cubic absent"
      let some (.forallE nR domR _ biR) := peelRawPi 22 held.type
        | throwError "actual two-contact family absent"
      let some (.forallE nFields domFields _ _) := peelRawPi 23 held.type
        | throwError "actual prescribed contact fields family absent"
      unless #[nF,nR,nFields] == #[`F,`r,`hFields] do
        throwError "actual original selector operand names differ"
      let fTy := domF.instantiateRev (common ++ omitted.extract 0 2)
      unless omitted.all (fun z => !fTy.containsFVar z.fvarId!) do
        throwError "actual cubic depends on Hom, Dg, or k"
      withLocalDecl `F biF fTy fun F => do
        let commonPrefix := common ++ #[omitted[0]!,omitted[1]!,F,omitted[2]!]
        let rTy := domR.instantiateRev commonPrefix
        unless omitted.all (fun z => !rTy.containsFVar z.fvarId!) do
          throwError "actual contact family depends on a Hom or coefficient index"
        withLocalDecl `r biR rTy fun r => do
          let fieldsTy := domFields.instantiateRev (commonPrefix.push r)
          unless omitted.all (fun z => !fieldsTy.containsFVar z.fvarId!) do
            throwError "actual five prescribed geometric fields depend on a Hom or coefficient index"
          let .forallE _ bTy fieldBody biB := fieldsTy
            | throwError "actual field family not indexed by both Bool contacts"
          unless bTy.isConstOf ``Bool do throwError "actual native ordered branch is not Bool"
          withLocalDecl `b biB bTy fun b => do
            let recordTy := fieldBody.instantiate1 b
            let fa := recordTy.getAppArgs
            unless recordTy.getAppFn.isConstOf ``OriginalCobleActualEulerPrincipalPrescribedContactFields &&
                fa.size == 15 && fa.extract 0 4 == common.extract 0 4 &&
                fa[4]! == common[16]! && fa[5]! == common[17]! &&
                fa[7]! == b && fa[8]! == common[15]! &&
                fa[10]! == common[9]! && fa[11]! == common[10]! &&
                fa[14]! == mkApp r b do
              throwError "actual prescribed native field record operands differ"
            let params := common.extract 0 4
            let i := common[15]!
            let d := common[16]!
            let t := common[17]!
            let P₀ := fa[6]!
            let U' := fa[9]!
            let rawA := fa[12]!
            let rawB := fa[13]!
            unless #[P₀,U',rawA,rawB].all (fun z => !z.containsFVar b.fvarId! &&
                !z.containsFVar r.fvarId!) do
              throwError "actual canonical cell, common cubic or principal frames depend on selected branch"
            let hP := mkAppN (mkConst arr.name levels) (params ++ #[d,t,mkConst cell.name levels])
            let hMem := mkAppN (mkConst mem.name levels) (params ++ #[i,F])
            let geoArgs := params ++ #[d,t,P₀,hP,common[4]!,common[5]!,i,U',hMem,
              common[9]!,common[10]!,common[11]!,common[12]!,rawA,rawB]
            unless geoArgs.size == 19 do throwError "actual generic BOTH geometry original argument count differs"
            let some oldResult := peelRawPi 19 geo.type
              | throwError "actual old native BOTH existential absent"
            let result := oldResult.instantiateRev geoArgs
            let .const exName exLevels := result.getAppFn
              | throwError "actual native BOTH result not existential"
            unless exName == ``Exists && result.getAppArgs.size == 2 do
              throwError "actual native BOTH result shape differs"
            let pred ← closeNative true #[r] fieldsTy
            let target := mkApp2 (mkConst ``Exists exLevels) rTy pred
            let proof := mkAppN (mkConst geo.name levels) geoArgs
            unless !target.containsFVar b.fvarId! && !proof.containsFVar b.fvarId! &&
                !target.containsFVar r.fvarId! && !proof.containsFVar r.fvarId! &&
                omitted.all (fun z => !target.containsFVar z.fvarId! && !proof.containsFVar z.fvarId!) do
              throwError "actual native selector leaked a local or Hom-index operand"
            let outer := common.push F
            let type ← closeNative false outer target
            let value ← closeNative true outer proof
            unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
              throwError "actual native selector theorem not closed"
            Lean.addDecl (.thmDecl {
              name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar.exists_original_Ei_native_both_contact_selector_from_common_fields,
              levelParams := held.levelParams, type := type, value := value
            })

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
