import EPIPaperISexticOriginalCobleActualEiNativePhysicalPairFromCommonFields
import EPIPaperISexticOriginalCobleActualEulerBothPrincipalPrescribedContacts
import Lean.Elab.Command

/-! The exact native pair from the already selected BOTH-contact
    geometry record. Expose the true old paired existential on the
    same two contacts; replace its five separately transported local
    proof families by the five actual projections of the SAME native
    prescribed-contact fields record. Keep the actual hV family in
    its exact dependent domain. No G choice, geometry or coefficient
    restatement, and no inverse-row transport in this connector. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open Lean Lean.Meta Lean.Elab.Command
open EPIPaperISexticProj.E0AlgebraicSpecialization
open Stage18ChosenRawNative Stage18NativeTopPointwise
set_option autoImplicit false
set_option maxRecDepth 4096

run_cmd
  liftTermElabM do
    let held ← getConstInfo ``actual_original_Ei_native_physical_pair_from_common_fields
    let env ← getEnv
    let .ctorInfo ctor ← getConstInfo ``OriginalCobleActualEulerPrincipalPrescribedContactFields.mk
      | throwError "actual five prescribed-contact fields constructor absent"
    unless checkFields env &&
        Lean.getStructureFields env ``OriginalCobleActualEulerPrincipalPrescribedContactFields ==
          #[`oldContained,`radius,`oldEquation,`sourceFrame,`targetFrame] &&
        ctor.numFields == 5 && ctor.numParams == 15 &&
        ctor.induct == ``OriginalCobleActualEulerPrincipalPrescribedContactFields &&
        ctor.levelParams.length == held.levelParams.length do
      throwError "actual prescribed-contact record shape differs"
    let levels := held.levelParams.map Level.param
    forallBoundedTelescope held.type (some 23) fun xs tail => do
      unless xs.size == 23 do throwError "actual pair common/r prefix changed"
      let names := Stage20NativeLocalCommonFields.fields ++
        #[`i,`d,`t,`m,`Dg,`F,`k,`r]
      for j in [:names.size] do
        let decl ← xs[j+4]!.fvarId!.getDecl
        unless decl.userName == names[j]! do
          throwError "actual pair input {j+4} changed"
      let omitted := (List.range 6).toArray.map unusedOperand
      let some (.forallE nHr domHr _ _) := peelRawPi 0 tail
        | throwError "actual radius family absent"
      let some (.forallE nHw domHw _ _) := peelRawPi 1 tail
        | throwError "actual old-equation family absent"
      let some (.forallE nOld domOld _ _) := peelRawPi 2 tail
        | throwError "actual old-containment family absent"
      let some (.forallE nHa domHa _ _) := peelRawPi 3 tail
        | throwError "actual source-frame family absent"
      let some (.forallE nHb domHb _ _) := peelRawPi 4 tail
        | throwError "actual target-frame family absent"
      let some (.forallE nV domV _ biV) := peelRawPi 5 tail
        | throwError "actual contact inclusion family absent"
      let some result := peelRawPi 6 tail
        | throwError "actual paired existential absent"
      unless #[nHr,nHw,nOld,nHa,nHb,nV] == #[`hr,`hw,`hOld,`ha,`hb,`hV] do
        throwError "actual pair dependent field names differ"
      let oldTy := domOld.instantiateRev (omitted.extract 0 2)
      let haTy := domHa.instantiateRev (omitted.extract 0 3)
      let hbTy := domHb.instantiateRev (omitted.extract 0 4)
      let vTy := domV.instantiateRev (omitted.extract 0 5)
      let target := result.instantiateRev omitted
      let tys := #[domHr,domHw.instantiateRev (omitted.extract 0 1),oldTy,haTy,hbTy,vTy,target]
      unless omitted.all (fun z => tys.all (fun y => !y.containsFVar z.fvarId!)) do
        throwError "actual output or native field type unexpectedly depends on omitted proofs"
      let .forallE _ bTy oldBody _ := oldTy
        | throwError "actual old-containment proof not indexed by Bool"
      let .forallE _ _ haBody _ := haTy
        | throwError "actual source proof not indexed by Bool"
      let .forallE _ _ hbBody _ := hbTy
        | throwError "actual target proof not indexed by Bool"
      unless bTy.isConstOf ``Bool && target.getAppFn.isConstOf ``Exists do
        throwError "actual branch or old paired conclusion shape differs"
      withLocalDecl `b BinderInfo.default bTy fun b => do
        let oldActual := zetaOnlyTop 12 (oldBody.instantiate1 b)
        let haActual := zetaOnlyTop 12 (haBody.instantiate1 b)
        let hbActual := zetaOnlyTop 12 (hbBody.instantiate1 b)
        let some oldV := oldActual.find? (fun z =>
            z.getAppFn.isConstOf ``originalCobleOldEiCubicContactNeighbourhood && z.getAppNumArgs == 6)
          | throwError "actual fixed cubic neighbourhood absent"
        let some rawA := haActual.find? (fun z =>
            z.getAppFn.isConstOf ``originalCobleActualSecondRawPhysicalSourceFrame && z.getAppNumArgs == 8)
          | throwError "actual native raw source frame absent"
        let some rawB := hbActual.find? (fun z =>
            z.getAppFn.isConstOf ``originalCobleActualSecondGammaAFiniteRawTargetFrame && z.getAppNumArgs == 7)
          | throwError "actual native raw target frame absent"
        let some read := target.find? (fun z =>
            z.getAppFn.isConstOf ``originalCobleActualWPolynomialReadback && z.getAppNumArgs == 8)
          | throwError "actual original canonical polynomial readback absent"
        let P₀ := read.getAppArgs[7]!
        unless #[oldV,rawA,rawB,P₀].all (fun z => !z.containsFVar b.fvarId!) &&
            rawA.getAppArgs[5]! == xs[8]! && rawA.getAppArgs[7]! == xs[17]! &&
            rawB.getAppArgs[4]! == xs[16]! && rawB.getAppArgs[5]! == xs[6]! &&
            rawB.getAppArgs[6]! == xs[7]! do
          throwError "actual native source/target frame or old neighbourhood differs"
        let r := xs[22]!
        let fieldArgs := xs.extract 0 4 ++
          #[xs[16]!,xs[17]!,P₀,b,xs[15]!,oldV,xs[9]!,xs[10]!,rawA,rawB,mkApp r b]
        unless fieldArgs.size == 15 do throwError "actual native prescribed-contact field record input count changed"
        let fieldType := mkAppN (mkConst ``OriginalCobleActualEulerPrincipalPrescribedContactFields levels) fieldArgs
        let familyTy ← closeNative false #[b] fieldType
        withLocalDecl `hFields BinderInfo.default familyTy fun hFields => do
          let fieldProof := mkApp hFields b
          let hr ← closeNative true #[b] (.proj ``OriginalCobleActualEulerPrincipalPrescribedContactFields 1 fieldProof)
          let hw ← closeNative true #[b] (.proj ``OriginalCobleActualEulerPrincipalPrescribedContactFields 2 fieldProof)
          let hOld ← closeNative true #[b] (.proj ``OriginalCobleActualEulerPrincipalPrescribedContactFields 0 fieldProof)
          let ha ← closeNative true #[b] (.proj ``OriginalCobleActualEulerPrincipalPrescribedContactFields 3 fieldProof)
          let hb ← closeNative true #[b] (.proj ``OriginalCobleActualEulerPrincipalPrescribedContactFields 4 fieldProof)
          withLocalDecl `hV biV vTy fun hV => do
            let outer := xs ++ #[hFields,hV]
            let type ← closeNative false outer target
            let proof ← closeNative true outer
              (mkAppN (mkConst held.name levels) (xs ++ #[hr,hw,hOld,ha,hb,hV]))
            unless !type.hasFVar && !proof.hasFVar && !type.hasLooseBVars && !proof.hasLooseBVars do
              throwError "actual native pair connector leaked a contact/proof witness"
            Lean.addDecl (.thmDecl {
              name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar.actual_original_Ei_native_physical_pair_from_refinement_fields,
              levelParams := held.levelParams, type := type, value := proof
            })

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
