import EPIPaperISexticOriginalCobleActualEiNativeTypedPointwiseScalar
import Lean.Elab.Command

/-! The exact original scalar readback of the typed native pointwise
    theorem, with only r,m,Dg,hV,k (and original field/mark/degree).
    Check solely the inner actual field-residue value, then transport
    through unchanged outer physical factors; no G, no full native
    pointwise proof conversion, no change of marking. -/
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
    let hvInfo ← getConstInfo ``stage20_chosen_actual_native_contact_inclusion_typed_operand
    unless checkFields (← getEnv) &&
      #[rInfo,cInfo,hvInfo].all (fun d => d.levelParams == native.levelParams) do
      throwError "actual same r/c/hV native operand identity changed"
    let levels := native.levelParams.map Level.param
    forallBoundedTelescope cInfo.type (some 11) fun xs _ => do
      let names : Array Name := #[`i,`d,`t,`b,`r,`m,`Dg]
      unless xs.size == 11 do throwError "actual original coefficient operand scope changed"
      for j in [:names.size] do
        let d ← xs[j+4]!.fvarId!.getDecl
        unless d.userName == names[j]! do throwError "actual original scalar input {j+4} changed"
      let rs := xs.extract 0 9
      let pre := xs.extract 0 8
      let rawR := xs[8]!
      let m := xs[9]!
      let Dg := xs[10]!
      let rc := Expr.proj ``OriginalCobleActualEiCofinalBranchRefinement 0 rawR
      let rawC := Expr.app (Expr.proj ``OriginalCobleEiPhysicalPairGlobalData 1 Dg) rc
      let typedR := mkAppN (mkConst rInfo.name levels) rs
      let typedC := mkAppN (mkConst cInfo.name levels) xs
      -- The scalar field value is independent of all other frame/
      -- etale/local-factor/weight-lift proof operands. Check this,
      -- don't insert synthetic proofs or normalize the full theorem.
      let omitted := (List.range 9).toArray.map unusedOperand
      let nativePrefix := pre ++ omitted.extract 0 5
      let rawPre := nativePrefix ++ #[rawR,omitted[5]!,omitted[6]!,m,rawC,omitted[7]!,omitted[8]!]
      let typedPre := nativePrefix ++ #[typedR,omitted[5]!,omitted[6]!,m,typedC,omitted[7]!,omitted[8]!]
      let some (.forallE nV domV _ biV) := peelRawPi 20 native.type
        | throwError "actual native input hV missing"
      let some (.forallE nK domK _ biK) := peelRawPi 21 native.type
        | throwError "actual native input k missing"
      let some result := peelRawPi 22 native.type
        | throwError "actual native single coefficient Eq missing"
      unless nV == `hV && nK == `k do throwError "actual native contact/k inputs changed"
      let hVTy := domV.instantiateRev rawPre
      unless omitted.all (fun x => !hVTy.containsFVar x.fvarId!) do
        throwError "actual hV depends on an omitted non-readback input"
      withLocalDecl `hV biV hVTy fun hV => do
        let kTy := domK.instantiateRev (rawPre.push hV)
        unless omitted.all (fun x => !kTy.containsFVar x.fvarId!) &&
          kTy.getAppFn.isConstOf ``Fin && kTy.getAppArgs.size == 1 do
          throwError "actual native coefficient index scope changed"
        withLocalDecl `k biK kTy fun k => do
          let typedV := mkAppN (mkConst hvInfo.name levels) (rs.push hV)
          let rawEq := result.instantiateRev (rawPre ++ #[hV,k])
          let typedEq := result.instantiateRev (typedPre ++ #[typedV,k])
          let .const eqName eqLevels := rawEq.getAppFn
            | throwError "actual raw result not equality"
          unless eqName == ``Eq && typedEq.getAppFn == rawEq.getAppFn &&
             rawEq.getAppArgs.size == 3 && typedEq.getAppArgs.size == 3 &&
             eqLevels.length == 1 do throwError "actual pointwise native Eq changed"
          let ra := rawEq.getAppArgs
          let ta := typedEq.getAppArgs
          unless ra[0]! == xs[0]! && ta[0]! == ra[0]! && ra[1]! == ta[1]! do
            throwError "actual same field / original left polynomial coefficient mismatch"
          let rawRhs := ra[2]!
          let typedRhs := ta[2]!
          unless omitted.all (fun x => !rawRhs.containsFVar x.fvarId! && !typedRhs.containsFVar x.fvarId!) do
            throwError "actual scalar readback depends on omitted geometry input"
          let ro := rawRhs.getAppArgs
          let tOuter := typedRhs.getAppArgs
          unless rawRhs.getAppFn.isConstOf ``HMul.hMul &&
              typedRhs.getAppFn == rawRhs.getAppFn && ro.size == 6 && tOuter.size == 6 do
            throwError "actual native outer branch derivative multiplication changed"
          let rawInner := ro[4]!
          let typedInner := tOuter[4]!
          let ri := rawInner.getAppArgs
          let ti := typedInner.getAppArgs
          unless rawInner.getAppFn.isConstOf ``HMul.hMul &&
              typedInner.getAppFn == rawInner.getAppFn && ri.size == 6 && ti.size == 6 do
            throwError "actual native inner plane scalar multiplication changed"
          unless ro.extract 0 4 == tOuter.extract 0 4 && ro[5]! == tOuter[5]! &&
              ri.extract 0 5 == ti.extract 0 5 do
            throwError "actual ell*H^d or branch derivative scalar changed"
          let rawRead := ri[5]!
          let typedRead := ti[5]!
          let K := ra[0]!
          let eqConst := mkConst ``Eq eqLevels
          let outer := xs ++ #[hV,k]
          let readType ← closeNative false outer (mkAppN eqConst #[K,typedRead,rawRead])
          let readProof ← closeNative true outer (mkAppN (mkConst ``Eq.refl eqLevels) #[K,rawRead])
          unless !readType.hasFVar && !readProof.hasFVar && !readType.hasLooseBVars && !readProof.hasLooseBVars do
            throwError "actual scalar readback leaked one operand"
          Lean.addDecl (.thmDecl {
            name := `EPIPaperISexticProj.E0AlgebraicSpecialization.stage20_native_typed_contact_residue_field_eq_original,
            levelParams := native.levelParams, type := readType, value := readProof
          })
          -- Transport just that scalar readback equality through the
          -- two literally identical outer factors, not an entire native
          -- pointwise proposition conversion.
          withLocalDecl `z .default K fun z => do
            let innerZ := mkAppN rawInner.getAppFn (ri.extract 0 5 ++ #[z])
            let rhsZ := mkAppN rawRhs.getAppFn (ro.extract 0 4 ++ #[innerZ,ro[5]!])
            let mul := Expr.lam `z K (rhsZ.abstract #[z]) .default
            let readEq := mkAppN (mkConst `EPIPaperISexticProj.E0AlgebraicSpecialization.stage20_native_typed_contact_residue_field_eq_original levels) outer
            let value := mkAppN (mkConst ``congrArg (eqLevels ++ eqLevels))
              #[K,K,typedRead,rawRead,mul,readEq]
            let rhsType ← closeNative false outer (mkAppN eqConst #[K,typedRhs,rawRhs])
            let rhsProof ← closeNative true outer value
            unless !rhsType.hasFVar && !rhsProof.hasFVar && !rhsType.hasLooseBVars && !rhsProof.hasLooseBVars do
              throwError "native actual scalar RHS identity leaked one operand"
            Lean.addDecl (.thmDecl {
              name := `EPIPaperISexticProj.E0AlgebraicSpecialization.stage20_native_typed_pointwise_rhs_eq_original,
              levelParams := native.levelParams, type := rhsType, value := rhsProof
            })

end EPIPaperISexticProj.E0AlgebraicSpecialization
