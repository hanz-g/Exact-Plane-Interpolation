import EPIPaperISexticOriginalCobleActualEiNativeSingleContactCalibrationFromPack
import EPIPaperISexticOriginalCobleActualEiNativeTypedPointwiseScalarReadback
import Lean.Elab.Command

/-! Exact local field connector between the two original actual
    physical scalar equalities. The already actual hTop raw read
    and the already actual hCal native intrinsic read are compared
    only as elements of the SAME field, on the SAME r,m,Dg,hV,k.
    Neither hTop nor hCal needs to be re-specialized or reproved.
    No normal pack, source frame, G, or other contact assumption. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command
open EPIPaperISexticProj.E0AlgebraicSpecialization
open Stage18ChosenRawNative Stage18NativeTopPointwise

run_cmd
  liftTermElabM do
    let readInfo ← getConstInfo ``stage20_native_typed_contact_residue_field_eq_original
    let cal ← getConstInfo ``actual_original_Ei_native_single_contact_hCal_from_normal_pack_and_source_trace
    unless readInfo.levelParams == cal.levelParams && checkFields (← getEnv) do
      throwError "actual raw top and intrinsic calibration read scopes differ"
    let levels := cal.levelParams.map Level.param
    forallBoundedTelescope readInfo.type (some 13) fun xs readResult => do
      let names : Array Name := #[`i,`d,`t,`b,`r,`m,`Dg,`hV,`k]
      unless xs.size == 13 do throwError "actual original minimal raw read input scope changed"
      for j in [:names.size] do
        let q ← xs[j+4]!.fvarId!.getDecl
        unless q.userName == names[j]! do throwError "actual original raw read input {j+4} differs"
      let .const eqName eqLevels := readResult.getAppFn
        | throwError "actual raw top read property not Eq"
      let rArgs := readResult.getAppArgs
      unless eqName == ``Eq && eqLevels.length == 1 && rArgs.size == 3 &&
          rArgs[0]! == xs[0]! do throwError "actual raw top read field differs"
      let K := xs[0]!
      let rawTop := rArgs[2]!
      let omitted := (List.range 9).toArray.map unusedOperand
      let pre := xs.extract 0 11
      let some (.forallE nF domF _ biF) := peelRawPi 11 cal.type
        | throwError "actual original cubic calibration F input absent"
      let some calResult := peelRawPi 22 cal.type
        | throwError "actual native single calibration field Eq absent"
      unless nF == `F do throwError "actual original cubic calibration F input changed"
      -- Exactly the 22 native hCal inputs. F, normalPack and all
      -- seven source-trace inputs cannot occur in its raw residue
      -- value; that property is checked syntactically below.
      let args := pre ++ #[omitted[0]!,xs[11]!,omitted[1]!,xs[12]!] ++ omitted.extract 2 9
      unless args.size == 22 do throwError "actual native hCal input count differs"
      let eq := calResult.instantiateRev args
      unless eq.getAppFn == readResult.getAppFn && eq.getAppArgs.size == 3 do
        throwError "actual native hCal Eq head/levels differ"
      -- Both calibration theorems use the carrier
      -- CommRingCat.carrier (CommRingCat.of K
      -- (Field.toCommRing K inst)). A syntactic comparison
      -- with K alone would miss this representation.
      let calField := eq.getAppArgs[0]!
      let cf := calField.getAppArgs
      unless calField.getAppFn.isConstOf ``CommRingCat.carrier && cf.size == 1 do
        throwError "actual calibration field is not the native CommRingCat carrier"
      let ringObj := cf[0]!
      let ca := ringObj.getAppArgs
      unless ringObj.getAppFn.isConstOf ``CommRingCat.of && ca.size == 2 && ca[0]! == K do
        throwError "actual calibration carrier is not CommRingCat.of the SAME K"
      let ri := ca[1]!.getAppArgs
      unless ca[1]!.getAppFn.isConstOf ``Field.toCommRing && ri.size == 2 &&
          ri[0]! == K && ri[1]! == xs[1]! do
        throwError "actual calibration ring instance does not come from the SAME Field K"
      let rhs := eq.getAppArgs[2]!
      let r := rhs.getAppArgs
      unless rhs.getAppFn.isConstOf ``HMul.hMul && r.size == 6 &&
          r[0]! == K && r[1]! == K && r[2]! == calField do
        throwError "actual native calibration final scalar multiplication differs"
      let rawCal := r[5]!
      let rawArgs := rawCal.getAppArgs
      unless rawCal.getAppFn.isConstOf ``DFunLike.coe && rawArgs.size == 6 do
        throwError "actual native intrinsic read DFunLike.coe shape differs"
      -- The third argument of DFunLike.coe is a dependent codomain.
      -- In both calibration theorems it is a lambda
      -- whose body is the same field K.
      let .lam _ _ codomainBody _ := rawArgs[2]!
        | throwError "actual native read codomain family is not the original lambda"
      unless codomainBody == K do
        throwError "actual native intrinsic read codomain family is not constant SAME K"
      unless omitted.all (fun x => !rawCal.containsFVar x.fvarId!) do
        throwError "actual intrinsic residue depends on omitted cubic/frame/source proof"
      let ty ← closeNative false xs (mkAppN (mkConst ``Eq eqLevels) #[K,rawCal,rawTop])
      let value ← closeNative true xs (mkAppN (mkConst ``Eq.refl eqLevels) #[K,rawTop])
      unless !ty.hasFVar && !value.hasFVar && !ty.hasLooseBVars && !value.hasLooseBVars do
        throwError "actual same field Eq has leaked one input"
      let readName := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar.actual_native_calibration_readback_eq_original_top_readback
      Lean.addDecl (.thmDecl { name := readName, levelParams := cal.levelParams, type := ty, value := value })
      withLocalDecl `F biF (domF.instantiateRev pre) fun F => do
        let argsF := pre ++ #[F,xs[11]!,omitted[1]!,xs[12]!] ++ omitted.extract 2 9
        let target := calResult.instantiateRev argsF
        let actualRhs := target.getAppArgs[2]!
        let a := actualRhs.getAppArgs
        unless target.getAppFn == eq.getAppFn && target.getAppArgs.size == 3 &&
            target.getAppArgs[0]! == calField && actualRhs.getAppFn == rhs.getAppFn && a.size == 6 && a[5]! == rawCal &&
            omitted.all (fun x => !actualRhs.containsFVar x.fvarId!) do
          throwError "actual physical calibration scalar depends on unrelated source or normal proof"
        let canonicalRhs := mkAppN actualRhs.getAppFn ((a.extract 0 5).push rawTop)
        withLocalDecl `z .default K fun z => do
          let shape := mkAppN actualRhs.getAppFn ((a.extract 0 5).push z)
          let fn := Expr.lam `z K (shape.abstract #[z]) .default
          let h := mkAppN (mkConst readName levels) xs
          let pf := mkAppN (mkConst ``congrArg (eqLevels ++ eqLevels))
            #[K,calField,rawCal,rawTop,fn,h]
          let outer := xs.push F
          let type ← closeNative false outer (mkAppN (mkConst ``Eq eqLevels) #[calField,actualRhs,canonicalRhs])
          let value ← closeNative true outer pf
          unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
            throwError "actual calibrated scalar equality leaked an omitted geometric input"
          Lean.addDecl (.thmDecl {
            name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar.actual_native_calibration_rhs_eq_original_top_readback,
            levelParams := cal.levelParams, type := type, value := value
          })

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
