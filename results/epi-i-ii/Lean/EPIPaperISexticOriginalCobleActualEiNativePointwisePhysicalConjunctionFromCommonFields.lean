import EPIPaperISexticOriginalCobleActualEiNativePointwiseTopFromCommonFields
import EPIPaperISexticOriginalCobleActualEiNativeSingleContactCalibrationFromCommonFields
import EPIPaperISexticOriginalCobleActualEiNativeCalibrationReadbackMatchesTop
import Lean.Elab.Command

/-! Combine the two contact equations over the same eleven fields of data. The scalar equality
transfers hCal to the specified top residue. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open Lean Lean.Meta Lean.Elab.Command
open EPIPaperISexticProj.E0AlgebraicSpecialization
open Stage18ChosenRawNative Stage18NativeTopPointwise
set_option autoImplicit false
set_option maxRecDepth 4096

run_cmd
  liftTermElabM do
    let top ← getConstInfo ``original_coble_actual_Ei_native_pointwise_top_from_common_fields
    let cal ← getConstInfo ``actual_original_Ei_native_single_contact_hCal_from_common_fields
    let rhs ← getConstInfo ``actual_native_calibration_rhs_eq_original_top_readback
    unless top.levelParams == cal.levelParams && rhs.levelParams == cal.levelParams &&
        checkFields (← getEnv) do
      throwError "actual A branch proofs and native scalar bridge universe/common fields differ"
    let levels := cal.levelParams.map Level.param
    forallBoundedTelescope cal.type (some 30) fun xs calEq => do
      let contactNames : Array Name := #[`i,`d,`t,`b,`r,`hr,`hw,`m,`Dg,`F,`hOld,`ha,`hb,`hV,`k]
      unless xs.size == 30 do throwError "actual A hCal full one-contact scope changed"
      for j in [:11] do
        let q ← xs[j+4]!.fvarId!.getDecl
        unless q.userName == Stage20NativeLocalCommonFields.fields[j]! do
          throwError "actual A common field {j} changed"
      for j in [:contactNames.size] do
        let q ← xs[j+15]!.fvarId!.getDecl
        unless q.userName == contactNames[j]! do
          throwError "actual A one-contact input {j+15} differs"
      let topArgs := xs.extract 0 24 ++ xs.extract 26 30
      let rhsArgs := xs.extract 0 4 ++ xs.extract 15 20 ++ xs.extract 22 24 ++ #[xs[28]!,xs[29]!,xs[24]!]
      unless topArgs.size == 28 && rhsArgs.size == 14 do
        throwError "actual original top/physical scalar bridge argument count changed"
      let some topResult := peelRawPi 28 top.type
        | throwError "actual A hTop original single-contact equation absent"
      let some rhsResult := peelRawPi 14 rhs.type
        | throwError "actual native calibration RHS bridge absent"
      for j in [:topArgs.size] do
        let some (.forallE _ _ _ _) := peelRawPi j top.type
          | throwError "actual A top domain {j} missing"
        let _ ← topArgs[j]!.fvarId!.getDecl
      let topEq := topResult.instantiateRev topArgs
      let rhsEq := rhsResult.instantiateRev rhsArgs
      let .const eqName eqLevels := calEq.getAppFn
        | throwError "actual A hCal result not Eq"
      let ca := calEq.getAppArgs
      let ra := rhsEq.getAppArgs
      let ta := topEq.getAppArgs
      unless eqName == ``Eq && calEq.getAppFn == rhsEq.getAppFn &&
          topEq.getAppFn.isConstOf ``Eq && ca.size == 3 && ra.size == 3 && ta.size == 3 &&
          ca[0]! == ra[0]! && ta[0]! == xs[0]! do
        throwError "actual A hTop, hCal and native bridge Eq fields differ"
      unless ca[2]! == ra[1]! do
        throwError "actual A hCal and strict native RHS bridge middle differ syntactically"
      let topOuter := ta[2]!
      let topMulArgs := topOuter.getAppArgs
      unless topOuter.getAppFn.isConstOf ``HMul.hMul && topMulArgs.size == 6 do
        throwError "actual original hTop outer derivative multiplication differs"
      let topInner := topMulArgs[4]!
      let ti := topInner.getAppArgs
      let calOuter := ra[2]!
      let co := calOuter.getAppArgs
      unless topInner.getAppFn.isConstOf ``HMul.hMul && ti.size == 6 &&
          calOuter.getAppFn.isConstOf ``HMul.hMul && co.size == 6 &&
          ti[5]! == co[5]! do
        throwError "actual paired native branch raw residue is not syntactically the SAME exact value"
      -- Original already checked hCal Eq, followed only by the
      -- strict field RHS bridge. No re-computation of its geometry.
      let calEq' := mkAppN (mkConst ``Eq eqLevels) #[ca[0]!,ca[1]!,ra[2]!]
      let p := mkAppN (mkConst top.name levels) topArgs
      let q := mkAppN (mkConst cal.name levels) xs
      let h := mkAppN (mkConst rhs.name levels) rhsArgs
      let q' := mkAppN (mkConst ``Eq.trans eqLevels) #[ca[0]!,ca[1]!,ca[2]!,ra[2]!,q,h]
      let target := mkApp2 (mkConst ``And) topEq calEq'
      let pf := mkAppN (mkConst ``And.intro) #[topEq,calEq',p,q']
      let type ← closeNative false xs target
      let value ← closeNative true xs pf
      unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
        throwError "actual original one-contact physical conjunction leaked one input"
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar.actual_original_Ei_native_pointwise_physical_conjunction_from_common_fields,
        levelParams := cal.levelParams, type := type, value := value
      })

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
