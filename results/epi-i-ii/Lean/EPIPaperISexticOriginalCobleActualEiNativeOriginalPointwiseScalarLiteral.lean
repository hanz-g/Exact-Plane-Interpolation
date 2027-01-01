import EPIPaperISexticOriginalCobleActualEiNativeOriginalPointwiseScalar
import EPIPaperISexticOriginalCobleActualEiNativeTypedPointwiseScalarReadbackLiteral
import Lean.Elab.Command

/-! Independent actual original native literal scalar + original
    literal raw RHS bridge; direct exact individual coefficient Eq. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command Stage18ChosenRawNative Stage18NativeTopPointwise

run_cmd
  liftTermElabM do
    let scalar := ``literal_original_coble_actual_Ei_native_typed_pointwise_scalar_of_chosen_chart
    let rhs := ``literal_stage20_native_typed_pointwise_rhs_eq_original
    let s ← getConstInfo scalar
    let r ← getConstInfo rhs
    unless s.levelParams == r.levelParams do throwError "actual pointwise scalar/RHS universe differs"
    let levels := s.levelParams.map Level.param
    forallBoundedTelescope s.type (some 21) fun xs target => do
      let names : Array Name := #[`i,`d,`t,`b,`r,`m,`Dg,`x,`hx,`hu,`e,`he,`ha,`hb,`hLoc,`hV,`k]
      unless xs.size == 21 do throwError "actual native individual scalar adapter input count differs"
      for j in [:names.size] do
        let d ← xs[j+4]!.fvarId!.getDecl
        unless d.userName == names[j]! do throwError "actual original scalar adapter input {j+4} changed"
      let rhsArgs := xs.extract 0 11 ++ #[xs[19]!,xs[20]!]
      let some rhsResult := peelRawPi 13 r.type
        | throwError "actual original raw scalar RHS bridge result missing"
      let eq2 := rhsResult.instantiateRev rhsArgs
      let .const n eqLevels := target.getAppFn | throwError "actual typed scalar result not Eq"
      unless n == ``Eq && eq2.getAppFn == target.getAppFn &&
          target.getAppArgs.size == 3 && eq2.getAppArgs.size == 3 do
        throwError "actual typed scalar and raw RHS bridge Eq shape changed"
      let a := target.getAppArgs
      let b := eq2.getAppArgs
      unless a[0]! == xs[0]! && b[0]! == a[0]! do
        throwError "actual typed scalar/bridge field differs"
      -- The middle terms must coincide before applying transitivity.
      unless a[2]! == b[1]! do
        throwError "Middle terms of the scalar and bridge equalities do not match"
      let eq := mkAppN (mkConst ``Eq eqLevels) #[a[0]!,a[1]!,b[2]!]
      let p := mkAppN (mkConst scalar levels) xs
      let q := mkAppN (mkConst rhs levels) rhsArgs
      let proof := mkAppN (mkConst ``Eq.trans eqLevels) #[a[0]!,a[1]!,a[2]!,b[2]!,p,q]
      let ty ← closeNative false xs eq
      let pf ← closeNative true xs proof
      unless !ty.hasFVar && !pf.hasFVar && !ty.hasLooseBVars && !pf.hasLooseBVars do
        throwError "actual original scalar proof has leaked one input"
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_original_coble_actual_Ei_native_original_pointwise_scalar_of_chosen_chart,
        levelParams := s.levelParams, type := ty, value := pf
      })

end EPIPaperISexticProj.E0AlgebraicSpecialization
