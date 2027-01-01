import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopWithDenominatorRawLocalFactor
import EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopWithLocalFactorExistsLiteral
import EPIPaperISexticOriginalCobleActualEiPhysicalContactLocalFactorsLiteral
import Lean.Elab.Command

/-! Construct hLoc from the local factors and the variable branch. Check the G and r projections
and closure over the omitted operands. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command
open Stage18ChosenRawNative
run_cmd
  liftTermElabM do
    let supplier ← getConstInfo ``literal_original_coble_actual_Ei_canonical_prescribed_top_with_local_factor_exists
    let factors ← getConstInfo ``LiteralPhysicalContactFactors.literal_original_coble_actual_Ei_physical_contact_local_factors
    unless supplier.levelParams == factors.levelParams do
      throwError "actual supplier/local factor universe telescope differs"
    unless checkFields (← getEnv) do throwError "actual G, r or Dg projection field order differs"
    forallTelescope factors.type fun xs _ => do
      unless xs.size == 12 do throwError "expected exact actual local-factor 12-binder telescope"
      let names : Array Name := #[`k,`d,`t,`G,`b,`r,`hr,`hw]
      for j in [:names.size] do
        let decl ← xs[j+4]!.fvarId!.getDecl
        unless decl.userName == names[j]! do throwError "original local-factor binder {j+4} differs"
      let outer := chosenOrder xs
      let args := suppliedPrefix outer ++ #[unusedOperand 0,unusedOperand 1,unusedOperand 2,unusedOperand 3,unusedOperand 4]
      let some (.forallE nm dom _ _) := peelRawPi 19 supplier.type
        | throwError "exact supplier final hLoc binder missing"
      unless nm == `hLoc do throwError "actual native supplier last binder not hLoc"
      let localTy := dom.instantiateRev args
      let proof := mkAppN (mkConst ``LiteralPhysicalContactFactors.literal_original_coble_actual_Ei_physical_contact_local_factors (factors.levelParams.map Level.param)) xs
      let ty ← closeRaw false outer localTy
      let pf ← closeRaw true outer proof
      unless !ty.hasFVar && !pf.hasFVar && !ty.hasLooseBVars && !pf.hasLooseBVars do
        throwError "hLoc depends on a nonlocal omitted argument"
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_original_coble_actual_Ei_chosen_single_contact_top_raw_local_factor_operand,
        levelParams := factors.levelParams, type := ty, value := pf
      })

end EPIPaperISexticProj.E0AlgebraicSpecialization
