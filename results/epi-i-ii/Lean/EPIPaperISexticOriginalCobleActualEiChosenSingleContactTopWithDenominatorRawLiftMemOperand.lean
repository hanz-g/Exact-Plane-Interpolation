import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopWithDenominatorRawProposition
import Lean.Elab.Command

/-! Exact actual Dg.lift_mem r.r proof at the native variable
    supplier's actual raw hc domain. Keep the literal SAME Dg.coeff
    r.r and original marked r. No G, frame, e/he or combined top
    proof needed in the exported lemma; closure verifies this. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command Stage18ChosenRawNative

run_cmd
  liftTermElabM do
    let schema ← getConstInfo ``stage18ChosenSingleContactRawProposition
    let supplier ← getConstInfo ``original_coble_actual_Ei_canonical_prescribed_top_with_local_factor_exists
    let some ty := schema.value? | throwError "actual original chosen type schema missing"
    unless supplier.levelParams == schema.levelParams && checkFields (← getEnv) do
      throwError "native supplier/Dg projection identity differs"
    forallTelescope ty fun xs _ => do
      unless xs.size == 16 do throwError "exact original chosen 16 input schema differs"
      let names : Array Name := #[`G,`i,`d,`t,`b,`r,`hr,`hw,`ha,`hb,`m,`Dg]
      for j in [:names.size] do
        let d ← xs[j+4]!.fvarId!.getDecl
        unless d.userName == names[j]! do throwError "wrong actual schema binder {j+4}"
      let rc := Expr.proj ``OriginalCobleActualEiCofinalBranchRefinement 0 xs[9]!
      let c := Expr.app (Expr.proj ``OriginalCobleEiPhysicalPairGlobalData 1 xs[15]!) rc
      let hc := Expr.app (Expr.proj ``OriginalCobleEiPhysicalPairGlobalData 2 xs[15]!) rc
      let args := suppliedPrefix (xs.extract 0 12) ++ #[xs[12]!,xs[13]!,xs[14]!,c]
      let some (.forallE nm dom _ _) := peelRawPi 18 supplier.type
        | throwError "actual supplier hc domain missing"
      unless nm == `hc do throwError "actual native lift_mem domain changed"
      let outer := xs.extract 0 4 ++ #[xs[5]!,xs[6]!,xs[7]!,xs[8]!,xs[9]!,xs[14]!,xs[15]!]
      let expected ← closeRaw false outer (dom.instantiateRev args)
      let proof ← closeRaw true outer hc
      unless !expected.hasFVar && !proof.hasFVar && !expected.hasLooseBVars && !proof.hasLooseBVars do
        throwError "actual lift_mem unexpectedly depends on G or the contact-frame arguments"
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.stage18_chosen_native_supplier_lift_mem_operand,
        levelParams := supplier.levelParams, type := expected, value := proof
      })

end EPIPaperISexticProj.E0AlgebraicSpecialization
