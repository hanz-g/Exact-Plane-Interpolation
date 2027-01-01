import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopWithDenominatorRawLocalFactor
import Lean.Elab.Command

/-! Actual original raw proposition only. The supplier's exact native result and all sixteen
external domains are checked by the kernel, without constructing or checking the large proof
application. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command Stage18ChosenRawNative
run_cmd
  liftTermElabM do
    let supplier ← getConstInfo ``original_coble_actual_Ei_canonical_prescribed_top_with_local_factor_exists
    let localFacts ← getConstInfo ``original_coble_actual_Ei_chosen_single_contact_top_raw_local_factor_operand
    let dgInfo ← getConstInfo ``OriginalCobleEiPhysicalPairGlobalData
    unless supplier.levelParams == localFacts.levelParams && supplier.levelParams == dgInfo.levelParams do
      throwError "actual supplier/local factor/Dg universe telescope differs"
    unless checkFields (← getEnv) do throwError "actual G, r or Dg projection field order differs"
    forallTelescope localFacts.type fun xs _ => do
      unless xs.size == 12 do throwError "expected 12 checked chosen-local-factor binders"
      let names : Array Name := #[`G,`i,`d,`t,`b,`r,`hr,`hw]
      for j in [:names.size] do
        let decl ← xs[j+4]!.fvarId!.getDecl
        unless decl.userName == names[j]! do throwError "checked chosen local binder {j+4} differs"
      let pre := suppliedPrefix xs
      let some (.forallE nA domA _ biA) := peelRawPi 14 supplier.type
        | throwError "supplier missing actual ha domain"
      let some (.forallE nB domB _ biB) := peelRawPi 15 supplier.type
        | throwError "supplier missing actual hb domain"
      let some (.forallE nM domM _ biM) := peelRawPi 16 supplier.type
        | throwError "supplier missing actual m domain"
      unless nA == `ha && nB == `hb && nM == `m do
        throwError "actual native supplier source/target/Hom domains changed"
      withLocalDecl `ha biA (domA.instantiateRev pre) fun ha => do
        withLocalDecl `hb biB (domB.instantiateRev (pre ++ #[ha])) fun hb => do
          withLocalDecl `m biM (domM.instantiateRev (pre ++ #[ha,hb])) fun m => do
            let dgTy := mkAppN (mkConst ``OriginalCobleEiPhysicalPairGlobalData (dgInfo.levelParams.map Level.param))
              (xs.extract 0 4 ++ #[xs[5]!,xs[6]!,xs[7]!,m])
            withLocalDecl `Dg .default dgTy fun Dg => do
              let rc := Expr.proj ``OriginalCobleActualEiCofinalBranchRefinement 0 xs[9]!
              let c := Expr.app (Expr.proj ``OriginalCobleEiPhysicalPairGlobalData 1 Dg) rc
              -- Check that the result type is independent of the lift_mem
              -- and local-factor proofs by substituting two distinct markers.
              let args := pre ++ #[ha,hb,m,c,unusedOperand 0,unusedOperand 1]
              let some result := peelRawPi 20 supplier.type
                | throwError "actual complete variable branch supplier changed"
              let outer := xs ++ #[ha,hb,m,Dg]
              let ty ← closeRaw false outer (result.instantiateRev args)
              unless !ty.hasFVar && !ty.hasLooseBVars do
                throwError "actual original schema depends on an omitted proof or has a free operand"
              Lean.addDecl (.defnDecl {
                name := `EPIPaperISexticProj.E0AlgebraicSpecialization.stage18ChosenSingleContactRawProposition,
                levelParams := supplier.levelParams, type := mkSort Level.zero, value := ty,
                hints := .abbrev, safety := .safe
              })

end EPIPaperISexticProj.E0AlgebraicSpecialization
