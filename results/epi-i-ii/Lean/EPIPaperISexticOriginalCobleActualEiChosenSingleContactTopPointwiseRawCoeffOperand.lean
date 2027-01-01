import EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopPointwiseReadback
import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopWithDenominatorRawLiftMemOperand
import Lean.Elab.Command

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command Stage18ChosenRawNative Stage18NativeTopPointwise

/-! Optional actual coefficient operand alone. Isolate the SAME
    Dg.coeff r.r at the actual native variable pointwise c domain.
    No global-data unfolding or G/ha/hb/local-factor proof or top. -/
run_cmd
  liftTermElabM do
    let native ← getConstInfo ``original_coble_actual_Ei_canonical_prescribed_top_pointwise_readback
    let schema ← getConstInfo ``stage18ChosenSingleContactRawProposition
    let coeffInfo ← getConstInfo ``OriginalCobleEiPhysicalPairGlobalData.coeff
    let some ty := schema.value? | throwError "actual original chosen schema missing"
    unless native.levelParams == schema.levelParams &&
      coeffInfo.levelParams.length == native.levelParams.length && checkFields (← getEnv) do
      throwError "actual native coefficient/schema/record projection changed"
    let env ← getEnv
    let some pc := env.getProjectionFnInfo? ``OriginalCobleEiPhysicalPairGlobalData.coeff
      | throwError "actual Dg.coeff projection function identity missing"
    unless pc.ctorName == ``OriginalCobleEiPhysicalPairGlobalData.mk && pc.numParams == 8 && pc.i == 1 do
      throwError "actual Dg.coeff projection identity changed"
    forallTelescope ty fun xs _ => do
      unless xs.size == 16 do throwError "original chosen schema changed"
      let names : Array Name := #[`G,`i,`d,`t,`b,`r,`hr,`hw,`ha,`hb,`m,`Dg]
      for j in [:names.size] do
        let d ← xs[j+4]!.fvarId!.getDecl
        unless d.userName == names[j]! do throwError "actual chosen schema {j+4} changed"
      let pre := suppliedPrefix (xs.extract 0 12)
      let args := pre ++ #[xs[12]!,xs[13]!,xs[14]!]
      let some (.forallE n dom _ _) := peelRawPi 17 native.type
        | throwError "actual native pointwise coefficient domain absent"
      unless n == `c do throwError "actual native c binder changed"
      let expected := dom.instantiateRev args
      let rc := Expr.proj ``OriginalCobleActualEiCofinalBranchRefinement 0 xs[9]!
      let c := Expr.app (Expr.proj ``OriginalCobleEiPhysicalPairGlobalData 1 xs[15]!) rc
      -- Check the coefficient projection's parameter count.
      let projTy := coeffInfo.type.instantiateLevelParams coeffInfo.levelParams (native.levelParams.map Level.param)
      let some _ := peelRawPi 10 projTy
        | throwError "actual Dg.coeff projection's own ten input telescope changed"
      let outer := xs.extract 0 4 ++ #[xs[5]!,xs[6]!,xs[7]!,xs[8]!,xs[9]!,xs[14]!,xs[15]!]
      let type ← closeNative false outer expected
      let value ← closeNative true outer c
      unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
        throwError "actual chosen c unexpectedly depends on G/frame/local-factor evidence"
      Lean.addDecl (.defnDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.stage20_chosen_actual_native_coeff_operand,
        levelParams := schema.levelParams, type := type, value := value,
        hints := .abbrev, safety := .safe
      })

end EPIPaperISexticProj.E0AlgebraicSpecialization
