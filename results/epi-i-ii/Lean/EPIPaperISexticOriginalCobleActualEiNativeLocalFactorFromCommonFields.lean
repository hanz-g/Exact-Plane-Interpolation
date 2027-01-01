import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopWithDenominatorRawLocalFactor
import EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopPointwiseReadback
import Lean.Elab.Command

/-! Actual minimum local-factor provider for direct common geometry
    fields. Project the existing strict raw local-factor theorem on
    the same actual G constructor, using only its own seven contact
    suffix inputs. This is not a complete chosen scalar or G proof,
    and does not repeat native ambient read calculations. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command Stage18ChosenRawNative Stage18NativeTopPointwise

namespace Stage20NativeLocalCommonFields
def fields : Array Name :=
  #[`e,`he,`x,`hx,`hu,`radius,`oldEquation,`radius_ideal,`old_ideal,`old_regular,`native_read]

-- Only the actual constructor's precise field projections. No
-- general unfolding or Meta definitional comparison.
def reduceProjections (env : Environment) (g : Expr) (fields : Array Expr) (ty : Expr) : Expr :=
  Expr.replace (fun z =>
    match z with
    | .proj n j q =>
      if n == ``OriginalCobleActualEulerPhysicalCommonData && q == g then fields[j]?
      else none
    | _ =>
      match z.getAppFn with
      | .const n _ =>
        match env.getProjectionFnInfo? n with
        | some p =>
          let args := z.getAppArgs
          if p.ctorName == ``OriginalCobleActualEulerPhysicalCommonData.mk &&
              p.numParams == 4 && args[4]? == some g then
            (fields[p.i]?).map (fun f => mkAppN f (args.extract 5 args.size))
          else none
        | none => none
      | _ => none) ty
end Stage20NativeLocalCommonFields

run_cmd
  liftTermElabM do
    let env ← getEnv
    let parent := ``original_coble_actual_Ei_chosen_single_contact_top_raw_local_factor_operand
    let loc ← getConstInfo parent
    let .ctorInfo ctor ← getConstInfo ``OriginalCobleActualEulerPhysicalCommonData.mk
      | throwError "actual original G constructor absent"
    unless checkFields env && Lean.getStructureFields env ``OriginalCobleActualEulerPhysicalCommonData ==
        Stage20NativeLocalCommonFields.fields && ctor.numParams == 4 && ctor.numFields == 11 &&
        ctor.induct == ``OriginalCobleActualEulerPhysicalCommonData &&
        ctor.levelParams.length == loc.levelParams.length do
      throwError "actual original local-factor G constructor/field scope differs"
    let levels := loc.levelParams.map Level.param
    forallBoundedTelescope (ctor.type.instantiateLevelParams ctor.levelParams levels) (some 15) fun xs _ => do
      unless xs.size == 15 do throwError "actual four params and eleven common geometry fields differ"
      for j in [:11] do
        let q ← xs[j+4]!.fvarId!.getDecl
        unless q.userName == Stage20NativeLocalCommonFields.fields[j]! do
          throwError "actual original common field {j} differs"
      let params := xs.extract 0 4
      let g := mkAppN (mkConst ctor.name levels) xs
      let some tail := peelRawPi 5 loc.type
        | throwError "actual old native local factor G prefix changed"
      let originalTail := tail.instantiateRev (params.push g)
      let normalizedTail := Stage20NativeLocalCommonFields.reduceProjections env g (xs.extract 4 15) originalTail
      forallBoundedTelescope normalizedTail (some 7) fun ys target => do
        let names : Array Name := #[`i,`d,`t,`b,`r,`hr,`hw]
        unless ys.size == 7 do throwError "expected exact seven original local-factor contact inputs"
        for j in [:names.size] do
          let q ← ys[j]!.fvarId!.getDecl
          unless q.userName == names[j]! do throwError "actual local factor contact domain {j} differs"
        unless (zetaOnlyTop 12 target).getAppFn.isConstOf ``Exists do
          throwError "actual local factor witness result shape changed"
        let proof := mkAppN (mkConst parent levels) (params ++ #[g] ++ ys)
        let outer := xs ++ ys
        let type ← closeNative false outer target
        let value ← closeNative true outer proof
        unless !type.hasFVar && !value.hasFVar && !type.hasLooseBVars && !value.hasLooseBVars do
          throwError "actual local common-fields proof leaked one input"
        Lean.addDecl (.thmDecl {
          name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_coble_actual_Ei_native_local_factors_from_common_fields,
          levelParams := loc.levelParams, type := type, value := value
        })

end EPIPaperISexticProj.E0AlgebraicSpecialization
