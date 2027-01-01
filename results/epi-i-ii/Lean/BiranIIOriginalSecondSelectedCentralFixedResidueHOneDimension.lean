import BiranIIOriginalSecondSelectedCentralFixedResidueHOneDimensionRawLiteralSchema
import BiranIIOriginalCentralHOneDimensionFromSplitData
import Lean.Elab.Command
import Lean.Meta.AppBuilder

namespace BiranII.OriginalSecondSelectedCentralFixedResidueHOneDimension
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

private theorem weakExists.{v} {T : Sort v} {P Q : T → Prop}
    (h : ∃ x, P x ∧ Q x) : ∃ x, P x := by
  obtain ⟨x,hP,_⟩ := h
  exact ⟨x,hP⟩

private def weakGraph (h : Expr) : MetaM Expr := do
  let .forallE n d _ bi := (← inferType h) | throwError "Expected original strong chart graph roster"
  withLocalDecl n bi d fun a => do
    let ha := mkApp h a
    let t ← whnf (← inferType ha)
    unless t.isAppOfArity ``Exists 2 do throwError "Expected strong actual chart graph witness"
    let .const _ us := t.getAppFn | throwError "Expected strong graph Exists head"
    let as := t.getAppArgs
    let .lam m dom body mbi := as[1]! | throwError "Expected actual graph witness predicate"
    unless body.isAppOfArity ``And 2 do throwError "Expected actual strong graph first conjunct"
    let ab := body.getAppArgs
    let P := Expr.lam m dom ab[0]! mbi
    let Q := Expr.lam m dom ab[1]! mbi
    let out := mkAppN (Lean.mkConst ``weakExists us) #[as[0]!,P,Q,ha]
    mkLambdaFVars #[a] out

/-- The exact original general-Y family caller of the native dimension
    assembly. Use the actual selected old line finite proof, all actual
    inner finite proofs and complete actual seam row on the same alpha.
    No cohomological input other than the original base finite H1 premise. -/
private def actualDimensionApplication (xs tailArgs : Array Expr) : MetaM Expr := do
  unless xs.size == 55 && tailArgs.size == 10 do
    throwError "Original terminal F native telescope/target argument count differs"
  let lv := [Level.param `u,Level.param `w,Level.param `w']
  let initial := (xs.toList.take 24).toArray
  let strongCommon := initial ++ #[
    xs[25]!,xs[26]!,xs[27]!,xs[28]!,xs[29]!,xs[30]!,xs[31]!,xs[32]!,xs[33]!,xs[34]!,xs[35]!,
    xs[36]!,xs[37]!,xs[38]!,xs[39]!,xs[40]!,xs[41]!,xs[42]!,xs[43]!,xs[44]!,
    xs[46]!,xs[47]!,xs[48]!,xs[49]!,xs[50]!,xs[51]!,xs[52]!,xs[53]!,xs[54]!]
  unless strongCommon.size == 53 do throwError "Original I/S common forall count differs"
  let hI := mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedCentralFixedResidueInnerHOneFinite.actual_original_second_selected_central_inner_HOne_finite_on_residue lv) strongCommon
  let hS := mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamRowHOneData.actual_original_second_selected_central_seam_row_HOne_data_on_residue lv) strongCommon
  let hg ← weakGraph xs[49]!
  let oldArgs := initial ++ #[
    xs[24]!,xs[34]!,xs[35]!,xs[25]!,xs[26]!,xs[27]!,xs[28]!,xs[29]!,xs[30]!,xs[36]!,
    xs[37]!,xs[38]!,xs[39]!,xs[40]!,xs[41]!,xs[43]!,xs[44]!,xs[45]!,
    xs[46]!,xs[47]!,xs[48]!,hg,xs[52]!,xs[53]!]
  unless oldArgs.size == 48 do throwError "Actual selected old finite native argument count differs"
  let hO := mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedStrictWeightedHOneFinite.actual_original_second_selected_strict_weighted_HOne_finite lv) oldArgs
  return mkAppN (Lean.mkConst ``BiranII.OriginalCentralHOneDimensionResult.actual_native_central_HOne_dimension_from_split_data
    [Level.param `u,Level.param `w]) (tailArgs ++ #[hO,hI,hS])

private partial def buildOriginalF (ty : Expr) (xs : Array Expr) (nl : Nat) : MetaM (Expr × Expr) := do
  match ty with
  | .forallE n d b bi =>
      withLocalDecl n bi d fun x => do
        let (t,p) ← buildOriginalF (b.instantiate1 x) (xs.push x) nl
        return (.forallE n d (t.abstract #[x]) bi, .lam n d (p.abstract #[x]) bi)
  | .letE n d v b nd =>
      withLetDecl n d v (fun x => do
        let (t,p) ← buildOriginalF (b.instantiate1 x) xs (nl+1)
        return (.letE n d v (t.abstract #[x]) nd, .letE n d v (p.abstract #[x]) false))
  | .mdata _ b => buildOriginalF b xs nl
  | _ =>
      unless xs.size == 55 && nl == 46 do throwError "Original terminal full forall/let spine differs"
      let tailName := ``BiranII.OriginalCentralHOneDimensionResult.LiteralStatement.LiteralCentralHOneDimensionResult
      unless ty.isAppOfArity tailName 10 do throwError "Original independent terminal dimension tail differs"
      let .const _ us := ty.getAppFn | throwError "Expected original independent dimension predicate head"
      let t := mkAppN (Lean.mkConst ``BiranII.OriginalCentralHOneDimensionResult.CentralHOneDimensionResult us) ty.getAppArgs
      return (t, ← actualDimensionApplication xs ty.getAppArgs)

set_option maxRecDepth 4096 in
run_cmd do
  let .defnInfo a ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedResidueHOneDimension.Literal.literal_actual_original_second_selected_central_HOne_dimension_on_residue_statement
    | throwError "Expected actual independent full original F schema"
  let o ← getConstInfo ``BiranII.OriginalSecondSelectedStrictWeightedHOneFinite.actual_original_second_selected_strict_weighted_HOne_finite
  let i ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedResidueInnerHOneFinite.actual_original_second_selected_central_inner_HOne_finite_on_residue
  let s ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamRowHOneData.actual_original_second_selected_central_seam_row_HOne_data_on_residue
  let f ← getConstInfo ``BiranII.OriginalCentralHOneDimensionResult.actual_native_central_HOne_dimension_from_split_data
  unless a.levelParams == [`u,`w,`w'] && o.levelParams == a.levelParams &&
      i.levelParams == a.levelParams && s.levelParams == a.levelParams &&
      f.levelParams == [`u,`w] do
    throwError "Original terminal actual O/I/S/F0 native universes differ"
  let (t,p) ← liftTermElabM do
    let raw ← forallTelescope a.type fun xs _ => mkForallFVars xs (a.value.beta xs)
    buildOriginalF raw #[] 0
  unless !t.hasLooseBVars && !p.hasLooseBVars && !t.hasFVar && !p.hasFVar && !t.hasMVar && !p.hasMVar do
    throwError "Complete original family dimension proposition/proof not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedResidueHOneDimension.actual_original_second_selected_central_HOne_dimension_on_residue
    levelParams := a.levelParams, type := t, value := p })

end BiranII.OriginalSecondSelectedCentralFixedResidueHOneDimension
