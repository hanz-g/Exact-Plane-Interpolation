import BiranIINativeSelectedCentralHigherJointComparison
import Lean.Elab.Command
import Lean.Meta.AppBuilder

namespace BiranII.OriginalSecondSelectedCentralFixedResidueHigherJointComparison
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


/-- Assemble the exact full S4 native original telescope. The only
weakened *proof argument* is the strong chart graph's first conjunct
needed by the already checked original seam higher theorem. No original
hypothesis is removed, and the same alpha, marks and line are retained. -/
private partial def buildOriginalHigher
    (ty : Expr) (xs : Array Expr) (nl : Nat) : MetaM (Expr × Expr) := do
  match ty with
  | .forallE n d b bi =>
      withLocalDecl n bi d fun x => do
        let (t,p) ← buildOriginalHigher (b.instantiate1 x) (xs.push x) nl
        return (.forallE n d (t.abstract #[x]) bi, .lam n d (p.abstract #[x]) bi)
  | .letE n d v b nd =>
      withLetDecl n d v (fun x => do
        let (t,p) ← buildOriginalHigher (b.instantiate1 x) xs (nl+1)
        return (.letE n d v (t.abstract #[x]) nd, .letE n d v (p.abstract #[x]) false))
  | .mdata _ b => buildOriginalHigher b xs nl
  | _ =>
      unless xs.size == 53 && nl == 46 &&
          ty.isAppOfArity ``BiranII.OriginalCentralSeamRowHOneData.SelectedSeamRowHOneData 10 do
        throwError "Actual original S4 same-alpha native telescope differs"
      let .const _ us := ty.getAppFn | throwError "Expected actual seam data predicate head"
      let args := ty.getAppArgs
      let lv := [Level.param `u,Level.param `w,Level.param `w']
      let hS := mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamRowHOneData.actual_original_second_selected_central_seam_row_HOne_data_on_residue lv) xs
      let hg ← weakGraph xs[47]!
      let goodDecl ← xs[32]!.fvarId!.getDecl
      unless goodDecl.userName == `_hGood do
        throwError "Expected original strong-only _hGood binder at 32, got {goodDecl.userName}"
      let weakWithGood := xs.set! 47 hg
      let weakArgs := weakWithGood.extract 0 32 ++ weakWithGood.extract 33 53
      unless weakArgs.size == 52 do throwError "Expected exact 52 operands for original higher seam caller"
      let hH := mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamHigherZero.actual_original_second_selected_fixed_residue_seam_higher_zero lv) weakArgs
      let t := mkAppN (Lean.mkConst ``BiranII.OriginalCentralHigherJointComparison.SelectedCentralHigherJointComparison us) (args.extract 0 9)
      let p := mkAppN (Lean.mkConst ``BiranII.OriginalCentralHigherJointComparison.actual_native_selected_central_higher_joint_comparison us) (args ++ #[hS,hH])
      return (t,p)

private partial def nativeForallNames (ty : Expr) : List Name :=
  match ty with
  | .forallE n _ b _ => n :: nativeForallNames b
  | .letE _ _ _ b _ => nativeForallNames b
  | .mdata _ b => nativeForallNames b
  | _ => []

set_option maxRecDepth 4096 in
run_cmd do
  let held := ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamRowHOneData.actual_original_second_selected_central_seam_row_HOne_data_on_residue
  let c ← getConstInfo held
  let h ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamHigherZero.actual_original_second_selected_fixed_residue_seam_higher_zero
  unless c.levelParams == [`u,`w,`w'] && h.levelParams == c.levelParams do throwError "Actual original same-alpha cohomology universes differ"
  let strongNames := nativeForallNames c.type
  let weakNames := nativeForallNames h.type
  unless strongNames.length == 53 && weakNames.length == 52 do
    throwError "Original exact strong S4 and weak native seam higher binder counts differ"
  let (t,p) ← liftTermElabM do buildOriginalHigher c.type #[] 0
  unless !t.hasLooseBVars && !p.hasLooseBVars && !t.hasFVar && !p.hasFVar && !t.hasMVar && !p.hasMVar do
    throwError "Original actual higher joint comparison not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedResidueHigherJointComparison.actual_original_second_selected_central_higher_joint_comparison_on_residue
    levelParams := c.levelParams, type := t, value := p })

end BiranII.OriginalSecondSelectedCentralFixedResidueHigherJointComparison
