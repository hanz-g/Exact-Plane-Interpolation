import BiranIIOriginalSecondSelectedCentralVerticalGammaHOneDefect
import Lean.Elab.Command
import Lean.Meta.AppBuilder

namespace BiranII.OriginalSecondSelectedCentralVerticalGammaHOneFiniteProjection
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

/-- The actual per-index finite component conclusion, retaining all native
    geometric hypotheses and every chosen residue/chart/line witness of the
    already checked original gamma theorem. Project only its finite conjunct. -/
private partial def projectFinite (rigid : Name) (d : DefinitionVal)
    (ty proof : Expr) : Option (Expr × Expr) := do
  match ty with
  | .forallE n a b bi =>
      let (t,p) ← projectFinite rigid d b (.app (proof.liftLooseBVars 0 1) (.bvar 0))
      pure (.forallE n a t bi, .lam n a p bi)
  | .letE n a v b nd =>
      let (t,p) ← projectFinite rigid d b (proof.liftLooseBVars 0 1)
      pure (.letE n a v t nd, .letE n a v p nd)
  | .mdata _ b => projectFinite rigid d b proof
  | _ =>
      if ty.isAppOfArity rigid 10 then
        let .const _ us := ty.getAppFn | none
        projectFinite rigid d ((d.value.instantiateLevelParams d.levelParams us).beta ty.getAppArgs) proof
      else
        unless ty.isAppOfArity ``And 2 do none
        let a := ty.getAppArgs
        unless a[1]!.isAppOfArity ``And 2 do none
        let b := a[1]!.getAppArgs
        unless b[0]!.getAppFn.isConstOf ``Module.Finite do none
        let pr := mkApp3 (Lean.mkConst ``And.right) a[0]! a[1]! proof
        pure (b[0]!, mkApp3 (Lean.mkConst ``And.left) b[0]! b[1]! pr)

set_option maxRecDepth 4096 in
run_cmd do
  let held := ``BiranII.OriginalSecondSelectedCentralVerticalGammaHOneDefect.actual_original_selected_central_vertical_gamma_HOne_defect
  let rigid := ``BiranII.NativeSelectedComponentGammaHOneDefect.SelectedComponentGammaHOneResult
  let c ← getConstInfo held
  let .defnInfo d ← getConstInfo rigid | throwError "Expected exact actual native per-mark gamma predicate"
  let some (t,p) := projectFinite rigid d c.type (Lean.mkConst held (c.levelParams.map Level.param))
    | throwError "Expected full original per-mark telescope ending in raw finite conjunct"
  unless !t.hasLooseBVars && !p.hasLooseBVars && !t.hasFVar && !p.hasFVar && !t.hasMVar && !p.hasMVar do
    throwError "Projected actual per-mark result is not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralVerticalGammaHOneFiniteProjection.actual_original_selected_central_vertical_gamma_HOne_finite
    levelParams := c.levelParams, type := t, value := p })

end BiranII.OriginalSecondSelectedCentralVerticalGammaHOneFiniteProjection
