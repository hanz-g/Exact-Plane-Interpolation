import EPIPaperISexticOriginalCobleActualNamedFiniteReadbackBoxWeight
import EPIPaperISexticOriginalCobleActualExtendingCanonicalFiniteReadbackFunctionLiteral
import Lean.Util.FindExpr
import Lean.Util.ReplaceExpr
import Lean.Elab.Command
/-! Independently checked literal predicate transport along the
actual held raw readback equality. The exact original degree/mark
operands are checked separately before the normal theorem is
kernel-checked. No re-elaboration of an entire geometric frame. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.ProductTwistCoefficientBox EPIPaperI.CobleWBranchSeries
set_option autoImplicit false
set_option maxRecDepth 4096

private def transportReadbackPredicate (oldProp : Expr) (oldRead : Expr)
    (named : Expr) (rawTy : Expr) (hEq : Expr) (held : Expr) : MetaM (Expr × Expr) := do
  let predicate ← withLocalDeclD `p rawTy fun p =>
    mkLambdaFVars #[p] (Lean.Expr.replace (fun x => if x == oldRead then some p else none) oldProp)
  let newProp := Lean.Expr.replace (fun x => if x == oldRead then some named else none) oldProp
  let some (_,_,expectedRaw) := (← whnf (← inferType hEq)).eq? |
    throwError "expected exact actual readback equation"
  let u ← getLevel rawTy
  let hc := mkAppN (mkConst ``congrArg [u,.succ .zero])
    #[rawTy,mkSort .zero,named,expectedRaw,predicate,hEq]
  let proof := mkAppN (mkConst ``Eq.mpr [.zero]) #[newProp,oldProp,hc,held]
  pure (newProp,proof)


run_cmd
  liftTermElabM do
    let info ← getConstInfo ``original_Coble_actual_named_extending_readback_weight
    let us := info.levelParams.map Level.param
    forallTelescope info.type fun xs prop => do
      unless xs.size == 8 do throwError "wrong same original extending Hom/branch telescope"
      let m := xs[6]!
      let i := xs[7]!
      let he := mkAppN (mkConst ``literal_original_Coble_extending_readback_same_actual_finite_cell us) (xs.extract 0 7)
      let some (rawTy,named,_) := (← whnf (← inferType he)).eq? |
        throwError "missing exact original extending-to-W readback equality"
      unless named.getAppFn.isConstOf ``originalCobleActualExtendingCanonicalFiniteReadbackFunction &&
          named.getAppArgs.back! == m do throwError "wrong named original extending coefficient"
      let some rawMap := Lean.Expr.find? (fun x =>
        x.getAppFn.isConstOf ``originalCobleActualWPolynomialReadback && x.getAppNumArgs == 8) prop |
        throwError "missing actual raw W finite-cell coefficient"
      let ra := rawMap.getAppArgs
      let b := prop.getAppArgs.back!
      let raw := b.getAppArgs.back!
      unless ra[0]! == xs[0]! && ra[5]! == xs[4]! && ra[6]! == xs[5]! &&
          (Lean.Expr.find? (fun y => y == rawMap) raw).isSome &&
          m.occurs raw.getAppArgs.back! do throwError "wrong actual original raw element"
      let some bMap := Lean.Expr.find? (fun x =>
        x.getAppFn.isConstOf ``branchSeriesMap && x.getAppNumArgs == 3) b |
        throwError "missing actual branch series readback"
      let ba := bMap.getAppArgs
      unless ba[2]!.getAppFn.isConstOf ``originalCobleEulerAllBranchParameter &&
          ba[2]!.getAppArgs.back! == i do
        throwError "wrong original twenty ordered branch labels or polynomial argument"
      unless prop.getAppFn.isConstOf ``Dvd.dvd do throwError "missing literal weighted divisibility"
      let lhs := prop.getAppArgs[prop.getAppNumArgs-2]!
      unless lhs.getAppFn.isConstOf ``HPow.hPow && lhs.getAppArgs.back! == xs[5]! do
        throwError "wrong literal original weight t"
      let held := mkAppN (mkConst ``original_Coble_actual_named_extending_readback_weight us) xs
      let (newProp,proof) ← transportReadbackPredicate prop raw named rawTy he held
      let type ← mkForallFVars xs newProp
      let value ← mkLambdaFVars xs proof
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_actual_named_extending_readback_weight,
        levelParams := info.levelParams,
        type := type,
        value := value
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization
