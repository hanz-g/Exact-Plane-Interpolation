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

private def actualReadbackEquationAt
    (n : Name) (us : List Level) (params : Array Expr) (m : Expr) : MetaM Expr := do
  let p := mkAppN (mkConst n us) params
  let ty ← whnf (← inferType p)
  if ty.isForall then
    return mkApp p m
  else
    let some _ := ty.eq? | throwError "expected exact actual readback equation"
    mkAppM ``congrFun #[p,m]

private def checkedActualQ (d : Nat) : Nat := d/6

run_cmd
  liftTermElabM do
    let info ← getConstInfo ``original_Coble_actual_named_finite_readback_box
    let us := info.levelParams.map Level.param
    forallTelescope info.type fun xs prop => do
      unless xs.size == 9 do throwError "wrong actual original box/Hom hypothesis telescope"
      let m := xs[8]!
      let d := xs[4]!
      let t := xs[5]!
      let h := xs[6]!
      let he ← actualReadbackEquationAt ``literal_actual_W_finite_readback_equation us (xs.extract 0 6) m
      let some (rawTy,named,_) := (← whnf (← inferType he)).eq? |
        throwError "missing exact actual whole finite-cell readback equality"
      unless named.getAppFn.isConstOf ``originalCobleActualWCanonicalFiniteReadbackFunction &&
          named.getAppArgs.back! == m do throwError "wrong named actual W coefficient"
      let some rawMap := Lean.Expr.find? (fun x =>
        x.getAppFn.isConstOf ``originalCobleActualWPolynomialReadback && x.getAppNumArgs == 8) prop |
        throwError "missing actual original raw polynomial coefficient in positive box"
      let ra := rawMap.getAppArgs
      let some raw := Lean.Expr.find? (fun x =>
        x.isApp && x.getAppArgs.back! == m &&
          (Lean.Expr.find? (fun y => y == rawMap) x).isSome) prop |
        throwError "missing actual applied linear coefficient map"
      unless ra[0]! == xs[0]! && ra[5]! == d && ra[6]! == t do
        throwError "wrong actual original field, degrees or Hom"
      let some box := Lean.Expr.find? (fun x =>
        x.getAppFn.isConstOf ``coefficientBox && x.getAppNumArgs == 4) prop |
        throwError "not the literal rectangular coefficient bound"
      let ba := box.getAppArgs
      unless prop.getAppFn.isConstOf ``Membership.mem && ba[0]! == xs[0]! &&
          ba[2]! == h && (← isDefEq ba[3]! (mkApp (mkConst ``checkedActualQ) d)) do
        throwError "wrong same K/h/q coefficient box"
      let held := mkAppN (mkConst ``original_Coble_actual_named_finite_readback_box us) xs
      let (newProp,proof) ← transportReadbackPredicate prop raw named rawTy he held
      let type ← mkForallFVars xs newProp
      let value ← mkLambdaFVars xs proof
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_actual_named_finite_readback_box,
        levelParams := info.levelParams,
        type := type,
        value := value
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization
