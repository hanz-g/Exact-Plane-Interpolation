import EPIPaperISexticOriginalCobleActualExtendingCanonicalFiniteReadbackFunctionWEquationAudit
import EPIPaperISexticOriginalCobleActualExtendingCanonicalFiniteReadbackFunctionRestrictionEquationAudit
import EPIPaperISexticOriginalCobleActualExtendingCanonicalFiniteReadbackFunctionCompositionEquationAudit
import Lean.Meta.Tactic.Delta
import Lean.Elab.Command

/-! The final proposition is constructed from the three separately
kernel-checked and structurally pinned literal equation types.
Its right-hand side is the actual raw finite polynomial readback
on the actual iterated closed restriction of the given original m.
The normal theorem declaration is checked by Lean's kernel. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

private def actualReadbackEquationAt
    (n : Name) (us : List Level) (params : Array Expr) (m : Expr) : MetaM Expr := do
  let p := mkAppN (mkConst n us) params
  let ty ← whnf (← inferType p)
  if ty.isForall then
    return mkApp p m
  else
    let some _ := ty.eq? | throwError "expected a function equation or its pointwise version"
    mkAppM ``congrFun #[p,m]

run_cmd
  liftTermElabM do
    let info ← getConstInfo ``originalCobleActualExtendingCanonicalFiniteReadbackFunction
    let us := info.levelParams.map Level.param
    forallTelescope info.type fun xs ret => do
      unless xs.size == 7 do throwError "wrong original extending coefficient parameters"
      let params := xs.extract 0 6
      let m := xs[6]!
      let lhs := mkAppN (mkConst ``originalCobleActualExtendingCanonicalFiniteReadbackFunction us) xs
      let a := mkAppN (mkConst ``originalCobleActualExtendingToWRestrictionFunction us) params
      let w := mkAppN (mkConst ``originalCobleActualWCanonicalFiniteReadbackFunction us) params
      let ha ← actualReadbackEquationAt ``literal_actual_extending_W_restriction_equation us params m
      let some (_, aL, aR) := (← whnf (← inferType ha)).eq? |
        throwError "missing actual restriction equation"
      unless aL == mkApp a m do throwError "wrong actual restriction lhs"
      let hw ← actualReadbackEquationAt ``literal_actual_W_finite_readback_equation us params aR
      let some (_, wL, raw) := (← whnf (← inferType hw)).eq? |
        throwError "missing actual finite polynomial equation"
      unless wL == mkApp w aR do throwError "wrong raw W coefficient lhs"
      let hc ← actualReadbackEquationAt ``literal_actual_extending_readback_composition_equation us params m
      let some (_, cL, cR) := (← whnf (← inferType hc)).eq? |
        throwError "missing actual readback composition equation"
      unless cL == lhs do throwError "wrong actual extending coefficient lhs"
      let cR' ← deltaExpand cR (· == ``Function.comp)
      unless cR' == mkApp w (mkApp a m) do
        throwError "wrong composition on the actual same representative"
      let h₀ ← mkAppM ``congrArg #[w,ha]
      let h₁ ← mkAppM ``Eq.trans #[hc,h₀]
      let proof ← mkAppM ``Eq.trans #[h₁,hw]
      let lvl ← getLevel ret
      let type ← mkForallFVars xs (mkApp3 (mkConst ``Eq [lvl]) ret lhs raw)
      let value ← mkLambdaFVars xs proof
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_original_Coble_extending_readback_same_actual_finite_cell,
        levelParams := info.levelParams,
        type := type,
        value := value
      })

end EPIPaperISexticProj.E0AlgebraicSpecialization
