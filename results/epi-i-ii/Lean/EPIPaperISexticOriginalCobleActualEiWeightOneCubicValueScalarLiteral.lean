import EPIPaperISexticOriginalCobleActualEiWeightOneCubicValue
import Lean.Meta.Tactic.Delta
import Lean.Util.FindExpr
import Lean.Util.FoldConsts
import Lean.Elab.Command

/-! Independent literal audit of one projection of the SAME actual
cubic calibration unit. The full original binder telescope and
proof are taken from the kernel-checked held theorem, avoiding
re-elaboration of two giant dependent geometry expressions. The
expected literal operands below are checked separately. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

private def expandAuditLocalNames (e : Expr) : CoreM Expr :=
  deltaExpand e (fun n => Lean.isPrivateName n &&
    ([`EPIPaperISexticProj.E0AlgebraicSpecialization.v, `EPIPaperISexticProj.E0AlgebraicSpecialization.A₀, `EPIPaperISexticProj.E0AlgebraicSpecialization.Q, `EPIPaperISexticProj.E0AlgebraicSpecialization.U, `EPIPaperISexticProj.E0AlgebraicSpecialization.S, `EPIPaperISexticProj.E0AlgebraicSpecialization.Y, `EPIPaperISexticProj.E0AlgebraicSpecialization.E, `EPIPaperISexticProj.E0AlgebraicSpecialization.p, `EPIPaperISexticProj.E0AlgebraicSpecialization.j, `EPIPaperISexticProj.E0AlgebraicSpecialization.π, `EPIPaperISexticProj.E0AlgebraicSpecialization.Z, `EPIPaperISexticProj.E0AlgebraicSpecialization.z, `EPIPaperISexticProj.E0AlgebraicSpecialization.D, `EPIPaperISexticProj.E0AlgebraicSpecialization.J, `EPIPaperISexticProj.E0AlgebraicSpecialization.G, `EPIPaperISexticProj.E0AlgebraicSpecialization.C, `EPIPaperISexticProj.E0AlgebraicSpecialization.T, `EPIPaperISexticProj.E0AlgebraicSpecialization.u, `EPIPaperISexticProj.E0AlgebraicSpecialization.α, `EPIPaperISexticProj.E0AlgebraicSpecialization.I, `EPIPaperISexticProj.E0AlgebraicSpecialization.R₀, `EPIPaperISexticProj.E0AlgebraicSpecialization.g₀, `EPIPaperISexticProj.E0AlgebraicSpecialization.O, `EPIPaperISexticProj.E0AlgebraicSpecialization.N, `EPIPaperISexticProj.E0AlgebraicSpecialization.J₂, `EPIPaperISexticProj.E0AlgebraicSpecialization.f] : List Name).contains (Lean.privateToUserName n))

private def containsConstant (e : Expr) (n : Name) : Bool :=
  e.getUsedConstantsAsSet.contains n

private def auditValue (e : Expr) : MetaM Expr := do
  let info ← getFVarLocalDecl e
  let some val := info.value? (allowNondep := true) |
    throwError "expected literal named local frame operand"
  pure val

private def checkedTelescopeNames (ls : Array Expr) : MetaM Unit := do
  let names ← ls.mapM (fun x => return (← getFVarLocalDecl x).userName.toString)
  unless names == #["V","W","hP","M₀","M₁","b₀","b₁","e₀"] do
    throwError "wrong actual literal chart/frame operands"


open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private def checkedCubicXzero : Fin 3 := 0
private noncomputable abbrev checkedOriginalChosenAlphaSection (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] :=
  originalCobleDVRActualGammaAFrameUnitSection K (originalCobleDVRActualEulerChosenFrame K)
    (originalCobleDVRActualEulerChosenFrame K).α

run_cmd
  liftTermElabM do
    let info ← getConstInfo ``original_coble_actual_Ei_weight_one_calibrated_cubic_value
    let us := info.levelParams.map Level.param
    forallTelescope info.type fun xs ret => do
      unless xs.size == 25 do throwError "wrong actual original hypothesis telescope"
      letTelescope ret fun ls concl => do
        checkedTelescopeNames ls
        unless concl.getAppFn.isConstOf ``Exists && concl.getAppNumArgs == 2 do
          throwError "not the same existential actual old calibration unit"
        let ex := concl.getAppArgs
        unless ex[0]!.getAppFn.isConstOf ``Units && ls[0]!.occurs ex[0]! do
          throwError "calibration unit not in the old cofinal ring"
        lambdaTelescope ex[1]! fun bs body => do
          unless bs.size == 1 && body.getAppFn.isConstOf ``And && body.getAppNumArgs == 2 do
            throwError "not a single unit shared by two exact equalities"
          let some (_, lhs, rhs) := body.getAppArgs[0]!.eq? |
            throwError "missing actual unit value equality"
          unless bs[0]!.occurs lhs && rhs.getAppFn.isConstOf ``HMul.hMul do
            throwError "wrong unit or product structure"
          let ar := rhs.getAppArgs
          let aTerm := ar[ar.size-2]!
          let aSec := aTerm.getAppArgs.back!.getAppArgs.back!
          let expectedAlpha := mkAppN (mkConst ``checkedOriginalChosenAlphaSection us) (xs.extract 0 4)
          unless (← isDefEq aSec expectedAlpha) do
            throwError "not the chosen actual alpha section"
          let alpha ← expandAuditLocalNames aTerm
          unless containsConstant alpha ``originalCobleDVRSecondActualOldAmbientInclusion &&
              containsConstant alpha ``originalCobleDVRSecondGlobalProjection &&
              xs[17]!.occurs alpha && xs[19]!.occurs alpha do
            throwError "wrong actual cofinal old restriction of alpha"
          let sq := ar.back!
          unless sq.getAppFn.isConstOf ``HPow.hPow do
            throwError "missing cubic square"
          let pa := sq.getAppArgs
          unless (← isDefEq pa.back! (mkNatLit 2)) do throwError "cubic exponent is not two"
          let cub := pa[pa.size-2]!
          unless cub.getAppFn.isConstOf ``originalCobleOldPulledCubicCoefficient do
            throwError "not the actual pulled original cubic"
          let cs := cub.getAppArgs
          unless cs[cs.size-4]! == xs[5]! &&
              cs[cs.size-2]! == ls[0]! && cs.back! == ls[2]! do
            throwError "wrong cubic, old cofinal open, or actual plane inclusion"
          unless (← isDefEq cs[cs.size-3]! (mkConst ``checkedCubicXzero)) do
            throwError "the pulled cubic is not in literal X0 chart"
      let held := mkAppN (mkConst ``original_coble_actual_Ei_weight_one_calibrated_cubic_value us) xs
      let ga := (← whnf ret).getAppArgs
      let lvl ← getLevel ga[0]!
      let b := mkApp3 (mkConst ``Classical.choose [lvl]) ga[0]! ga[1]! held
      let pair := mkApp3 (mkConst ``Classical.choose_spec [lvl]) ga[0]! ga[1]! held
      let conj ← whnf (ga[1]!.beta #[b])
      unless conj.getAppFn.isConstOf ``And do throwError "wrong actual same-unit conjunction"
      let aa := conj.getAppArgs
      let proof := mkApp3 (mkConst ``And.left) aa[0]! aa[1]! pair
      let type ← mkForallFVars xs aa[0]!
      let value ← mkLambdaFVars xs proof
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_actual_Ei_weight_one_calibrated_cubic_value_same_unit_scalar,
        levelParams := info.levelParams,
        type := type,
        value := value
      })

end EPIPaperISexticProj.E0AlgebraicSpecialization
