import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalFrameSchema
import Lean.Elab.Command
import Lean.Meta.AppBuilder
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeLaurentChartReadback
open BiranII EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev l (i : Fin 10) := pullback.fst (p₀ K) (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev N := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K (v K) i

private abbrev u₀ := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K)
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev I := (originalCobleDVRSecondCenter K (v K)).ideal (U K)
private abbrev R₀ := CommRingCat.of (actualReesChart (I K) (Q K).s)
private abbrev g₀ := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K) (Q K).s

/-! Only the native source operands for the actual prescribed old chart.
No unknown scalar or frame identity is added. -/
theorem original_coble_actual_Ei_physical_normal_first_open
    (i : Fin 10) (r : C K i) (hT : r.A.val≤(T K).val) :
    r.A.val≤(π K) ⁻¹ᵁ (U K).val :=
  hT.trans (original_Coble_actual_GammaA_corrected_g_over_first_open K (A₀ K) (Q K))

theorem original_coble_actual_Ei_physical_normal_radius_trace
    (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10)
    (r : C K i) (hT : r.A.val≤(T K).val)
    (hr : r.radius=(S₂ K).presheaf.map (homOfLE hT).op G.radius) :
    r.radius=(π K).appLE (U K).val r.A.val
      (original_coble_actual_Ei_physical_normal_first_open K i r hT) (u₀ K) :=
  original_coble_actual_GammaA_cofinal_radius_is_first_pullback K (A₀ K) (Q K) G.radius
    (fun h => (G.native_read h).1) i r hT hr

theorem original_coble_actual_Ei_physical_normal_old_read
    (G : OriginalCobleActualEulerPhysicalCommonData K) :
    ∀ h : (⊤ : (Spec (R₀ K)).Opens)≤(g₀ K)⁻¹ᵁ (T K).val,
      (Scheme.ΓSpecIso (R₀ K)).hom ((g₀ K).appLE (T K).val ⊤ h G.oldEquation) =
        reesChartRatio (I K) (Q K).s (Q K).t :=
  fun h => (G.native_read h).2

def OriginalCobleActualEiPhysicalNormalLocalProofGoal : Prop :=
  ∀ (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
    (r : C K i) (hT : r.A.val≤(T K).val)
    (_hOld : j K ⁻¹ᵁ r.A.val≤originalCobleOldEiCubicContactNeighbourhood K i F.c)
    (_hr : r.radius=(S₂ K).presheaf.map (homOfLE hT).op G.radius)
    (_hw : r.oldEquation=(S₂ K).presheaf.map (homOfLE hT).op G.oldEquation),
    OriginalCobleActualEiPhysicalNormalLocalFrameAssertion K i F r hT

end EPIPaperISexticProj.E0AlgebraicSpecialization
end

open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

/-- Recover the checked original input telescope without re-elaborating
the large native ambient frame expressions. This is only an expression
builder. Every dependent theorem constructed with it is kernel checked. -/
def withActualEiPhysicalNormalLocalGoal
    (k : List Level → Array Expr → Expr → MetaM Unit) : MetaM Unit := do
  let info ← getConstInfo ``OriginalCobleActualEiPhysicalNormalLocalProofGoal
  let us := info.levelParams.map Level.param
  forallTelescope info.type fun ps _ => do
    unless ps.size == 4 do throwError "wrong actual field telescope"
    let rest ← whnf (mkAppN (mkConst ``OriginalCobleActualEiPhysicalNormalLocalProofGoal us) ps)
    forallTelescope rest fun as goal => do
      let xs := ps ++ as
      unless xs.size == 12 do throwError "wrong actual local cofinal chart telescope"
      k us xs goal

/-- The literal 25 arguments of the held true weight-one comparison.
Only already checked native radius/open/readback theorems occur here. -/
def actualEiPhysicalNormalLocalHeldArgs
    (us : List Level) (xs : Array Expr) : MetaM (Array Expr) := do
  unless xs.size == 12 do throwError "wrong actual local operand telescope"
  let ps := xs.extract 0 4
  let G := xs[4]!
  let i := xs[5]!
  let F := xs[6]!
  let r := xs[7]!
  let hT := xs[8]!
  let hOld := xs[9]!
  let hr := xs[10]!
  let hw := xs[11]!
  let first := mkAppN (mkConst ``original_coble_actual_Ei_physical_normal_first_open us) (ps ++ #[i,r,hT])
  let radius := mkAppN (mkConst ``original_coble_actual_Ei_physical_normal_radius_trace us) (ps ++ #[G,i,r,hT,hr])
  let oldRead := mkAppN (mkConst ``original_coble_actual_Ei_physical_normal_old_read us) (ps ++ #[G])
  let oldEq ← mkProjection G `oldEquation
  let names : Array Name := #[`c,`a,`ha,`cubicFrame,`cubic_inclusion,`F,`eτ,`eNorm,`tau_read,`normal_trace,`radiusIso,`radius_same_inclusion]
  let fs ← names.mapM (fun n => mkProjection F n)
  let args := ps ++ #[i] ++ fs ++ #[r,hT,first,hOld,oldEq,oldRead,hw,radius]
  unless args.size == 25 do throwError "wrong held weight-one operand count"
  pure args

/-- The single witness of precisely the old held calibrated comparison,
with its two conjunction operands. -/
def actualEiPhysicalNormalLocalHeldUnit (us : List Level) (args : Array Expr) :
    MetaM (Expr × Array Expr) := do
  let info ← getConstInfo ``original_coble_actual_Ei_weight_one_calibrated_cubic_value
  unless info.levelParams.length == us.length && args.size == 25 do
    throwError "wrong held calibration telescope"
  let ty ← instantiateForall (info.instantiateTypeLevelParams us) args
  let ex ← whnf ty
  unless ex.getAppFn.isConstOf ``Exists && ex.getAppNumArgs == 2 do
    throwError "wrong actual unit existential"
  let es := ex.getAppArgs
  let lvl ← getLevel es[0]!
  let h := mkAppN (mkConst ``original_coble_actual_Ei_weight_one_calibrated_cubic_value us) args
  let b := mkApp3 (mkConst ``Classical.choose [lvl]) es[0]! es[1]! h
  let c ← whnf (es[1]!.beta #[b])
  unless c.getAppFn.isConstOf ``And && c.getAppNumArgs == 2 do
    throwError "wrong same-unit scalar and frame equations"
  pure (b,c.getAppArgs)

end EPIPaperISexticProj.E0AlgebraicSpecialization
