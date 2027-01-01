import EPIPaperISexticOriginalCobleActualWRawSourceTriplePullValueLiteral
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open BiranII EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeRegularProductPullback
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A₀ : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A₀
private abbrev C₀ (A₀ : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A₀)
private abbrev j (A₀ : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A₀)
private abbrev I (A₀ : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A₀)
private abbrev T₁ (A₀ : D K) (r : actualReesIndex (I K A₀)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K A₀) r).val
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev i := originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev c : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev M (t : ℕ) := ((originalCobleDVRFirstMarkedExceptionalIdeal K (v K))^t).sheaf
private abbrev N (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev u (A₀ : D K) := originalCobleDVRActualGammaAFrameUnitSection K A₀
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private abbrev U₀ (A₀ : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A₀)
private abbrev g := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev b := originalCobleDVRSecondWToBinaryGamma K (v K)
private abbrev V₁ (A₀ : D K) := a K ⁻¹ᵁ (U₀ K A₀).val
private abbrev V₂ (A₀ : D K) := originalCobleActualGammaABinaryPhysicalOpen K A₀
private abbrev L (t : ℕ) := Proj.twistingSheaf (grade K) (-((20*t : ℕ) : ℤ))


/-! Read that very same raw section through the actual fixed old Γ comparison. -/
set_option linter.defProp false in
def original_Coble_actual_W_raw_source_old_Gamma_value
    (A₀ : D K) (hu : IsRegular (u K A₀))
    (r : actualReesIndex (I K A₀)) (t : ℕ) (T : (W K).Opens)
    (hT : T≤f K ⁻¹ᵁ T₁ K A₀ r) :=
  let V := T₁ K A₀ r
  let V₀ := i K ⁻¹ᵁ V
  let hT₀ := original_Coble_actual_W_raw_source_intermediate_preimage K A₀ r T hT
  let hU := original_Coble_second_principal_chart_over_actual_first_affine K (v K) (U K A₀) r
  let hΓ := hT.trans (original_Coble_actual_W_native_arm_over_GammaA_physical K A₀ r).1
  let E := originalCobleDVRSecondWSourceIso_from_Gamma K (v K) t
  let h₁ := literal_original_Coble_actual_W_raw_source_triple_pull_value K A₀ hu r t T hT
  let h₂ := original_Coble_actual_W_source_native_old_Gamma_generator K A₀ hu t V V₀ T hU le_rfl hT₀ hΓ
  (congrArg (E.hom.app T).hom h₁).trans h₂

end EPIPaperISexticProj.E0AlgebraicSpecialization
