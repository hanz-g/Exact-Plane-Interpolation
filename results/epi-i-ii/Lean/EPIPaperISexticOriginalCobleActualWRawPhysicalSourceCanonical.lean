import EPIPaperISexticOriginalCobleActualWRawSourceSignedValueLiteral
import EPIPaperISexticOriginalCobleWCanonicalSourceFrameOfSignedValue
/-! Exact raw original W source frame is the canonical actual finite
source frame. Separate genuine signed value and generic frame
injection; only the actual target-open restriction remains here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open BiranII EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeRegularProductPullback EPI.ActualNativePullbackSections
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

private abbrev b := originalCobleDVRSecondWToBinaryGamma K (v K)
private abbrev V₂ (A₀ : D K) := originalCobleActualGammaABinaryPhysicalOpen K A₀
private abbrev L (t : ℕ) := Proj.twistingSheaf (grade K) (-((20*t : ℕ) : ℤ))

theorem original_Coble_actual_W_raw_physical_source_frame_is_canonical (A₀ : D K)
    (hu : IsRegular (u K A₀)) (e : C₀ K A₀ ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A₀ = originalCobleGammaConormalAChart K)
    (r : actualReesIndex (I K A₀)) (t : ℕ) (T : (W K).Opens)
    (hT : T ≤ f K ⁻¹ᵁ T₁ K A₀ r) (hC : T ≤ C K (v K) (z K) c) :
    originalCobleActualWRawPhysicalSourceFrame K A₀ hu r t T hT =
      restrictNativeFrame (A K (v K) t) (homOfLE hC) (sourceFrame K (v K) (z K) t c) := by
  let hT' := hT.trans (original_Coble_actual_W_native_arm_over_GammaA_physical K A₀ r).2
  let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K A₀ e he
  let UZ := Proj.basicOpen (grade K) (coordZ K)
  let sZ := Proj.twistingSheaf.epiThinChartGenerator (-((20*t : ℕ) : ℤ)) (coordZ K) (coordZ_grade K) UZ le_rfl
  have hR := literal_original_Coble_actual_W_raw_source_signed_value K A₀ hu e he r t T hT
  have hRes := actualNativePullSectionLE_restrict_target (b K) (L K t) hZ T hT' sZ
  rw [Proj.twistingSheaf.res_epiThinChartGenerator] at hRes
  exact original_Coble_W_source_frame_is_canonical_of_signed_value K (v K) (z K) t c T hC
    (originalCobleActualWRawPhysicalSourceFrame K A₀ hu r t T hT) (hR.trans hRes)
end EPIPaperISexticProj.E0AlgebraicSpecialization
