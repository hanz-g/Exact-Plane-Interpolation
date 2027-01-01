import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapRatioElementMapIdentities
import EPIActualAffineOpenPullbackElementMapEvaluation

/-! Only instantiate the strict generic two-map evaluation with the
exact original maps, original fixed b, and original W. No rewriting
or unfolding of the dependent map proof occurs here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenPullbackCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev j := originalCobleDVRSecondGlobalAmbientNativeOverlap
private abbrev w := originalCobleDVRSecondWNativeOverlapToW
private abbrev f := originalCobleDVRSecondGlobalWToSecond
private abbrev H (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion


set_option maxRecDepth 1600 in
theorem original_Coble_W_native_ratio_element_uses_original_scalar
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    let D := originalCobleWNativeOverlapRatioElementData K v U t s
    D.closed = originalCobleDVRSecondWTargetOverlapScalarMap K v U t s
      (originalCobleDVRSecondWTargetOverlapAmbientRatio K v U t s) :=
  (originalCobleWNativeOverlapRatioElementData K v U t s).closed_eq_of_fixed_coordinate_maps
    (j K v U t s) (w K v U t s) (f K v)
    (originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s)
    ((originalCobleDVRSecondGlobalAmbientNativeOverlapCoordinates K v U t s).inv ≫ (H K v U t s).topIso.inv)
    (CommRingCat.ofHom (originalCobleDVRSecondWTargetOverlapScalarMap K v U t s))
    (original_Coble_W_ratio_ambient_map_is_original_coordinate_map K v U t s)
    (original_Coble_W_ratio_closed_map_is_actual_original_scalar_map K v U t s)

end EPIPaperISexticProj.E0AlgebraicSpecialization
