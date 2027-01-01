import EPIPaperISexticOriginalCobleDVRSecondPhysicalPrincipalContainments
import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeExtendingProductOverlap
import EPIActualOpenNativeCofinalExceptionalFrames

/-! On each actual second principal open, pull the actual first product
frame back through the true projection. The included target frame is
then constructed with the actual native W ideal-power generator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev M (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K v d q
private abbrev L (d q : ℕ) := originalCobleDVRFirstMarkedPlaneTwist K v d (2*q)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def original_Coble_native_second_raw_ambient_frame
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (d q : ℕ)
    (e : O U.val.toScheme ≅ (L K v d q).restrict U.val.ι) :
    O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι :=
  restrictNativeFrame (M K v d q)
    (homOfLE (original_Coble_second_principal_chart_over_actual_first_affine K v U t))
    (pullbackOpenFrame (originalCobleDVRSecondGlobalProjection K v) U.val (L K v d q) e)

def original_Coble_native_second_raw_target_section
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (hD : IsDomain Γ(F K v,U.val)) (d q : ℕ)
    (e : O U.val.toScheme ≅ (L K v d q).restrict U.val.ι) :
    OriginalCobleNativeExtendingProductSection K v U t d q
      (original_Coble_native_second_raw_ambient_frame K v U t d q e) :=
  originalCobleDVRSecondNativeExtendingProductSection K v U t hD d q
    (original_Coble_native_second_raw_ambient_frame K v U t d q e)

end EPIPaperISexticProj.E0AlgebraicSpecialization
