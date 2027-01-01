import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapRatioElementData

/-! Read the original old scalar and ambient coordinate as categorical
maps on the same native overlap. The element DATA was built from
exactly these maps and the very same rees ratio. No large dependent
application is unfolded in either identity. -/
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
private abbrev f := originalCobleDVRSecondGlobalWToSecond
private abbrev H (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

theorem original_Coble_W_ratio_ambient_map_is_original_coordinate_map
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    ambientTopCoefficient (j K v U t s) =
      (originalCobleDVRSecondGlobalAmbientNativeOverlapCoordinates K v U t s).inv ≫ (H K v U t s).topIso.inv := rfl

theorem original_Coble_W_ratio_closed_map_is_actual_original_scalar_map
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    (morphismRestrict (f K v) (H K v U t s)).appTop =
      CommRingCat.ofHom (originalCobleDVRSecondWTargetOverlapScalarMap K v U t s) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
