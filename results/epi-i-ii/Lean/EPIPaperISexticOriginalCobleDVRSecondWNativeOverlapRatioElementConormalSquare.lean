import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapRatioElementData
import EPIPaperICobleSecondNativeExceptionalConormalPowerScale

/-! Horizontal conormal scaling of the literal fixed actual ratio
element, without expanding the closed and ambient map aliases. -/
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
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

theorem original_Coble_W_ratio_element_read_conormal_square
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U))
    (y : Γ(F K v,U.val)) (hy : s.val-y^2*t.val ∈ (I K v U)^2) :
    let D := originalCobleWNativeOverlapRatioElementData K v U t s
    originalCobleWNativeOverlapRead K v U t s D.closed =
      (nativeExceptionalOverviewCoefficient (I K v U) t s y)^2 :=
  (originalCobleWNativeOverlapRatioElementData K v U t s).read_eq.trans
    ((nativeExceptionalOverlap_ratio_eq_of_conormal_scale (I K v U) t s (y^2) hy).trans
      (map_pow (nativeExceptionalOverviewCoefficient (I K v U) t s) y 2))

end EPIPaperISexticProj.E0AlgebraicSpecialization
