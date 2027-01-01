import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapCoefficientTriangle
import EPIActualAffineOpenPullbackElementData

/-! The original native ratio is the fixed actual element in the
already-certified quotient overlap triangle. No separate huge
dependent evaluation theorem is re-elaborated. -/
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
private abbrev R (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) := reesOverlap (I K v U) t s
private abbrev j := originalCobleDVRSecondGlobalAmbientNativeOverlap
private abbrev w := originalCobleDVRSecondWNativeOverlapToW
private abbrev f := originalCobleDVRSecondGlobalWToSecond
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

def originalCobleWNativeOverlapRatioElement (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    R K v U t s := reesOverlapLeftRing (I K v U) t s (reesChartRatio (I K v U) t s)

abbrev OriginalCobleWNativeOverlapRatioElementData (U : (F K v).affineOpens)
    (t s : actualReesIndex (I K v U)) :=
  ActualAffineOpenPullbackElementData (j K v U t s) (w K v U t s) (f K v)
    (originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s)
    (originalCobleWNativeOverlapCoordinateData K v U t s)
    (originalCobleWNativeOverlapRatioElement K v U t s)

def originalCobleWNativeOverlapRatioElementData (U : (F K v).affineOpens)
    (t s : actualReesIndex (I K v U)) : OriginalCobleWNativeOverlapRatioElementData K v U t s :=
  actualAffineOpenPullbackElementData_of_triangle (j K v U t s) (w K v U t s) (f K v)
    (originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s)
    (originalCobleWNativeOverlapCoordinateData K v U t s)
    (original_Coble_W_native_overlap_coefficient_triangle K v U t s)
    (originalCobleWNativeOverlapRatioElement K v U t s)

end EPIPaperISexticProj.E0AlgebraicSpecialization
