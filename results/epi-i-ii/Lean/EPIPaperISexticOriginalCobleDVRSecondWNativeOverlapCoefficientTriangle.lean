import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapCoordinateData
import EPIActualAffineOpenPullbackCoordinateMap

/-! Same literal ratio as before, specialized through a fixed
categorical coefficient map rather than expanding a dependent chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualOpenRangeCoefficient EPI.ActualAffineOpenPullbackCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev R (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  reesOverlap (I K v U) t s
private abbrev Q (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  R K v U t s ⧸ nativeExceptionalOverlapIdeal (I K v U) t s
private abbrev j := originalCobleDVRSecondGlobalAmbientNativeOverlap
private abbrev w := originalCobleDVRSecondWNativeOverlapToW
private abbrev f := originalCobleDVRSecondGlobalWToSecond
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

/-- The actual ambient structural map, the actual W pullback, and the
literal native quotient form one commuting ring-map triangle. -/
theorem original_Coble_W_native_overlap_coefficient_triangle
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    ambientTopCoefficient (j K v U t s) ≫
      (morphismRestrict (f K v) (j K v U t s).opensRange).appTop ≫
        originalCobleWNativeOverlapRead K v U t s =
      originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s :=
  ambientTopCoefficient_pullback_read
    (j K v U t s) (w K v U t s) (f K v)
    (originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s)
    (originalCobleWNativeOverlapCoordinateData K v U t s)

end EPIPaperISexticProj.E0AlgebraicSpecialization
