import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapCartesian
import EPIActualAffineOpenPullbackCoordinateData
import EPIPaperISexticOriginalCobleDVRSecondWTargetOverlapScalar

/-! Specialize the exact affine chart comparison to the real original
W native quotient overlap without re-elaborating its existential. -/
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
private abbrev H (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
private abbrev V (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  f K v ⁻¹ᵁ H K v U t s

attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

abbrev originalCobleDVRSecondWNativeOverlapQuotientMap
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    CommRingCat.of (R K v U t s) ⟶ CommRingCat.of (Q K v U t s) :=
  CommRingCat.ofHom (Ideal.Quotient.mk (nativeExceptionalOverlapIdeal (I K v U) t s))

abbrev OriginalCobleWNativeOverlapCoordinateData
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  ActualAffineOpenPullbackCoordinateData (j K v U t s) (w K v U t s) (f K v)
    (originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s)

def originalCobleWNativeOverlapCoordinateData
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    OriginalCobleWNativeOverlapCoordinateData K v U t s :=
  actualAffineOpenPullbackCoordinateData_of_square (j K v U t s) (w K v U t s) (f K v)
    (originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s)
    (originalCobleDVRSecondW_nativeOverlap_cartesian K v U t s)

abbrev originalCobleWNativeOverlapRead
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    Γ((V K v U t s).toScheme,⊤) ⟶ CommRingCat.of (Q K v U t s) :=
  ActualAffineOpenPullbackCoordinateData.read (j K v U t s) (w K v U t s) (f K v)
    (originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s)
    (originalCobleWNativeOverlapCoordinateData K v U t s)

end EPIPaperISexticProj.E0AlgebraicSpecialization
