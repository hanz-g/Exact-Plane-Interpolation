import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapRatioElementConormalSquare

/-! The actual native ratio of two literal same-axis rows agreeing
modulo the square of the same centre ideal is one on the original
closed overlap. This is coefficient equality before frame gluing,
not an inference from equality of projective maps. -/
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
private abbrev T (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalWToSecond K v ⁻¹ᵁ originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

theorem original_Coble_W_native_ratio_element_same_axis_one
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U))
    (h : s.val-t.val ∈ (I K v U)^2) :
    (originalCobleWNativeOverlapRatioElementData K v U t s).closed =
      (1 : Γ((T K v U t s).toScheme,⊤)) := by
  let D := originalCobleWNativeOverlapRatioElementData K v U t s
  let read := originalCobleWNativeOverlapRead K v U t s
  have h' : s.val-(1 : Γ(F K v,U.val))*t.val ∈ (I K v U)^2 := by
    simpa only [one_mul] using h
  have hD : read D.closed = 1 := D.read_eq.trans
    ((nativeExceptionalOverlap_ratio_eq_of_conormal_scale (I K v U) t s 1 h').trans
      (map_one (nativeExceptionalOverviewCoefficient (I K v U) t s)))
  have hInj : Function.Injective read.hom :=
    (originalCobleWNativeOverlapCoordinateData K v U t s).read_injective
      (originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s)
      (originalCobleDVRSecondWNativeOverlapToW K v U t s)
      (originalCobleDVRSecondGlobalWToSecond K v)
      (originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s)
  exact hInj (hD.trans (map_one read.hom).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
