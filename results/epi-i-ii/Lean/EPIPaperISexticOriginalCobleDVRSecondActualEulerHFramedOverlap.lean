import EPIPaperISexticOriginalCobleDVRSecondActualEulerHSourceFrameAccessor
import EPIPaperISexticOriginalCobleDVRSecondActualEulerHTargetFrameAccessor

/-! Reassemble the exact original H record from independently
certified actual base and source/target accessor types. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback EPI.ActualAffineChartGlobalCoordinates
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev p_z := originalCobleDVRSecondActualEulerProjection K
private abbrev H := originalActualEulerHOpen K
private abbrev V := originalActualEulerVOpen K
private abbrev p₀ := originalActualEulerP00.{u}
private abbrev pYInf := originalActualEulerPYInfinity.{u}
private abbrev pZInf := originalActualEulerPZInfinity.{u}
private abbrev P (d t : ℕ) (b : TargetFrames K (v K) (p_z K) d) (s : Cell.{u}) :=
  originalCobleDVRSecondActualEulerFramedPolynomialCell K d t b s


def originalCobleActualEulerHorizontalFramedOverlap
    (d t h : ℕ)
    (b : TargetFrames K (v K) (p_z K) d)
    (hb : OriginalCobleWCanonicalEulerTargetTransitions b)
    (degree : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)) :
    OriginalCobleWActualHorizontalFramedOverlap K (v K) d t h
      (P K d t b p₀) (P K d t b pYInf) :=
  originalCobleWActualHorizontalFramedOverlap_of_base K (v K) d t h (P K d t b p₀) (P K d t b pYInf)
    (originalCobleActualEulerHorizontalFramedBase K d t h b degree)
    (original_Coble_actual_Euler_horizontal_source_frame_accessor K d t h b degree)
    (original_Coble_actual_Euler_horizontal_target_frame_accessor K d t h b hb degree)

end EPIPaperISexticProj.E0AlgebraicSpecialization
