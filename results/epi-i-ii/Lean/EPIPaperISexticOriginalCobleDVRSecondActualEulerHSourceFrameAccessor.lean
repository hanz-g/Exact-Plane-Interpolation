import EPIPaperISexticOriginalCobleDVRSecondActualEulerHFramedBase
import EPIPaperISexticOriginalCobleWActualHorizontalSourceConstructor
import EPIPaperISexticOriginalCobleDVRSecondActualEulerHSourceFrame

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


theorem original_Coble_actual_Euler_horizontal_source_frame_accessor
    (d t h : ℕ)
    (b : TargetFrames K (v K) (p_z K) d)
    (degree : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)) : originalCobleWActualHorizontalBaseSourceFrameType K (v K) d t h (P K d t b p₀) (P K d t b pYInf)
      (originalCobleActualEulerHorizontalFramedBase K d t h b degree) :=
  original_Coble_W_horizontal_base_source_frame_of_constructor K (v K) d t h
    (P K d t b p₀) (P K d t b pYInf) (H K) inf_le_left inf_le_right
    (originalActualEulerHChart K)
    (original_actual_Euler_HChart_left K d t b)
    (original_actual_Euler_HChart_right K d t b)
    (originalActualEulerYUnit K) (original_actual_Euler_HChart_ratio K) degree
    (original_Coble_actual_Euler_horizontal_source_direct_frame K d t b)

end EPIPaperISexticProj.E0AlgebraicSpecialization
