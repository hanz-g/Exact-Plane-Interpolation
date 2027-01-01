import EPIPaperISexticOriginalCobleWActualHorizontalFramedBase
import EPIPaperISexticOriginalCobleDVRSecondActualEulerLaurentFrameGeometry

/-! The actual original H Laurent chart geometry only, with exact
P₀/P_y∞, actual y and signed degree equality. Two actual native
frame proofs are attached separately via type accessors. -/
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


def originalCobleActualEulerHorizontalFramedBase
    (d t h : ℕ)
    (b : TargetFrames K (v K) (p_z K) d)
    (degree : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)) :
    OriginalCobleWActualHorizontalFramedBase K (v K) d t h
      (P K d t b p₀) (P K d t b pYInf) where
  U := H K
  h₀ := inf_le_left
  h₁ := inf_le_right
  chart := originalActualEulerHChart K
  left_over := original_actual_Euler_HChart_left K d t b
  right_over := original_actual_Euler_HChart_right K d t b
  y := originalActualEulerYUnit K
  y_value := original_actual_Euler_HChart_ratio K
  degree_eq := degree

end EPIPaperISexticProj.E0AlgebraicSpecialization
