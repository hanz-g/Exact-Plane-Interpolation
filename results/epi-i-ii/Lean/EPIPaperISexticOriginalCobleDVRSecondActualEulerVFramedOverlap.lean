import EPIPaperISexticOriginalCobleDVRSecondActualEulerVSourceFrame
import EPIPaperISexticOriginalCobleDVRSecondActualEulerVTargetFrame

/-! Assemble one original Laurent framed-overlap record only, from the exact
independently checked actual-cell source and target direct frame fields. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback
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


def originalCobleActualEulerVerticalFramedOverlap (d t : ℕ)
    (b : TargetFrames K (v K) (p_z K) d)
    (hb : OriginalCobleWCanonicalEulerTargetTransitions b) :
    OriginalCobleWActualVerticalFramedOverlap K (v K) d t
      (P K d t b p₀) (P K d t b pZInf) where
  U := V K
  h₀ := inf_le_left
  h₁ := inf_le_right
  chart := originalActualEulerVChart K
  left_over := original_actual_Euler_VChart_left K d t b
  right_over := original_actual_Euler_VChart_right K d t b
  z := originalActualEulerZUnit K
  z_value := original_actual_Euler_VChart_ratio K
  source_frame := original_Coble_actual_Euler_vertical_source_direct_frame K d t b
  target_frame := original_Coble_actual_Euler_vertical_target_direct_frame K d t b hb

end EPIPaperISexticProj.E0AlgebraicSpecialization
