import EPIPaperISexticOriginalCobleDVRSecondActualEulerHFramedOverlap
import EPIPaperISexticOriginalCobleDVRSecondActualEulerVFramedOverlap

/-! Exact rank using separately elaborated original canonical native
edge transitions and genuine Euler H/V affine overlap structures. -/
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
private abbrev p₀ := originalActualEulerP00.{u}
private abbrev pYInf := originalActualEulerPYInfinity.{u}
private abbrev pZInf := originalActualEulerPZInfinity.{u}
private abbrev P (d t : ℕ) (b : TargetFrames K (v K) (p_z K) d) (s : Cell.{u}) :=
  originalCobleDVRSecondActualEulerFramedPolynomialCell K d t b s
private abbrev M (t : ℕ) := A K (v K) t
private abbrev N (d : ℕ) := B K (v K) d

def originalCobleActualEulerWProductChartReadback (d t h : ℕ)
    (b : TargetFrames K (v K) (p_z K) d)
    (hb : OriginalCobleWCanonicalEulerTargetTransitions b)
    (degree : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)) :
    OriginalCobleDVRSecondWProductChartReadback K (v K) d t h :=
  originalCobleWProductChartReadback_of_actual_framed_overlaps K (v K) d t h
    (P K d t b p₀) (P K d t b pYInf) (P K d t b pZInf)
    (originalCobleActualEulerHorizontalFramedOverlap K d t h b hb degree)
    (originalCobleActualEulerVerticalFramedOverlap K d t b hb)

theorem original_coble_actual_Euler_W_Hom_finite_rank (d t h : ℕ)
    (b : TargetFrames K (v K) (p_z K) d)
    (hb : OriginalCobleWCanonicalEulerTargetTransitions b)
    (degree : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)) :
    letI : Module K (M K t ⟶ N K d) := originalCobleExtensionWHomModule K (v K) d t
    FiniteDimensional K (M K t ⟶ N K d) ∧ Module.finrank K (M K t ⟶ N K d) ≤ (h+1)*(d/6+1) :=
  originalCoble_extending_actual_W_finite_and_dimension_bound_of_chart_readback K (v K) d t h
    (originalCobleActualEulerWProductChartReadback K d t h b hb degree)

theorem original_coble_actual_Euler_generic_Hom_finite_rank (d t h : ℕ)
    (b : TargetFrames K (v K) (p_z K) d)
    (hb : OriginalCobleWCanonicalEulerTargetTransitions b)
    (degree : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)) :
    let U := originalCobleDVRSecondGenericOpen K (v K)
    let A := (originalCobleDVRSecondExtendingSource K (v K) t).restrict U.ι
    let B := (originalCobleDVRSecondExtendingTarget K (v K) d (d/6)).restrict U.ι
    letI := originalCobleExtendingGenericFractionModule K (v K) d (d/6) t
    FiniteDimensional (FractionRing (PowerSeries K)) (A ⟶ B) ∧
      Module.finrank (FractionRing (PowerSeries K)) (A ⟶ B) ≤ (h+1)*(d/6+1) :=
  originalCoble_extending_generic_Hom_dimension_bound_of_W_product_chart K (v K) d t h
    (originalCobleActualEulerWProductChartReadback K d t h b hb degree)

end EPIPaperISexticProj.E0AlgebraicSpecialization
