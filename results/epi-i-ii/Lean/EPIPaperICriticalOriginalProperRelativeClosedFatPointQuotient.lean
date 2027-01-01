import EPIPaperICriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The exact base fat-point quotient maps faithfully into structural global
sections of the actual weighted closed subscheme. Surjectivity is separate. -/
namespace EPIPaperI.CriticalOriginalProperRelativeClosedFatPointQuotient
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeAffineReesGlobalSections
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedLeftCartesian
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedCoefficient
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev originalClosedWeightedAffineJetIdeal (p : Marks k) (n : Fin 10 → ℕ) : Ideal (Plane k) :=
  ∏ i : Fin 10, (mark p i) ^ n i

def actualClosedWeightedPolynomialCoefficient (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    Plane k →+* Γ((actualWeightedOnProperRelative p hp n).subscheme, ⊤) :=
  (original_actual_weighted_closed_to_left p hp n).appTop.hom.comp (actualTopCoeff p)

private theorem actualClosedWeightedPolynomialCoefficient_zero_iff (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (F : Plane k) :
    actualClosedWeightedPolynomialCoefficient p hp n F = 0 ↔
      F ∈ originalClosedWeightedAffineJetIdeal p n :=
  original_full_DVR_weighted_closed_left_polynomial_zero_iff p hp n F

def actualClosedWeightedAffineQuotient (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    (Plane k ⧸ originalClosedWeightedAffineJetIdeal p n) →+*
      Γ((actualWeightedOnProperRelative p hp n).subscheme, ⊤) :=
  Ideal.Quotient.lift (originalClosedWeightedAffineJetIdeal p n)
    (actualClosedWeightedPolynomialCoefficient p hp n)
    (fun F h => (actualClosedWeightedPolynomialCoefficient_zero_iff p hp n F).mpr h)

theorem actualClosedWeightedAffineQuotient_mk (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (F : Plane k) :
    actualClosedWeightedAffineQuotient p hp n
        (Ideal.Quotient.mk (originalClosedWeightedAffineJetIdeal p n) F) =
      (original_actual_weighted_closed_to_left p hp n).appTop (actualTopCoeff p F) :=
  rfl

theorem actualClosedWeightedAffineQuotient_injective (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    Function.Injective (actualClosedWeightedAffineQuotient p hp n) := by
  exact RingHom.lift_injective_of_ker_le_ideal
    (originalClosedWeightedAffineJetIdeal p n)
    (f := actualClosedWeightedPolynomialCoefficient p hp n)
    (fun F h => (actualClosedWeightedPolynomialCoefficient_zero_iff p hp n F).mpr h)
    (fun F h => (actualClosedWeightedPolynomialCoefficient_zero_iff p hp n F).mp
      (RingHom.mem_ker.mp h))

theorem actual_original_closed_homogeneous_scalar_factors_fat_point_quotient
    (p : Marks k) (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    {D : ℕ} (H : planeGrading (Base k) D) :
    actual_original_closed_homogeneous_scalar p hp n H =
      actualClosedWeightedAffineQuotient p hp n
        (Ideal.Quotient.mk (originalClosedWeightedAffineJetIdeal p n)
          (TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val)) :=
  (actual_original_closed_homogeneous_scalar_same_polynomial p hp n H).trans
    (actualClosedWeightedAffineQuotient_mk p hp n _).symm

end
end EPIPaperI.CriticalOriginalProperRelativeClosedFatPointQuotient
