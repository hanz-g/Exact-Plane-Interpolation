import EPIPaperICriticalOriginalProperRelativeClosedOrderedFatPointCRT

/-! Integral bounded ordered fat-point evaluation in the same original
graded polynomial domain and actual labelled CRT factors. This target
is integral, not the generic-field target itself. -/
namespace EPIPaperI.CriticalOriginalBoundedOrderedFatPointEvaluation
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalProperRelativeClosedOrderedFatPointCRT
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

def actualBoundedOrderedFatPointEvaluation (p : Marks k) (n : Fin 10 → ℕ) (D : ℕ) :
    planeGrading (Base k) D →ₗ[Base k]
      (∀ j : Fin 10, Plane k ⧸ sameOrderedFatPointFactor p n j) :=
  LinearMap.pi fun j =>
    ((Ideal.Quotient.mkₐ (Base k) (sameOrderedFatPointFactor p n j)).toLinearMap).comp
      (((TauCeti.dehomogenize (R := Base k) (0 : Fin 3)).toLinearMap).comp
        (planeGrading (Base k) D).subtype)

theorem actualBoundedOrderedFatPointEvaluation_apply (p : Marks k) (n : Fin 10 → ℕ)
    {D : ℕ} (H : planeGrading (Base k) D) (j : Fin 10) :
    actualBoundedOrderedFatPointEvaluation p n D H j =
      Ideal.Quotient.mk ((mark p j) ^ n j) (TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val) := rfl

end
end EPIPaperI.CriticalOriginalBoundedOrderedFatPointEvaluation
