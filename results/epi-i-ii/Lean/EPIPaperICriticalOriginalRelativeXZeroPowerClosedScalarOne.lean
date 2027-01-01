import EPIPaperICriticalOriginalProperRelativeWeightedClosedHomogeneousScalar

namespace EPIPaperI.CriticalOriginalRelativeXZeroPowerClosedScalarOne
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeAffineReesGlobalSections
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedLeftCartesian
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual homogeneous power of the chart coordinate, not an arbitrary
trivialization or a polynomial on a substitute scheme. -/
def originalXZeroPower (D : ℕ) : planeGrading (Base k) D :=
  ⟨xZero (Base k) ^ D, xZero_pow_degree (Base k) D⟩

theorem actual_original_closed_scalar_XZero_power_is_one (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) :
    actual_original_closed_homogeneous_scalar p hp n (originalXZeroPower D) =
      (1 : Γ((actualWeightedOnProperRelative p hp n).subscheme, ⊤)) := by
  have hf : TauCeti.dehomogenize (R := Base k) (0 : Fin 3)
      ((originalXZeroPower (k := k) D).val) = 1 := by
    change TauCeti.dehomogenize (R := Base k) (0 : Fin 3) (xZero (Base k) ^ D) = 1
    rw [map_pow, dehom_xZero, one_pow]
  rw [actual_original_closed_homogeneous_scalar_same_polynomial, hf]
  change (original_actual_weighted_closed_to_left p hp n).appTop.hom
      (actualTopCoeff p 1) = _
  rw [map_one, map_one]

end
end EPIPaperI.CriticalOriginalRelativeXZeroPowerClosedScalarOne
