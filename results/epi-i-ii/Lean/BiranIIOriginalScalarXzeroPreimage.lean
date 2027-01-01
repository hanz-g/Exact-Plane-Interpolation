import EPIActualPolynomialProjectiveBaseChange
import EPIPaperIActualOriginalTenCenterTwoOpenBase

/-! The exact original X0 chart itself is the full inverse image
under the actual projective scalar coefficient map. This is the
original infinity-boundary computation, separated from the two
actual blowup-centre supports. -/
namespace BiranII.OriginalScalarAffineBoundary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open EPI.ActualPolynomialProjectiveBaseChange
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k L : Type u) [Field k] [Field L] [Algebra k L]
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion

theorem actual_original_Xzero_scalar_preimage :
    nativePolynomialProjectiveScalarProjection (Fin 3) k L ⁻¹ᵁ (parameterization k).opensRange =
      (parameterization L).opensRange := by
  let ρ := nativePolynomialProjectiveScalarProjection (Fin 3) k L
  let F := nativePolynomialProjectiveScalarGradedMap (Fin 3) k L
  let hF := native_polynomial_projective_scalar_relevant (Fin 3) k L
  have hX : F (planeX₀ k) = planeX₀ L := MvPolynomial.map_X _ _
  calc
    _ = ρ ⁻¹ᵁ originalOpen k :=
      congrArg (ρ ⁻¹ᵁ ·) (originalX₀CoverParameterization_range (K := k))
    _ = originalOpen L := by
      change Proj.map F hF ⁻¹ᵁ Proj.basicOpen (grade k) (planeX₀ k) =
        Proj.basicOpen (grade L) (planeX₀ L)
      exact (Proj.map_preimage_basicOpen F hF (planeX₀ k)).trans
        (congrArg (Proj.basicOpen (grade L)) hX)
    _ = _ := (originalX₀CoverParameterization_range (K := L)).symm

theorem actual_original_Xzero_scalar_range_iff (z : originalPlane L) :
    nativePolynomialProjectiveScalarProjection (Fin 3) k L z ∈ Set.range (parameterization k) ↔
      z ∈ Set.range (parameterization L) := by
  change z ∈ (nativePolynomialProjectiveScalarProjection (Fin 3) k L ⁻¹ᵁ
    (parameterization k).opensRange) ↔ z ∈ (parameterization L).opensRange
  rw [actual_original_Xzero_scalar_preimage]

end
end BiranII.OriginalScalarAffineBoundary
