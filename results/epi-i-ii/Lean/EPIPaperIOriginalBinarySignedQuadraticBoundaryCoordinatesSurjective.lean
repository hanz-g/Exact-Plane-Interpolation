import EPIPaperIOriginalBinarySignedQuadraticBoundaryCoordinateInjective
import EPIPaperIOriginalBinaryMinusFourHOneDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Exact rank transfer with explicitly supplied finite module
witnesses. Compute the finite product dimension once in ordinary
linear algebra, rather than simplifying native sheaf cohomology
instances in the caller. -/
namespace EPIPaperI.LinearRankThreeToCoordinatesSurjective
open Function
set_option autoImplicit false
noncomputable section
universe u v w
variable {K : Type u} [Field K] {V : Type v} {W : Type w}
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem linear_rank_three_to_coordinates_surjective
    (f : V →ₗ[K] (Fin 3 → W))
    (hFV : Module.Finite K V) (hFW : Module.Finite K W)
    (hV : Module.finrank K V = 3) (hW : Module.finrank K W = 1)
    (hInj : Injective f) :
    Surjective f := by
  let _ : Module.Finite K V := hFV
  let _ : Module.Finite K W := hFW
  have hRankPi : Module.finrank K (Fin 3 → W) = 3 := by
    simp [Module.finrank_pi_fintype,hW]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f) (hV.trans hRankPi.symm)).mp hInj

end
end EPIPaperI.LinearRankThreeToCoordinatesSurjective

namespace EPIPaperI.OriginalBinarySignedQuadraticBoundaryCoordinates
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryMinusFourHOneDimension
open EPIPaperI.OriginalBinaryMinusTwoHOneScalar
open EPIPaperI.LinearRankThreeToCoordinatesSurjective
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_signed_quadratic_boundary_coordinates_surjective (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Function.Surjective (originalBinarySignedQuadraticBoundaryCoordinates K) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  obtain ⟨hFin₄,hRank₄⟩ := original_binary_signed_minus_four_HOne_finrank K
  obtain ⟨hFin₂,hRank₂,_⟩ := original_binary_signed_minus_two_HOne_scalar K
  let f : Cohomology (L K (-4)) 1 →ₗ[K] (Fin 3 → Cohomology (L K (-2)) 1) :=
    originalBinarySignedQuadraticBoundaryCoordinates K
  exact linear_rank_three_to_coordinates_surjective f hFin₄ hFin₂ hRank₄ hRank₂
    (original_binary_signed_quadratic_boundary_coordinates_injective K)

end
end EPIPaperI.OriginalBinarySignedQuadraticBoundaryCoordinates
