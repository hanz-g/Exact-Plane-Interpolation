import EPIPaperIOriginalBinarySignedQuadraticCohomologyPairing
import EPIPaperIOriginalBinarySignedQuadraticBoundaryCoordinates
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Actual perfectness of the native signed quadratic cohomology
pairing, not just the three-coordinate map. The actual monomials
give its injectivity and the native dimensions are 3, 3, 1. The
finite-rank argument is separate from the large native types. -/
namespace EPIPaperI.LinearRankThreeToQuadraticDual
set_option autoImplicit false
noncomputable section
universe u v w t

theorem actual_bilinear_flip_bijective_of_three_coordinates
    {K : Type u} [Field K] {Q : Type v} {V : Type w} {W : Type t}
    [AddCommGroup Q] [Module K Q] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (f : Q →ₗ[K] (V →ₗ[K] W)) (c : V →ₗ[K] (Fin 3 → W)) (q : Fin 3 → Q)
    (hread : ∀ (x : V) (j : Fin 3), c x j = f (q j) x)
    (hInj : Function.Injective c)
    (hFinQ : Module.Finite K Q) (hFinV : Module.Finite K V) (hFinW : Module.Finite K W)
    (hQ : Module.finrank K Q = 3) (hV : Module.finrank K V = 3)
    (hW : Module.finrank K W = 1) :
    Function.Bijective f.flip := by
  let _ : Module.Finite K Q := hFinQ
  let _ : Module.Finite K V := hFinV
  let _ : Module.Finite K W := hFinW
  have hI : Function.Injective f.flip := by
    intro x y h
    apply hInj
    funext j
    have hxy : f (q j) x = f (q j) y := DFunLike.congr_fun h (q j)
    exact (hread x j).trans (hxy.trans (hread y j).symm)
  have hRank : Module.finrank K (Q →ₗ[K] W) = 3 := by
    rw [Module.finrank_linearMap,hQ,hW,mul_one]
  exact ⟨hI,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.flip) (hV.trans hRank.symm)).mp hI⟩

end
end EPIPaperI.LinearRankThreeToQuadraticDual

namespace EPIPaperI.OriginalBinarySignedQuadraticCohomologyPairing
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticMonomialPencil
open EPIPaperI.OriginalBinarySignedQuadraticBoundaryCoordinates
open EPIPaperI.OriginalBinaryMinusFourHOneDimension
open EPIPaperI.OriginalBinaryMinusTwoHOneScalar
open EPIPaperISexticProj (literalSourceGrade_finrank)
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_signed_quadratic_pairing_flip_bijective (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Function.Bijective (originalBinarySignedQuadraticCohomologyPairing K).flip := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let f : G K 2 →ₗ[K] (Cohomology (L K (-4)) 1 →ₗ[K] Cohomology (L K (-2)) 1) :=
    originalBinarySignedQuadraticCohomologyPairing K
  let c : Cohomology (L K (-4)) 1 →ₗ[K] (Fin 3 → Cohomology (L K (-2)) 1) :=
    originalBinarySignedQuadraticBoundaryCoordinates K
  let q := originalBinaryQuadraticMonomialGrade K
  have hread : ∀ (x : Cohomology (L K (-4)) 1) (j : Fin 3), c x j = f (q j) x := by
    intro x j
    exact (original_binary_signed_quadratic_boundary_coordinates_apply K x j).trans
      (original_binary_signed_quadratic_cohomology_pairing_apply K (q j) x).symm
  have hFinQ : Module.Finite K ↥(G K 2) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 2) K 2)
  have hQ : Module.finrank K ↥(G K 2) = 3 := literalSourceGrade_finrank K 2
  obtain ⟨hFinV,hV⟩ := original_binary_signed_minus_four_HOne_finrank K
  obtain ⟨hFinW,hW,_⟩ := original_binary_signed_minus_two_HOne_scalar K
  exact EPIPaperI.LinearRankThreeToQuadraticDual.actual_bilinear_flip_bijective_of_three_coordinates
    f c q hread (original_binary_signed_quadratic_boundary_coordinates_injective K)
    hFinQ hFinV hFinW hQ hV hW

end
end EPIPaperI.OriginalBinarySignedQuadraticCohomologyPairing
