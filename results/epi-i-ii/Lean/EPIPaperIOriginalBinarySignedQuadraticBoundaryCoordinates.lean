import EPIPaperIOriginalBinarySignedQuadraticBoundaryCoordinatesSurjective

/-! Exact original actual native signed coordinate isomorphism;
injectivity, surjectivity and actual component map are separately proved.
The equivalence uses only the actual two-sided map theorems, not
native rank simplification or dependent geometry in this declaration. -/
namespace EPIPaperI.OriginalBinarySignedQuadraticBoundaryCoordinates
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticMonomialPencil
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

def originalBinarySignedQuadraticBoundaryCoordinatesIso (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Cohomology (L K (-4)) 1 ≃ₗ[K] (Fin 3 → Cohomology (L K (-2)) 1) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let f : Cohomology (L K (-4)) 1 →ₗ[K] (Fin 3 → Cohomology (L K (-2)) 1) :=
    originalBinarySignedQuadraticBoundaryCoordinates K
  exact LinearEquiv.ofBijective f
    ⟨original_binary_signed_quadratic_boundary_coordinates_injective K,
     original_binary_signed_quadratic_boundary_coordinates_surjective K⟩


theorem original_binary_signed_quadratic_boundary_coordinates_iso_apply (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    ∀ (z : Cohomology (L K (-4)) 1) (j : Fin 3),
      originalBinarySignedQuadraticBoundaryCoordinatesIso K z j =
        cohomologyMapBaseLinear K X
          (signedHomogeneousShift (G K) (originalBinaryQuadraticMonomialGrade K j).1
            (originalBinaryQuadraticMonomialGrade K j).2 (-4)) 1 z := by
  intro X overX z j
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let f : Cohomology (L K (-4)) 1 →ₗ[K] (Fin 3 → Cohomology (L K (-2)) 1) :=
    originalBinarySignedQuadraticBoundaryCoordinates K
  have hbij : Function.Bijective f :=
    ⟨original_binary_signed_quadratic_boundary_coordinates_injective K,
     original_binary_signed_quadratic_boundary_coordinates_surjective K⟩
  change (LinearEquiv.ofBijective f hbij) z j = _
  exact (congrFun (LinearEquiv.ofBijective_apply (f := f) (hf := hbij) z) j).trans
    (original_binary_signed_quadratic_boundary_coordinates_apply K z j)

end
end EPIPaperI.OriginalBinarySignedQuadraticBoundaryCoordinates
